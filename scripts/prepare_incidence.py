"""Adapt the separate, pinned Lewko checkout to mathlib v4.32.1.

Only touched lines are changed. Refuse to overwrite user edits.
The original upstream files remain under their upstream AGPL-3.0 license.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DEP = ROOT / ".lake" / "packages" / "math_collab"
REV = "844228bc6c042e59373888d1b69f4e215d1c00e4"
URL = "https://github.com/mrklwk/szemeredi-trotter-lean.git"


def git(*args):
    return subprocess.check_output(["git", "-C", str(DEP), *args]).decode("utf-8")


if not DEP.exists():
    DEP.parent.mkdir(exist_ok=True, parents=True)
    subprocess.run(["git", "clone", "--no-checkout", URL, str(DEP)], check=True)
    git("checkout", "--detach", REV)
if git("rev-parse", "HEAD").strip() != REV:
    raise SystemExit("Wrong revision of math_collab. Expected " + REV)

coeff = ("AddMonoidAlgebra.coeff_add, Finsupp.add_apply", "MvPolynomial.coeff_add")
edits = {
    "Jets": ("public import Mathlib.Algebra.Polynomial.Coeff\n",
             "public import Mathlib.Algebra.Polynomial.AlgebraMap\n"),
    "SquarefreeFamily": coeff,
    "Exceptional": coeff,
    "AffineNormalization": ("  congr 1\n\nend MathCollab.AffineNormalization",
                            "\nend MathCollab.AffineNormalization"),
}
changes = {}
for module, (before, after) in edits.items():
    rel = f"MathCollab/{module}.lean"
    path = DEP / rel
    original = git("show", "HEAD:" + rel)
    if original.count(before) != 1:
        raise SystemExit("Unexpected source in " + rel)
    patched = original.replace(before, after)
    current = path.read_text(encoding="utf-8")
    if current == patched:
        continue
    if current != original:
        raise SystemExit("Refusing to overwrite local changes in " + rel)
    changes[path] = patched
for path, content in changes.items():
    path.write_bytes(content.encode("utf-8"))
print(f"math_collab {REV} prepared for Lean 4.32.1 ({len(changes)} files changed)")
