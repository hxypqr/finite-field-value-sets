# Verification

The pinned environment uses Lean v4.32.1 and mathlib revision `520045ab14e26149ee970e2e617ca04b09bde5d6`. Installation requires Python 3, Git and elan.

```sh
python scripts/prepare_incidence.py
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The first command prepares a separate checkout at the revision locked in the manifest. The script adapts four files to the older polynomial API and checks the original file contents before writing. A Lake warning about changes in that dependency is expected. Repeating the command is safe. The corresponding Lean declarations are included in both audit and replay.

The local run used a Lake package override to reuse cached mathlib and support packages. Every Git revision was checked against the manifest. The final build used a fresh incidence checkout prepared with the included script. The override is unnecessary on a fresh machine.

[Verification.txt](Verification.txt) records the local run. The census lists all declaration entries, including generated names. The replay counts distinct declarations. Each declaration must be absent in a fresh mathlib environment before it can be replayed, and the replayed types must equal the originals.

The two older scripts named AuditFactorialResidues and AuditFiniteFieldValueSets print selected declarations for the earlier proof routes. The current check is [Audit.lean](Audit.lean). A clean axiom report on an implication does not discharge its premises. See the [external inputs](EXTERNAL_THEOREM_AUDIT.md).
