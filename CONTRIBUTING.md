# Contributing

This project welcomes focused pull requests that close one named item in
`FORMALIZATION_STATUS.md` or strengthen an existing external interface without
weakening its mathematical meaning.

Before opening a pull request:

1. retain both `lean-toolchain` and `lake-manifest.json` so the project remains
   pinned to its checked environment;
2. run `lake build`;
3. run `lake env lean AuditFiniteFieldValueSets.lean`;
4. do not introduce `sorry`, `admit`, `sorryAx`, or a project `axiom`;
5. identify the paper theorem, lemma, or displayed equation implemented by the
   new declaration;
6. keep internally proved algebra and counting separate from cited external
   incidence or group-theoretic inputs;
7. update `FORMALIZATION_STATUS.md` when the trust boundary changes.

The highest-priority contribution targets are the bridges from the original
Stevens--de Zeeuw and Bourgain statements to the specialized cleared-power
incidence inputs used by the checked downstream theorems.
