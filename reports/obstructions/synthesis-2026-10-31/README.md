# Synthesis audit publication — 2026-10-31

**Decimal Lychrel existence: UNDECIDED.** Five synthesis reports are consolidated into source-linked proof obligations and corrections.

| File | Content |
|---|---|
| [SYNTHESIS.md](synthesis.md) | Certificate bridges, exact T12 target, recovered connections, scope limits, and required Lean gate |
| [Y13_CORRECTION.md](repunit-factor-correction.md) | Missing repunit factor; broad counterexample and restricted-claim limitation |
| [LATTICE_BOUNDARY_CORRECTION.md](overflow-boundary-correction.md) | Genuine overflow edge omitted by the old graph |
| [reproduce.py](reproduce.py) | Standalone standard-library checks for both counterexamples and the port comparisons |
| [evidence.json](evidence.json) | Exact expected outputs, source identities, and scope |

Reproduce from the repository root:

```sh
python3 reports/obstructions/synthesis-2026-10-31/reproduce.py
python3 -O reports/obstructions/synthesis-2026-10-31/reproduce.py
```

The checks use explicit exceptions; optimization does not disable verification. Outputs must report `PASS`. The checker performs only small exact arithmetic and string comparisons. It does not replay the large graph searches or prove decimal existence.

Primary source snapshot: [95edd48c10119b35ba9d4775d790f815596afde3](https://github.com/taco-jpg/p196-algorithm/tree/95edd48c10119b35ba9d4775d790f815596afde3). Related discussions: [#480](https://github.com/taco-jpg/p196-algorithm/issues/480), [#478](https://github.com/taco-jpg/p196-algorithm/issues/478), and [#479](https://github.com/taco-jpg/p196-algorithm/issues/479).

No Lean source changes. Existing formal theorems retain their original verification provenance; the publication makes no fresh kernel-verification claim. Future Lean changes require the strict gate recorded in SYNTHESIS.md.
