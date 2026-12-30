# Renewal synthesis, 2026-12-21

**No decimal Lychrel witness or Lean proof was obtained.**
This is the owner's requested publication of concrete models, controls, and bounded
outcomes. See [the full report](../../../../reports/dynamics/renewal/reproducible-model-synthesis-2026-12-21.md).

Baseline: `9959500fc224934d808725feff52f5175b6bdf1d`.
Dependencies: `requirements.txt`. C++ utilities use C++17.

| Directory | Reproduction guide |
|---|---|
| `five-addition-prefix-model` | `REPORT.md`, `attempt_summary.json`, and the exact per-cell batch records |
| `t12_attempt` | `REPORT.md`, `run_status.json`, and pinned birth-fixture provenance |
| `certificate_attempt` | `README.md`, independent `validate_controls.py`, and UNKNOWN receipts |
| `whole_template_attempt` | `README.md`, exact scalar-band model, and historical guard scopes |
| `five-addition-cnf-continuation` | Direct CNF, independent counters, identical-formula backend resolution, and exact controls |
| `resume_band` | Incremental periodic-column encoders, interface paths, and complete query records |
| `resume_certificate` | Moving W20/scalar junctions, prior-art charge specialization, and independent decimal edge controls |

The resumed work is documented in
[the continuation report](../../../../reports/dynamics/renewal/exact-interface-continuation-2026-12-21.md).
Its completed-run manifests identify inputs, commands, solver limits, controls,
and the exact scopes of every outcome.

Run the commands in each guide from that directory. Published exterior scripts
locate the enclosing repository automatically; `P196_REPO` can override it.
Historical source hashes in the X07 record refer to the originally executed files;
publication edits clarify scope without changing the recorded runs.

Quick independent validation from this directory:

```sh
python3 certificate_attempt/validate_controls.py
python3 five-addition-prefix-model/check_prefix_model.py
cd t12_attempt
python3 verify_birth_prefixes.py
python3 centre_replay.py --V 5,11,8 --C 13,2,13 --N 48 --j 2 --m 20
python3 centre_replay.py --V 13,7,10 --C 5,16,5 --N 48 --j 2 --m 20
```

The two finite centre replays validate inputs, not a complete rooted orbit. Full
uniform insertion and all-phase nonpalindromicity remain mandatory for a future
positive candidate. Unknown outcomes remain open.
