# Reflected U5 interface certificate and candidate extraction

The certified theorem scope is in `reports/U5Interface.md`; the sole Lean
certificate is `lean/P196/U5Interface/Basic.lean`. This package reuses the
selected Run425 cycle, without enumerating the old state graph again.

From this directory, regenerate the concrete target and registered Lean source:

```sh
python3 u5_table.py
python3 prepare_interface_lean.py
```

`root_first_column.json` supplies an explicitly checked first-column witness.
Its upper incoming carries are one existential witness, not search restrictions.

An exact finite-width candidate search, requiring Python and `python-sat`, is:

```sh
python3 root_sat.py --width 24 --seconds 300 --out candidate.json
```

The result can be `sat`, `unsat`, or `unknown`. A timeout is `unknown`.
This script's output is not a Lean theorem. A successful model is replayed
independently using actual integer carry normalization before it is saved.

Only a complete SAT candidate can be sent to the concrete Lean emitter:

```sh
python3 extract_u5.py candidate.json --out DecimalU5Certificate.lean
```

The emitter checks physical ports, true overflow, lag digits, cyclic exterior
closure, and all 16 required exterior safety witnesses. Its output must then
compile in Lean and pass the repository's official verification and independent
kernel replay. The emitted full `mcycleOK` proof is the acceptance gate.

No complete exterior candidate or all-time integer certificate is supplied here.

The five-cut selector, audited temporal-window filters, retained-solver controls,
和 exact unresolved search records are documented in [SEARCH.md](SEARCH.md).
Their generic projection theorems are registered in
`P196.DecimalColumnEncoding.TemporalWindow`.
