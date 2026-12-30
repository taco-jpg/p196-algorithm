# Reflected U5 interface certificates and candidate extraction

The certified theorem scope is in `reports/boundaries/reflected-five-cell/interface-certificate.md`; the seven Lean
modules are under `lean/P196/Periodic/Bulk/ConditionalInterface124/`, with 42 registered endpoints.
This package reuses the selected Run425 cycle without enumerating its old
state graph again. It proves the physical interfaces, unique first column,
necessary second/third-column constraints, width-32 residue conditions, and
the absence of any positive rooted exterior of width at most six under this
exact 124-phase clock. Wider exteriors remain unresolved.

The existing target and source are supplied. For reproduction of the original
interface certificate only:

```sh
python3 u5_table.py
python3 prepare_interface_lean.py
```

`root_first_column.json` supplies an explicitly checked first-column witness.
Its upper incoming carries are one existential witness, not search restrictions.

Exact finite-width candidate searches require Python and `python-sat`.
Consult `SEARCH.md`, `search_records/index.json`, and coordination issue #476
before choosing a new scope. The historical width-24, width-32, and width-six
queries are already recorded; their exact cells should not be restarted.
`root_sat.py` accepts explicit width, time-budget, and output arguments.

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
and exact unresolved search records are documented in [SEARCH.md](SEARCH.md).
Their generic projection theorems are registered in
`P196.DecimalColumnEncoding.TemporalWindow`.
