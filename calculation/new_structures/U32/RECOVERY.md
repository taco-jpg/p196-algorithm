# U32 source recovery and verification scope

The repository organization audit on 2026-12-23 found that the original
`verify_p16_m4_48cycle.py` could not be parsed: the `continue` inside the
functional-graph enumeration was over-indented, and the file ended in
non-UTF-8 bytes after the complete `tonum_lsd` function. Git history contains
only the already-damaged version of this file.

## Preservation

- [Exact original bytes](history/verify_p16_m4_48cycle.py.original.bin), SHA-256
  `81607bf7ad72b7acbe0b1f08f3dea2560db58547868c34a8f8dd19fa14fa4fb2`.
- [Original introduction](https://github.com/taco-jpg/p196-algorithm/blob/53af1d862dbd46dc9d0b0985eab2303881e07b70/calculation/new_structures/U32/verify_p16_m4_48cycle.py).
- Original notes, mathematical claims, and [published CSV](cycle_data.csv)
  are preserved. Their historical reports of successful runs are not new
  verification evidence.

## Working entry point

From the repository root:

```sh
python3 calculation/new_structures/U32/verify_p16_m4_48cycle.py
```

The surviving mathematical functions are unchanged except for the indentation
repair. A clearly identified recovery driver now runs the existing exhaustive
`19**4` row graph, the 48-phase lift and cut-charge calculation, and comparison
with every row of the published CSV, allowing only rotation of a cycle's
starting epoch. Original assertions remain in force. The driver emits a JSON
summary and exits unsuccessfully if any assertion or CSV comparison fails.

The CSV's digit-count and measured-overflow fields are retained historical
data. This driver does **not** replay those fields. The missing tail's
anchored-carry comparison and 64 ordinary-integer controls have not been
recovered. This limitation is also printed in the JSON result.

## Mathematical and formalization status

The paper argument in [IDEAS.md](IDEAS.md) concerns the mod-9 obstruction to
these particular rooted 48-period templates. A finite Python replay is not a
Lean proof of the charge invariant or of the general exclusion. The original
notes explicitly leave periods divisible by 144 unresolved by this charge.
See the [central formalization ledger](../../../docs/FORMALIZATION_BACKLOG.md)
for the repository-wide status distinctions.
