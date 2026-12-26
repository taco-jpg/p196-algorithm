# c14 fourth-cell scalar diagnostic

**Scope:** recorded local verification of 2 conditional Nat arithmetic implications with Lean 4.19.0. Full original-Q adapter obligations remain unresolved. P196 remains unresolved. Canonical acceptance is `false`.

## Exact checked statements

The archived [source](FourteenFourthScalarDiagnosticV2.lean.txt) contains the complete hypotheses of both private theorems:

- `fourteen_fourth_d_cases` restricts `d` to `{4, 5, 6, 8}` under its stated bounds, carries, intermediate equations, permitted final values.
- `fourteen_fourth_scalar` restricts `(b, kB)` to `{(4, 1), (5, 0), (6, 0)}` under its stated bounds, carries, four arithmetic relations, permitted final values.

The source imports `Std`. Neither theorem supplies a full reverse-add word, a frame transition, an original-Q adapter, a First228 endpoint, or a P196 conclusion. The exact source body is preserved under `.lean.txt` as diagnostic evidence; it is outside the active registered P196 module set.

## Recorded execution

[The result](scalar-diagnostic-result.json) records one compiler invocation: return code `0`, `timed_out: false`, elapsed time `214.0576161049994` seconds. [The plan](scalar-diagnostic-plan.json) specifies Lean 4.19.0 with an 8,589,934,592-byte address-space limit, 1,200 CPU seconds, 1,200 wall seconds.

[The exact log](scalar-diagnostic.log) records the completion marker. Its axiom output is:

| Private theorem | Reported axioms |
| --- | --- |
| `fourteen_fourth_d_cases` | `propext`, `Quot.sound` |
| `fourteen_fourth_scalar` | `propext`, `Classical.choice`, `Quot.sound` |

The [invocation marker](scalar-diagnostic-invoked.json) preserves the once-only execution state. The retained records contain their original execution paths. They are provenance paths, rather than required checkout locations. [The original inventory](original-record-inventory.json) binds the original publication files by SHA-256, byte size, Git blob identity.

## Original inventory and current filenames

The original inventory is preserved byte-for-byte as historical provenance. Its filenames and README identity describe the original publication. The six archived source, inventory, and execution-record bodies remain byte-exact. This README changes only links and provenance wording. The original README remains recoverable from source commit `b707188cfa0b16bee62519e5aa04708d18ec2ced` at `research/checkpoints/d64b-c14-fourth-scalar-diagnostic01/README.md`.

| Original package filename | Current filename |
| --- | --- |
| `FourteenFourthScalarDiagnosticV2.lean.txt` | `FourteenFourthScalarDiagnosticV2.lean.txt` |
| `README.md` | `README.md` |
| `record_inventory.json` | `original-record-inventory.json` |
| `root_c14_scalar_diagnostic.log` | `scalar-diagnostic.log` |
| `root_c14_scalar_diagnostic_invoked.json` | `scalar-diagnostic-invoked.json` |
| `root_c14_scalar_diagnostic_plan.json` | `scalar-diagnostic-plan.json` |
| `root_c14_scalar_diagnostic_result.json` | `scalar-diagnostic-result.json` |

## Reproduction boundary

Copy `FourteenFourthScalarDiagnosticV2.lean.txt` to an isolated directory using its recorded original filename, `FourteenFourthScalarDiagnosticV2.lean`. Invoke the pinned Lean 4.19.0 executable on that file under the plan's address-space, CPU, wall limits. Retaining the original filename also preserves the private theorem names in the axiom output. Mathlib is unnecessary.

Run the following from the checkpoint directory after installing the pinned Linux toolchain at the path recorded in the plan. The shell limits use KiB for address space, seconds for CPU time.

```bash
set -eu
mkdir /tmp/d64b-c14-fourth-reproduction
cp FourteenFourthScalarDiagnosticV2.lean.txt /tmp/d64b-c14-fourth-reproduction/FourteenFourthScalarDiagnosticV2.lean
(
  ulimit -v 8388608
  ulimit -t 1200
  timeout 1200s /tmp/d64b-entry-lean419-install/lean-4.19.0-linux/bin/lean /tmp/d64b-c14-fourth-reproduction/FourteenFourthScalarDiagnosticV2.lean
)
```

Publication reuses the recorded execution. It does not repeat that compilation. Repository metadata gates do not establish a full canonical build, fresh kernel replay, or completion of the original-Q adapters. The active P196 sources, registries, verifier, toolchain policy remain unchanged.
