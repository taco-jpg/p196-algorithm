# Actual 196: retained 21-state certificate recovery

This package preserves the exact seven inputs of the original compact
21-state lower-bound recovery. The original generator, extractor, data,
and source snapshot retain their bytes and hashes. The lower-bound argument
does not decide the original decimal 196 conjecture.

## Current entry point

From the repository root:

```sh
python3 reproduction/orbit196/twenty-one-state-certificate/check_retained_inputs.py
```

The command checks all seven stored-byte identities and parses the Python
sources. Its reported verification scope is input preservation. Current Lean
module identities require their own compilation, official kernel replay,
and endpoint axiom audits.

To export the exact old payload layout into a fresh directory:

```sh
python3 reproduction/orbit196/twenty-one-state-certificate/check_retained_inputs.py \
  --export-original-layout /tmp/p196-original-recovery-inputs
```

The export contains the original [reproduction/actual196_twenty_one_recovery_41ada/](check_retained_inputs.py#L15)
layout and an exact input receipt. It preserves the original execution context
for inspection. The full historical recovery also needs its pinned Git objects,
saved sample/base inputs, and workflow environment.

## Historical programs and data

| File | Role |
| --- | --- |
| [recover_certificate.py](recover_certificate.py) | Reconstructs the original certificate from explicitly supplied, hash-pinned retained inputs. Its `--help` documents required arguments. |
| [retained_data.json](retained_data.json) | Original retained graph, words, and selection data. |
| [original_extractor.py](original_extractor.py) | Exact historical extractor; its original workstation paths remain provenance. |
| [generate_negative_sources.py](generate_negative_sources.py) | Original hash-pinned generator, copied into a particular temporary layout by the old workflow. |
| [restore_comparisons_data.py](restore_comparisons_data.py) | Original exact comparison-data reconstruction. |
| [prepare_canonical.py](prepare_canonical.py) | Historical orchestration, including its original branch guard, source hashes, and module identities. |
| [MinimumStates_original.lean.txt](history/MinimumStates_original.lean.txt) | Original source snapshot outside the active Lean build. |

The historical orchestration remains tied to its original module identities.
The [physical migration manifest](../../../docs/history/physical_migration.json)
connects those identities to current paths. The repository's
[open-problem inventory](../../../docs/OPEN_PROBLEMS.md) is the authority for
pending mathematical and exact-statement obligations. The generated
[formalization backlog](../../../docs/FORMALIZATION_BACKLOG.md) records document
coverage; unmatched documents are not counts of missing theorems.
