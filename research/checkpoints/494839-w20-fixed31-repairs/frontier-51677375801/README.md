# Actual failed31 proof-only repairs

Status: independently source-reviewed candidates; canonical compilation 和 replay remain pending.

This packet addresses the exact diagnostic output from run `51677375801`, job `159744143644`, artifact `17804439247`. The original canonical run `51673925052` failed before official replay. These edits add no acceptance claim.

## Scope

| Module | Recorded error instances | Repair |
|---|---:|---|
| Terminal48B14BackFinite | 14 | Normalize existing bounded high-carry quotients before the predecessor, sixth-coordinate 和 moving-prefix arithmetic steps. |
| Terminal48C14BackFinite | 13 | Normalize the same existing carry bits before the parallel predecessor, lower-bound 和 moving-prefix steps. |
| Terminal43NineCut | 1 | Split the already bounded leading high-carry quotient in the first coefficient classification. |

The two phase47 proofs retain the correlated intermediate carry equalities while deriving their existing coefficient conclusions. Later branches split only a carry already proved at most1. The source uses symbolic `omega` after simplification; no new row enumeration, transition census or table is introduced.

All ten public statements, private helpers, imports, options 和 every byte outside the public proof bodies are unchanged. The original sources remain beside the candidates. The changes do not alter domains, branch lists, actual-row coordinates, carry meanings or public assumptions.

## Evidence

[DIFF.patch](DIFF.patch) is the exact old/new source delta. [SOURCE_CHECK.json](SOURCE_CHECK.json) records the original diagnostic messages, source/diagnostic hashes 和 the executed source-preservation checks. [prepare_review.py](prepare_review.py) performs those checks without invoking Lean.

The complete original stdout/stderr files are retained in `evidence/`; all three stderr files are empty. The source checks were executed successfully. Reproduce them from this packet directory using:

```sh
python3 prepare_review.py
```

The default raw input directory is declared in the source-check script. Its immutable intake blob is `31de24433eac70ce47b9c215a0b81f8ed9bf9d1b`.

No compiler, official checker, native solver, cache installation, replay-ledger write or ref mutation was performed for these candidate repairs. The diagnostic's tactic failures are not reported as mathematical counterexamples.
