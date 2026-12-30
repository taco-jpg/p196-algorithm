# Retained Q prefixes and their exact R predecessors

Status: THREEPASS on the first source bytes. Source, object, and imported audit are frozen. Reuse the accepted objects directly; do not rerun `run.py` on this accepted checkpoint.

## Verified mathematical content

`raw_q_eighteen_one_nine_zero_r_profile` derives `RProfile` from a single admissible source row whose normalized first five columns are `[18,1,9,0,w]`, where `w` is one of 7,8,9,16,17,18. Its seven explicit arguments include the actual source function and width. There is no assumed predecessor mode or additional carry premise.

`canonical_q_eighteen_one_nine_zero_r_parents` has thirteen explicit arguments. It accepts canonical rows at times `t-1` and `t`, `t >= 1`, current width at least five, and the displayed Q prefix. The seed is arbitrary. The conclusion includes both widths at least seven, their equality, exact `nextWidth`, the full `nextColumns` map, and the same-row `RProfile`. The theorem assumes no positivity of the seed and no extra ancestry.

The predecessor has terminal carry zero. Its first two folded columns are `[9,0]`, low carries at positions 1 and 2 are both zero, and reflected carries at positions 1,2,3 are respectively 0,1,1. The two possible initial four-column forms are:

- A: `[9,0,9,10]`, with low carries at positions 3,4 equal to 0,1 and reflected carry at position 4 equal to 0.
- B: `[9,0,14,9]`, with low carries at positions 3,4 equal to 1,1 and reflected carry at position 4 equal to 1.

The tail correlations are complete necessary possibilities. In the table, each entry gives `R[4]; (lowCarry[5], reflectedCarry[5])`.

| Current Q final column w | A tail | B tail |
|---|---|---|
| 7 | `3; (0,0)` | `13; (1,0)` |
| 8 | `3; (0,1)` | `13; (1,1)` |
| 9 | `4; (0,0)` or `9; (1,0)` | `14; (1,0)` |
| 16 | `7; (0,1)` | `17; (1,1)` |
| 17 | `8; (0,0)` | `18; (1,0)` |
| 18 | `8; (0,1)` | `18; (1,1)` |

Thus thirteen correlations yield nine distinct five-column R prefixes. The theorem does not claim that any candidate occurs in the actual orbit from 196 and does not resolve P196.

## Proof dependencies and method

The only imported project module is the accepted `PrefixObstruction`, with its accepted Foundation dependency. Their exact source and object hashes are recorded in `PLAN.json`; both objects are linked into the isolated output tree. Neither provider was compiled or replayed.

The proof first excludes growth from the exact outer-column equation and the source carry recurrence. In the nongrowing mode, the exact low/reflected carry equations classify columns 0 through 4 symbolically. Actual symmetry excludes current widths 5 and 6. `representation_next` and `DecimalPrefixObstruction.canonical_columns_agree` identify the entire transition with the supplied canonical current row; the terminal carry then forces equal widths.

The six saved rows in `q18r_saved_rows.json`, originating from blob `4da280e3bd060efab543a3f1fe666b4175d01016`, guided statement selection. No inverse enumeration or rank propagation was performed. Those rows are not a formal premise of the Lean proof.

## Verification receipts

Strict compile passed in 89.369535 seconds, official same-object replay in 4.756327 seconds, and expanded imported audit in 0.941615 seconds. There were no failed native attempts and no source repair after the first compile. Recorded maximum cumulative child RSS was 1,392,356 KiB; each stage had an 8-GiB address-space limit and 1200-second wall limit.

Both endpoints report only `propext`, `Classical.choice`, and `Quot.sound`. The full-statement audit expands `RProfile` literally for both endpoints and applies every argument. The object remained unchanged through replay and audit; all accepted dependency source/object pairs remained unchanged.

Source blob: `d5a12f5306e8d709b5f5cdff241cc56ecba56317`.

Object blob: `6c7e7b7db5994545f134cfce8ba0a7c4f710fc5b`.

Expanded audit blob: `c2c30f7b690c63a09306e3daa39d5aec8262c38f`.

`RESULT.json`, `PLAN.json`, `logs/`, `original/`, the actual source, and the actual object preserve the completed work. Parent `/root` handles GitHub and Serotine publication. The independent reviewer found local completions for every tail, so a stronger exclusion requires additional ancestry or other actual-orbit information rather than the same local carry premises alone; that computational review is separate from this verified classifier.
