# Four-history tail-nine cut

Status: THREEPASS. The accepted source, object, and fully expanded imported audit are frozen. Both accepted project providers and all transitive accepted dependencies remain unchanged.

## New verified exclusion

`canonical_o100209_four_history_tail_cut` takes 19 explicit arguments: a positive seed, time at least four, the four supplied canonical rows R,Q,P,O at times t-3,t-2,t-1,t, their widths, current O width at least five, exact current O folded prefix `[10,0,2,0,9]`, and the actual growing Q-to-P carry. It derives the required P and Q prefixes, the nongrowing R-to-Q mode, and the reflected carry constraints from accepted results. None of those derived facts is an extra public premise.

The theorem excludes both R five-column prefixes:

- `[9,0,9,10,9]`;
- `[9,0,14,9,14]`.

It preserves R=Q, Q+1=P, P+1=O, all three exact normalized widths, and all three complete output-column maps on the same supplied rows.

In the actual Q-tail-nine arm, it also fixes the first six folded columns:

| Row | First six columns |
|---|---|
| R | `[9,0,9,10,4,0]` |
| Q | `[18,1,9,0,9,0]` |
| P | `[9,10,10,9,9,9]` |

This conditional arm additionally proves low R carries at indices 5 and 6 are zero, reflected R carry at index 6 is zero, and low Q carry at index 6 is zero. The condition is the actual equality `columnSum q Q 4 = 9`, not an independently selected tail parameter.

## Mathematical mechanism

The fourth-row O classifier forces P reflected carry at index 5 to vanish. The accepted Q profile in its tail-nine arm gives Q[4]=9 and zero Q low carry at 5 and reflected carries at 4 and 5. The exact reflected-column equations bound Q[5] and P[5] by nine. The low Q equation gives carryQ[6]=0. The exact growing Q-to-P equation at index 5 then gives P[5]=Q[5]+9, hence Q[5]=0 and P[5]=9.

All accepted R-profile alternatives over Q tail nine have reflected R carry at index 5 equal to zero. The nongrowing R-to-Q map sends index 5 to zero. Foundation's `next_zero_no_overflow` identifies both old zero output digits; `simultaneous_zero_carries` then gives low R carry at 6 equal to zero. The ordinary column equation forces both R[5] and low R carry at 5 to vanish, and the swapped-carry identity forces reflected R carry at 6 to vanish. Only the R tail-four profile is compatible with low R carry at 5 equal to zero.

The raw 22-argument theorem `raw_tail_nine_forces_sixth_columns` formalizes this local zero-propagation argument on actual admissible rows and actual full maps. The canonical endpoint supplies every raw premise from the four canonical rows and the accepted history classifiers.

The earlier three-row completions remain valid. They do not supply the additional fourth row with the specified O prefix, which is what yields the new reflected P constraint. This module does not resolve P196 or assert occurrence of the retained antecedent in the orbit from 196.

## Verification and provenance

The exact repaired O3 provider source is `0d2a5ad0ab900d320a63107b65f732a7642a910b`, paired with object `2cbb238b9b2dd3191585b5b39061bfeabf353d32`. The accepted same-three-row provider is reused directly. All sixteen transitive accepted source/object pairs are hash-bound in `PLAN.json` and linked into the isolated output tree. No provider was compiled or replayed, and no inverse enumeration or rank propagation was performed.

Compile1 failed after 6.055168 seconds because omega treated `carry (5+1)` and `carry 6` as distinct atoms. Four local `change` statements normalized those indices. No public statement, hypothesis, conclusion, or audit text changed. The failed source and full error log are preserved.

Compile2 passed in 5.708171 seconds, official same-object replay in 2.706994 seconds, and the imported audit in 0.933082 seconds. Both endpoints report only `propext`, `Classical.choice`, and `Quot.sound`. The object was unchanged through replay and audit. The audit states every raw and canonical argument and expands every reported word prefix into its literal column list.

Source blob: `c9b368f7921deefd2fe9f402395af94f2354a589`.

Object blob: `cdaa1f0c1fde8cb1deb893e56c51d91bd49cb419`.

Audit blob: `0da8dcd56c4b6137c6261cb345695883dc498ec1`.

`RESULT.json`, `PLAN.json`, `logs/`, `original/`, and the actual accepted source/object preserve the work. Parent `/root` handles GitHub and Serotine publication. Further conclusions require additional arguments; the source here remains frozen.
