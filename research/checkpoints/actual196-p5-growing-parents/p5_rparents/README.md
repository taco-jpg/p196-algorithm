# Nongrowing source of every [7,4,12] output

P196 remains unresolved. This module closes the next predecessor obligation in the growing-P5 lane. The result is universal over admissible full rows and does not restrict the fourth or later columns.

## Checked result

Module and namespace: P196.Direct196Nongrowth.SevenFourTwelveRParents.

raw_seven_four_twelve_source_profile assumes the original Prefix (nextColumns S N) (nextWidth S N) 7 4 12. It derives input width at least4 through the accepted input_width_ge_four theorem, excludes the growing mode, and proves the complete SAME-source profile:

    terminal carry = 0
    S[0..2] = [3,12,5]
    low carries at indices0,1,2,3 = [0,0,1,0]
    reflected carries at indices0,1,2,3 = [0,1,0,1].

canonical_seven_four_twelve_s_parents applies this to the SAME supplied canonical S=orbit n (t-1) and R=orbit n t for t>=1. Its only initial width premise is target width>=3. It returns N=L>=5, the exact nextWidth equality, the entire normalized S-to-R map, and the complete source profile. No positive-seed or occurrence assumption is added.

## Argument

In the growing mode, output first coefficient7 forces source coefficient16 and first low carry1. Output second coefficient4 would then give

    4 + 10*(c2+1) = S1 + 16 + 1 + b1,
    c2 = (S1+1)/10.

Together with the actual coefficient and bit bounds these equations are inconsistent. Hence the step is nongrowing.

The original nongrowing column equation and both carry recurrences force the first source coefficient3 with next carries0/1, then coefficient12 with next carries1/0, then coefficient5 with next carries0/1. Every arithmetic deduction is a kernel-checked Omega proof. No inverse enumerator or saved rank is executed or assumed.

The supplied-row wrapper uses representation_next and canonical_columns_agree to retain the complete original map. The existing prefix_width_ge_five theorem rules out short target widths. Nongrowth fixes the source and target widths equal.

Saved original rows3185 through3187 motivated the prefix obligation but are not trusted as proof. The resulting theorem covers all [7,4,12] outputs, including every later tail. Researcher530's root owns the separate final finite-depth P5 composition; this module alone does not claim that closure.

## Verification and custody

The new source compiled on its first attempt, official lean4checker replayed that SAME object, and the full imported audit checked both expanded contracts and all three axiom reports. The public predicates are axiom-free; the two theorems use only propext, Classical.choice and Quot.sound.

Both accepted Foundation and PrefixObstruction source/object pairs remain unchanged. Provider compilation/replay counts are zero. Exact commands, times, source snapshot, original logs, before/after hashes and dependency identities are retained in logs/, history/, run_stage.py and RESULT.json.

The deterministic gzip/base64 transport in transport/ decodes to the exact replayed object. The independently requested read-only statement review is kept in STATEMENT_REVIEW.md/json when delivered. This standalone checkpoint remains outside the active build; no main integration or full-repository build is claimed.
