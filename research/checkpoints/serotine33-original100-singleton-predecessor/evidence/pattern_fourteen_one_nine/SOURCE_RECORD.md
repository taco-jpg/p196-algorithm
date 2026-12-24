# Fourteen obstruction with one following nine

Status: source-only proof attempt, uncompiled. No native Lean, checker, enumeration, trajectory search, or external publication was performed. Source and dependency hashes are in source_status.json.

## Strengthening

The original three coefficients x,14,9 already contradict coherent100 second-row smallness when x differs from nine and digitWeight(x) is at least five. The previous source theorem required a second following nine. Here the one supplied nine is extended to its actual maximal run; this run may have any positive length.

The original fourteen immediately before the supplied nine forces the maximal run to start exactly at j+2. The new endpoint theorem handles both singleton and longer runs and forces actual successor carry at j+2 to zero. The unchanged existing overflow_fourteen_predecessor_carry lemma from PatternBundle forces that same carry to one. Neither the predecessor calculation nor the maximal-run existence theorem is reproved.

## Dependency discipline

PatternBundle is the root-announced grouped module containing the unchanged public predecessor-carry lemma from the frozen PatternFourteen source. The new consumer imports PatternBundle rather than requiring an individual PatternFourteen object. RunEndpointForcing supplies the new all-length endpoint consequence. Both dependency gates remain pending.

## Scope

The generic source theorem assumes bounded symmetric original coefficients, original overflow, following nongrowth, and whole second-row smallness. Canonical and actual196 wrappers retain the complete100 carry history and exclude a palindrome at the exact third-step clock. The theorem does not assert that the three-coefficient pattern occurs on every relevant196 source, does not characterize all singleton runs, and does not resolve P196.
