# Measured OneNineTwelveThreePredecessorProfile repair

P196 remains UNDECIDED. The actual original run52148455639 failed the strict compile at18:18 because private binder `ht` is unused. The current source inserts one underscore (`_ht`) while retaining the premise, entire private proof body, complete public declaration, all7 public callers, full4123-byte raw type and the whole original imported audit. The linter, resource limits and axiom policy remain unchanged.

The source pair is actual `899c8e3a0372e17e3fe066ebd6dafed0a52f355f`. All20 author checks pass. The source has not yet been compiled after this repair and awaits an independent source/API review. The failed original module is not accepted. The two successful preceding modules remain accepted and must be restored from their original objects rather than replayed.

The initial preparation predicate counted unrelated `ht` binders in the public wrapper. It was corrected to the exact private declaration boundary; those public binders and their uses remain literal. The complete one-byte frame and inverse are in MEASURED_REPAIR.json.
