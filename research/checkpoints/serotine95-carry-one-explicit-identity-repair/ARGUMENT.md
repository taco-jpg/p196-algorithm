# Explicit carry-one identity repair

Both private helpers keep exactly their prior signature. Every public theorem body and full imported audit is unchanged.

The accepted Foundation states that the first growing folded column y satisfies y + 10 c = x + 1, where x = p 0 and c = carry p 1. The definition of carry gives c = x / 10. Retaining this as an explicit typed hypothesis lets omega use 0 <= x - 10 c <= 9 and conclude y <= 10.

The old simp-at-ht proof did not retain the needed usable connection, and original run51939563167 failed at that omega. The first diagnostic suggestion to add the second folded_carry_transition conjunct was discarded after reading the actual Foundation: its first conjunct already is an equality. The correction introduces the exact typed carry identity and proves it by unfolding carry and adding zero. It adds no assumption and changes no statement.

Only ThirteenEighteen has this observed native failure. ThirteenSeven and other copied helpers were unattempted; their correction is justified by identical source bytes, not a fabricated native result. Both repaired sources are still native-pending. Reproduce the saved author checker with AUTHOR_INPUTS.json; it performs no native or original-data action. Genuine independent review and the next exact Lean run remain required. P196 remains undecided.
