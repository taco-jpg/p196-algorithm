# Finite option-case proof repair

This source-only proposal addresses the four actual diagnostics in `stepB_sound` and `rootB_sound` from run 51664548855. The complete original source is retained. No Lean compiler, replay, numerical traversal or query was run for this repair.

The two `none` branches retain their exact restricted simplification and then eliminate the resulting impossible Boolean equality. The two `some` branches use reflexivity for the equality already rewritten by `cases`. All definitions, Boolean checks, theorem statements, imports and numerical data are byte-identical outside these four proof lines.

`REPAIR.json` records the exact invertible replacements and immutable original failure evidence. This packet does not report proof acceptance. The existing canonical verification process remains required.
