# Final-product scope correction

Researcher532 identified this quantifier issue in Serotine15009. The three checked Lean modules constrain the same final transition table used by the original Boolean certificate checker. They do not prove that a raw learner failing the guard remains invalid after taking a product with another monitor. A monitor can separate states that coincide in the raw learner.

Both Python entry points now require the explicit keyword `table_stage="final_product"`. `install` applies only when the callback already receives the complete transition table after every monitor/refinement product. `add_split_constraint` requires its callback to constrain that SAME final transition model. Mapping this separation into raw learner SAT variables needs a separate soundness argument and is not supported here.

The hook supports only the legacy Python `native_completion` interface. It explicitly rejects an object exposing only the current C++ `solve_terminals` interface. No live learner adopted the previous hook. Its earlier fixture receipt established callback routing only; it never established product-stage correctness. The current532 product already separates the zero-padding families through528's checked guard, so no redundant family test or old product was requested.

`python3 check_learner_adapter.py` passed with nine missing-stage, raw-stage, or unsupported-interface rejections. The final-table blocked fixture invokes no native callback; the surviving fixture invokes the original callback once and preserves its arguments. These are implementation fixtures, not a P196 result. The previous source/test/receipt remain under attempts/*.before_final_stage.

The Lean theorem statements and objects are unchanged, and no accepted proof was recompiled or replayed for this API correction. P196 remains unresolved.
