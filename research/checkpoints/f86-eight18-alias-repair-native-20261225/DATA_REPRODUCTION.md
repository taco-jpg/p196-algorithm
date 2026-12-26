# Current pure DATA reproduction

The operative recipe is ALIAS_DATA_INPUT_RECIPE.json. Load its exact complete UTF-8 paths and the final row manifest. Evaluate only ALIAS_AUTHOR_HASH_HELPERS.js and ALIAS_DATA_CHECKER.js, then call verifyAliasRepair48Gate({files, rows}, H). Do not evaluate controller, helper, source, workflow, or archived project code.

Baseline body identity reuse is explicit in ACTUAL_F4_BASELINE_ROWS.json and ACTUAL_F4_BASELINE_PRESERVATION.json. Every changed body and source/review graft is independently pinned. The historical full11330 and f4 bounded97 reports are unchanged and not rerun; current results are in ALIAS_DATA_CHECKS.json.
