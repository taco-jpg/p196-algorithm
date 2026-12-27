# Independent saved-DATA reproduction

Use the exact398ada978e01d706435577f73d077ef0106c7a66 packet. Restore the206 ordered text paths and one saved original binary from its AUTHOR_DATA_INPUT_RECIPE.json. Their identities are in CURRENT_GIT_ROWS.json and WHOLE_CURRENT_INPUTS.json. Do not execute run_gate.py or project helpers.

The published checker uses only Python standard-library hashing, JSON, exact text comparisons and graph checks.

```sh
python3 INDEPENDENT_DATA_CHECKER.py /absolute/current/packet /absolute/review/publication /absolute/output/INDEPENDENT_DATA_CHECKS.json
```

It must report24,715 checks and zero failures. The exact current author report is REPRODUCED_AUTHOR_DATA.json. To independently reproduce that author report, the authorized pure-DATA wrapper is:

```sh
node /absolute/current/packet/AUTHOR_REPRODUCE_DATA.cjs /absolute/current/packet /absolute/review/publication/CURRENT_GIT_ROWS.json /absolute/output/AUTHOR_DATA_CHECKS.json
```

Its result must be byte-identical to the current packet AUTHOR_DATA_CHECKS.json and the published REPRODUCED_AUTHOR_DATA.json:15,137 records. This wrapper evaluates only AUTHOR_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js, both read as DATA-checking code; it does not import the controller, project helpers, Lean or a model.

The complete old401 rejected review and initial reviewer-selector history remain under historical/. They are historical evidence, not current approval. The frozen f1 issuance is not a live-lease assertion. Root owns subsequent live checks, finalization, activation and original intake.
