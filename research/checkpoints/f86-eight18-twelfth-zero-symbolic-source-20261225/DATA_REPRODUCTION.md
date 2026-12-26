# Minimal DATA-only reproduction

Read every complete current text file listed in AUTHOR_DATA_INPUT_BINDINGS.json.files. The referenced accepted sources are exact current packet copies; the source_rows array additionally preserves all46 authenticated accepted source identities. No absent whole-body input is implied by an identity row.

Read the exact parent_input_bindings locator from c0d71. Read the five early rows at3cb0 if an independent early comparison is desired; the operative early_rows are literal identities.

Load only DATA_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js into a pure JavaScript DATA runtime. Construct:
```javascript
const input = {
  files, // dictionary path -> complete string, exactly the listed files
  source_rows: bindings.source_rows,
  parent_input_bindings: completeParentInputBindingsText,
  early_rows: bindings.early_rows,
  bound_files: bindings.files
};
const result = verifyTwelfthZeroData(input, {fingerprint, utf8});
```
Require status PASS_AUTHOR_DATA_ONLY and failed[]. Compare every named predicate with AUTHOR_DATA_CHECKS.json. Record ordering follows the published file insertion order; equality of named records is the substantive check if a reader sorts paths.

This operation does not parse or execute Lean, compile any theorem, evaluate a finite model, invoke a controller or project helper, acquire an original endpoint, or mutate a ref. The result is author DATA verification only, never independent source approval or native acceptance.
