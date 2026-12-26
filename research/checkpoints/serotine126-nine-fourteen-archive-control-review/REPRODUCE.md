# Independent archival control review

The immutable proposal is core 9dcd78dca3486749f3b2da41faa6d9df6349bca1, final ee7618455d10b160b00b829eb29834b5c6854233. This review performs text and Git-metadata comparisons only.

Read every exact saved text specified by INPUT_BINDINGS.json. Populate I.current, I.external and I.baseline_review with the same record fields plus complete text and reported_git. Set I.metadata to METADATA_INPUTS.json's values. The input list contains no original job/artifact endpoint or binary member.

Load reviewNineFourteenArchive from verify_controls.js, the returned hash utility from hash_and_utf8.js, and pythonRegions from python_region_parser.js. Evaluate reviewNineFourteenArchive(I, H, pythonRegions). The current execution produced 272 passing checks and zero failures.

INITIAL_CHECKS.json preserves the first execution. CHECKER_CORRECTIONS.json records both exact field-shape corrections and the later saved-upload authority check, with reversible text patches and complete hashes. No proposal file changed.

The 303 checks in genuine baseline report4cc5c178705c1e8448f573509e4ff43c80d31d61 are reused as historical review evidence, not counted as new executions. No archival program, self-test, intake validator, proof process, original acquisition or ref operation was run by this reviewer.
