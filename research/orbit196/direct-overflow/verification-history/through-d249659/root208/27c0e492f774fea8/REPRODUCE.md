# Reproduce the author metadata check

Read CHECKER.js and INPUTS.json as UTF-8, without changing their bytes. Evaluate the single exported function expression in CHECKER.js with the parsed INPUTS.json object. Its returned object must equal RESULT.json after ordinary JSON parsing.

The checker uses only its complete immutable input object and the included pure hash/declaration utilities. It performs no filesystem, network, Lean, kernel, object, orbit, invariant-table or provider action. It includes 20 finite-memory/short-prefix fixtures, which do not consult the 4194-key set.

The original checker/result and the exact one-region API-attribute selector correction are preserved. Those initial three observer findings are not candidate source defects or Lean diagnostics. The selected source is unchanged.

All source/public-type conclusions remain SOURCE_ONLY_UNCOMPILED. The 280 passing author checks and 14 manual source assessments do not establish native acceptance.
