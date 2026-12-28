# Reproduce the current receiver author checks

INPUTS.json identifies41 complete immutable ordinary UTF-8 texts totaling1,622,513 reference bytes. Read exactly those commit/path references into a map keyed by alias. The manifest excludes original transcript bodies, archives and opaque proof objects. Saved formal-result JSON and its stage metadata are ordinary inputs; no transcript parser is invoked.

Import reproduce.mjs and call its exported reproduce(texts, artifacts) function. The artifacts map must contain INPUTS.json, check_source.cjs and hash_runtime.cjs exactly as returned from this author checkpoint. The included run_returned_runner.cjs provides a read-only adapter for environments that evaluate an exported MJS body without a module loader. It removes one exact export marker and invokes the whole function; it does not alter the checks.

Current results are571 source/data/accounting checks plus41 whole-input pin checks,612/0 total. CHECKS.json holds every current source predicate. RETURNED_REPRODUCTION.json records the exact whole-MJS evaluation. No earlier receiver test suite, scalar census, original parser or proof process is replayed.

Initial source d1cd and binding bd5 omitted the carry component from the actual program/workflow packet path. The initial558/1 result is retained as a real source defect. Corrected source04b0d6cd and binding20fb1c55 fix those five path occurrences and dependent pins. All CASE, accepted source/audit/type/receipt data and the explicit prior-tool1 plus receiver1 transport exception remain unchanged. Two current independent controls and Root activation remain required.
