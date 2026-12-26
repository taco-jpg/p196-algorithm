# Static reproduction

Load AUTHOR_INPUTS.json as JSON. Evaluate pin_factory.js as a function body returning the pin helper; evaluate lean_declaration_parser.js 和 check_source_factory.js as function expressions. Call checkSource(input, pinHelper.pin, declarationParser). Expected result: 79 PASS, 0 FAIL. This reproduces static text/API checks; it does not execute Lean, a scalar census, native validation, original endpoints, or binary reads.
