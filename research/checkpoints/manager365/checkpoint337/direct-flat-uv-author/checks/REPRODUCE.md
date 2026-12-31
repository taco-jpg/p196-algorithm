# SOURCE/DATA reproduction

No Lean, native compiler, provider proof, host process, ref change or scalar enumeration is required or authorized.

Fetch the exact UTF-8 bodies listed in INPUT_MAP.json. Bind them as I[key]; verify each complete identity. Fetch the three published helper bodies named by INPUT_MAP.helpers.

Construct H=Function(hashSource)(), S=Function(scannerSource)(), P=Function(auditParserSource)(). Construct G=Function(generatorSource+";return buildDirectFlatUVAudits;")().

Run Function(checkerSource+";return checkDirectFlatUV;")()(H,S,P,I,inputMap,G). Serialize with JSON.stringify(result,null,2)+"\n". The selected report must match CHECK_REPORT.json byte-for-byte 和 contain1689/1689 passes.

The earlier INITIAL_CHECKER.js 和 INITIAL_REPORT.json are preserved. Their two failed metadata comparisons used lowercase keys for the already-closed parent peer, whose selected keys are SOURCE 和 FULL. CHECKER_CORRECTION.json contains both exact substitutions 和 inverse identities. Candidate source, public audit, full audit 和 API were unchanged.

The audit generator reproduces Public.lean 和 Full.lean exactly. Every inherited assertion remains literal. The source/audit scanners are text readers, not Lean elaborators; #print axioms requests are specifications 和 were not executed.
