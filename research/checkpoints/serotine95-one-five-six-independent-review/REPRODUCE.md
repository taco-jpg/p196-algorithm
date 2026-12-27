# OneFiveSix independent source review

Run `node reproduce_review.mjs` from this review directory. The program reads the exact serialized inputs in their recorded order, verifies whole file SHA256/Git blob/byte pins, and reruns only the independent static source/API checks and report-contract checks.

Expected result: 312 source checks, 43 report checks, zero failures. Twenty manual source/math findings are recorded separately in MATHEMATICAL_FINDINGS.json. Their conclusions are not recounted as automated proof checks.

The program does not invoke Lean, the native controller, original endpoints, repository validators, archive/intake code, accepted proofs, or any scalar enumeration. The author’s diagnostic source is inert input text. Initial reviewer results310/2 and both exact checker corrections remain in CHECK_RESULTS_INITIAL.json, check_source.initial.js and CHECKER_QUALIFICATION.json. The current source and audit are unchanged.
