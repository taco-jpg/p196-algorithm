# Reproduce this distinct source/API peer

Fetch complete input `0996aeace558755d1b2ea8ef4280c4e2a56a2698` and checker `a0ba761183137e6718a81441adaeee104140140e` as literal UTF-8 bodies. With an available JavaScript runtime, call the function returned by new Function(checkerBody)() on JSON.parse(inputBody). Serialize the result using JSON.stringify(result,null,2)+"\\n".

Expected selected result: `adf58f8a7443c3bf8d9a7c448585e3cbd73f8bd4`,215 checks passed,0 failed. Ten written assessments are separate.

The checker verifies only the five fixed new edge carry witnesses. It never generates a predecessor set, evaluates an old cycle edge, or evaluates the original forward table. Membership is checked by exact prefix equality to original entry rows whose existing imported theorem supplies it. Original parent decisions are reused, not replayed. No Lean or kernel verification is performed.
