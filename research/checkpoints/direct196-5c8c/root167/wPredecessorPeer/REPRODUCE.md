# Reproduce the independent W two-predecessor review

Load the exact review.js text as a JavaScript function factory, then call the returned function on parsed complete_inputs.json:

```javascript
const review = new Function(checkerText)();
const actual = review(JSON.parse(inputsText));
```

The recorded completed execution is 1244 passed, 0 failed checks. It binds 18 complete subject payloads, ten full consulted API sources, 27 declaration headers, 40 ordered calls / 346 arguments, both expanded predicate bodies, all 86 original same-W fields, exact graph and literal inherited provider rows. Saved local profiles are compared with the previously published independent data; no enumeration is performed.

The script uses only the pinned JavaScript checksum helper embedded in the input. It performs no filesystem, network, compiler, native replay, provider execution, object acquisition or ref action. This is a source/API review, not Lean acceptance.

Preparation diagnostics are retained separately. The selected source and both audits are not modified by this review.
