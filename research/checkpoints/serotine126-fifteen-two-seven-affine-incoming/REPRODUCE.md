# Reproduce the author checks

The saved verify_source.js is a JavaScript function expression (I,H)=>result. Evaluate hash_and_utf8.js as a function body to obtain H, load VERIFIER_INPUTS.json as I, then evaluate the function expression 和 call it once with I,H. The saved result is AUTHOR_CHECKS.json (56 PASS,0 FAIL). The inputs preserve the actual complete text supplied to that check; only the eleven named donors are compared.

The saved check_new_scalar_implications.js is the exact evaluated JavaScript expression. Its returned object is SCALAR_DIAGNOSTICS.json (2888 assignments,48 antecedents,0 failures). The finite diagnostic is not a Lean proof 和 does not establish an original196 occurrence.

Neither checker starts Lean, an official kernel checker, a native gate, an archive validator, an original endpoint request, or a ref operation. No such action was executed for this packet.
