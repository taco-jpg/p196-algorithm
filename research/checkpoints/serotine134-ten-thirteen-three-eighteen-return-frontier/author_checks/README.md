# Current author source verification

Status: AUTHOR_SOURCE_API_PASS_NATIVE_PENDING. This packet is authored evidence; independent whole-source review 和 native compilation remain pending.

Run `node reproduce.mjs` from this directory. The verifier reads complete embedded ordinary inputs, validates source/API/provenance 和 exact publication pins, 和 prints the current result. It does not compile Lean, invoke a transcript parser, execute either saved diagnostic program, replay old suites or access a network.

`run_returned_runner.cjs` supplies the same complete MJS with a closed read-only UTF-8 adapter for returned-source execution. Only the exact node:fs import is replaced; all source verification logic remains literal. Current409 checks are the same checks in each reproduction, not additional independent mathematical evidence.

The immutable source is321326e0, audit at the same origin, with documentary binding1b1faf38. Complete exact authorities 和 all public maps are in API_BINDINGS.json and INPUTS.json. Root retains refs, native activation 和 intake.
