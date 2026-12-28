# Current reflected-carry repair review

Current source: 7182dcd1ab6e36be04c38455d69b1af4a08c69b0
Original audit: 9136c53499c34817ecf2c3707557957a317755b1
Publication parent: dbb391ab374614d88195cfbf17a85b07795374dd
Status: SOURCE_API_PASS_NATIVE_PENDING.

The reviewer inspected the complete current source and original audit. The exact one-frame inverse recovers the previously whole-reviewed source5bab. The only changed private goal is a list equality whose existing let definitions are explicitly unfolded. All23 headers,22 other declarations and3 public proofs remain literal.

Current evidence is134 independent checks plus41 report-contract checks over18 complete ordinary inputs. Historical333, Root's non-independent corrective95, and author108 are separately attributed. None of those old suites, scalar programs, originals, parsers or Lean bodies was executed.

Run `node reproduce.mjs` here to reproduce the current source-only checks. The returned adapter executes the complete exported MJS using a closed read-only UTF-8 file map. Both fresh checkers are included. Native compilation remains required.
