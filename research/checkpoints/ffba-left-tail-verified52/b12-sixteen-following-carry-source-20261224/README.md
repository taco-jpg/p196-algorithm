# Late-F16 following reverse carry

**Status: source-only; independent review 和 native proof gates pending.** This packet is outside frozen Completion38.

## Exact new interface

`RootEightThirteenTwelveSixteenFollowingCarry` imports only the current reviewed `RootEightThirteenTwelveSixteenNineExclusion` source (`50a1aff3…`). It retains the full 72-field predecessor conclusion on the same original `Q, R, z, V, B, A, T, D, E, U, F` witnesses 和 appends one conditional:

```lean
F.headD 0=16 →
  (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
    exitCarry D.tail.tail.reverse 1=0
```

The second public endpoint expresses the identical carry at the actual physical `Q 9` suffix. No entire second-D branch or complete F16 exclusion is asserted.

## Proof obligations in this candidate

- In the second-D eleven branch, the contrary carry one forces the complete aligned source prefix `A=2::4::A2`, preserving `A2++[z,14]`. The full residual gives `T.second=6`; its actual reverse outlet fixes the aligned next coefficient to 13/14. The exact phase12 image then has fourth coefficient 5/6.
- The new phase14 transport handles `Q13=2::4::5::f::H` for those two values. The complete terminal16 equation proves that the original `B` has at least three coefficients. Its third coefficient is at most7, so its actual third-suffix reverse inlet1 exits0. The existing accepted state APIs force the same outlet1 from `B.second=9`.
- In the second-D thirteen branch, the contrary carry one forces `A=2::8::A2` 和 `T.second=10`. The retained actual reverse outlet0 of `T.tail` forbids that coefficient.
- The actual bounded reverse carry has values at most1, so excluding one yields zero. Empty/singleton source boundaries use the full appended `[z,14]`, with `z=5` or14. No terminal or actual inlet is dropped.

## Reused contracts

Eight private helpers are referenced through explicit established term macros. Their complete headers 和 exact parent source pin are in `interface.json` 和 `dependency_bindings.json`. The 20 source snapshots, full adopted reviews, original trace definitions, parent manifest, parent publication binding 和 exact accepted501 prefix are retained. The adopted independent parent review separately confirms the fifteen reused tuples against recovered accepted509.

`validation/validate_source_packet.js` performs 133 cloud text/hash/header/API-binding checks. It accepts the complete file-text mapping plus the adjacent integrity functions. It makes no filesystem, network, runtime, object, or proof calls. The checker-construction correction is recorded in `validation/authoring_history.json`; the Lean bytes are unchanged.

## Native status

This source has not been elaborated or audited by Lean. The previous source reviews are reused as evidence, with their original status preserved. Actual compilation, endpoint audits, performance 和 current acceptance remain the responsibility of the separately authorized gate.
