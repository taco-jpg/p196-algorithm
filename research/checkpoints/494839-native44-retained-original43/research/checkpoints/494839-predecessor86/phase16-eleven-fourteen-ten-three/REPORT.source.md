# W20Terminal16ElevenFourteenTenThreeEarlier

## Status

PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

## Result

Under original caps, b in {0,80,160}, and actual16.take7=[17,11,14,10,3,u,v] with u,v in {3,12}, the endpoint forces u=12, internally derives width>=8, and gives four correlated actual13/14/15 seven-prefixes. It preserves the two coefficient9 crossings and leaves H14(7) unspecified. This is a necessity result, not a whole residual exclusion.

## API

`W20ScalarT240.Terminal16ElevenFourteenTenThreeEarlier.caps_phase16_eleven_fourteen_ten_three_earlier_history`.

## Package

- [Lean source](../research/checkpoints/494839-predecessor86/phase16-eleven-fourteen-ten-three/Terminal16ElevenFourteenTenThreeEarlier.lean.txt)
- [Argument](../research/checkpoints/494839-predecessor86/phase16-eleven-fourteen-ten-three/ARGUMENT.md)
- [Complete declaration identities](../research/checkpoints/494839-predecessor86/phase16-eleven-fourteen-ten-three/HELPER_IDENTITY.json)
- [Registry preview](../research/checkpoints/494839-predecessor86/phase16-eleven-fourteen-ten-three/registry-preview.json)
- [Scalar diagnostic](../research/checkpoints/494839-predecessor86/phase16-eleven-fourteen-ten-three/SCALAR_DIAGNOSTIC.json)

## Verification

All27 declarations have complete body/type identities;11 copies are exact. The13 bounded scalar-formula checks passed without a full-cap enumeration. Complete independent source, mathematical and API review passed in 900068b41a86bba7dafbab872c7f10553e6cf576. Elaboration, kernel replay and endpoint axiom verification remain pending. No accepted object, original archive, cache, ledger, ref or frozen cohort was changed.
