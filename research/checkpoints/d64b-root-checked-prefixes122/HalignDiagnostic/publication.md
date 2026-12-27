<!-- d64b-full101-halign-repair02-diagnostic-a6810411897805e99fce44467c3e6c792437ffc5 -->
# Checked standalone halign normalization lemma

The exact 929-byte diagnostic below completed one local Lean 4.19.0 invocation with exit 0 in 0.620663495 seconds. Its single audit uses only `propext`. Five exact existing accepted dependency objects were reused; none was rebuilt.

This checks only the standalone normalization lemma. The repaired Full101 module remains uncompiled. The earlier Full101 exit 137 retains cause UNKNOWN; this result does not establish that failure's resource cause. No original log, archive, validator, canonical run or previous diagnostic was repeated. P196 remains unresolved.

## Exact diagnostic source

`a6810411897805e99fce44467c3e6c792437ffc5` · SHA256 `d4cee669caf83ea107e2eede933f61f107684ec11b508b48a363e55986a8039d` · 929 bytes

```lean
import P196.N152CarrySeparation.TerminalPrefixProduct

namespace D64bFull101HalignRepair02
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Exact repaired halign proof with its original tail hypothesis. -/
theorem halign_repair02 (D : List Nat) (hD : exitCarry D.reverse 0=1) :
    NeutralRunInverse.aligned (8::6::10::13::D) 0 0=
      16::13::1::8::NeutralRunInverse.aligned D 1 0 := by
  have hD13 : exitCarry (13::D).reverse 0=1 := by
    rw [high_cons,hD]
  have hD10 : exitCarry (10::13::D).reverse 0=1 := by
    rw [high_cons,hD13]
  have hD6 : exitCarry (6::10::13::D).reverse 0=0 := by
    rw [high_cons,hD10]
  rw [aligned_cons,aligned_cons,aligned_cons,aligned_cons]
  simp only [hD6,hD10,hD13,hD]

#print axioms halign_repair02
#check "D64B_FULL101_HALIGN_REPAIR02_COMPLETE"
end D64bFull101HalignRepair02
```

## Complete compiler log

`f0e9d029cd2d85e2763065da6e40323b414901c6` · SHA256 `10cd428c22cebade5a1da16fac1116a853d5261efef75f3e2281da3f763b2dba` · 122 bytes

```text
'D64bFull101HalignRepair02.halign_repair02' depends on axioms: [propext]
"D64B_FULL101_HALIGN_REPAIR02_COMPLETE" : String
```

## Preserved evidence

- Actual outcome: `04c5902785b36ca1559206d9ad5fb3251212b032` / SHA256 `5d8f3d44804f887705dc05a73772ff9b1498249922352c989652d1c5dfac372e`.
- Complete seven-output pack, including the exact output object: `6a17565adfee082ea8b4bd8b73a946c96318d683` / SHA256 `8669c5f0388b4446ce6d3eca3932a89608bcd4d5241ad44424971db14b42c3ca`.
- Independent source/extraction peer `a48c0b7a`, independent runtime peer `402975ab`, exact Root release `d04d11f6`, 80 fresh guards and unique durable intent `beca4313` are bound in the outcome.

The next proposed compilation unit is a smaller central c5 extraction, which still requires a separate source/API review and runtime release. No full101 monolith replay is authorized by this publication.
