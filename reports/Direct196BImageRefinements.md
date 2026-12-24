# B actual-image refinements

Status: complete Lean drafts, not yet compiler/replay verified. No Gate7 source was changed.

## Stronger actual width

Path: lean/P196/Direct196Overflow/ZeroGapBImageWidth.lean
Blob: 703695a2a9093c36f4b549a279f3948cf322feb6
Endpoints:
- Direct196Overflow.ZeroGapBImageWidth.actual_image_dichotomy
- Direct196Overflow.ZeroGapBImageWidth.previous_B_prefix

Let B(m)=[11,11]++0^m++[11,11] and S(m)=[5,15]++9^m++[15,5].
The existing actual-image adapter supplies preceding S and actual carry0, hence unchanged width. Existing BWhole gives full widthm+4 with m even, or width>=2m+6. At width2m+6, source positionm+2 (15) reflects to positionm+3 (5), impossible. At width2m+7, positionm+3 is the odd centre5, impossible. Therefore the actual image is full/even or has width>=2m+8.

The actual196 endpoint preserves the actual canonical previous word at time t-1, same width, carry0, and exact S prefix. It assumes positive current time and a fitting B prefix in the actual canonical current word. No arbitrary admissible word is assigned a predecessor. The nonfull bound makes prefix lengthm+4 at most half the actual width; it does not establish arbitrary-depth whole-word compatibility.

Frontier independently reviewed the mathematical/source scope as PASS. The current blob additionally qualifies NormalizationBridge.canonical_admissible; no statement changed from cb767d7a3c4269a0794621ebb303cc0e6b4c6c6e.

## Complete ordinary values

Path: lean/P196/Direct196Overflow/ZeroGapBValue.lean
Blob: c79eb9c4d8ce131e72c9dd21f402c27a5993e44d
Endpoints:
- Direct196Overflow.ZeroGapBValue.source_value
- Direct196Overflow.ZeroGapBValue.target_value
- Direct196Overflow.ZeroGapBValue.actual196_full_values

Exact coefficient evaluations:
  value(S(m))=66*10^(m+2)+55,
  value(B(m))=121*(10^(m+2)+1).

Private zero/nine-run inductions use DecimalDigits.value_shift. No second decimal-reversal algorithm is defined. For complete current B at positive actual196 time t and widthm+4, the existing previous_B_prefix supplies the actual preceding S word. The accepted FoldedDecimal.step_eq_word_value then gives:
  m mod2=0,
  orbit196(t)=66*10^(m+2)+55,
  orbit196(t+1)=121*(10^(m+2)+1).
The identity(t-1)+1=t follows from t>0. No palindrome or overflow premise is needed for this full-word reduction. This is a family reduction, not a proof that the family is absent from the196 orbit.

The current blob supersedes8b8a606586476be024f5756c136677cb8c7f240d only by using closing tactics that also work when rewriting already closes a definitional equality.

## Dependencies and limits

Both modules reuse public ZeroGapBWhole.prefix_value from f7048144dff964a3e9a70cb44b13dd24a2e8be42 and the parent-pinned ZeroGap196 API. Only the existing Foundation valuation and canonical orbit interfaces are used.

No inverse closure, fixed-width probe, census, trajectory, automaton layer, local build, or remote gate was run. The unresolved width7 cursors remain UNKNOWN and unchanged. Frontier owns the unified actual196 A/B composition; runtime owns the symbolic deeper-inverse language continuation.
