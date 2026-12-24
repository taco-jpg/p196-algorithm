# Complete W20 assembly versus captured V3 sources

Status: read-only consumer audit. No new theorem was compiled, no existing proof was rebuilt, 和 no refs were moved.

## Accepted statements and pins

W20 publication: main4901050eb671f0c420a08b306067d17a4a545f8f, issue481/comment8025924089. The published source manifest names accepted assembly82cb1ddb71a826721dca8bb86d2a35814f1dba96. Accepted V3 consumer source:05fc4a27765577a4c18ae25fcbf790d73f02df1e.

Let Q_t=rows.getD(t%240)[], C_W=Q_0++[8,8]++Q_0.reverse, W_r=template0 r C_W.
Under the original capsB width rows=true, Assembly.caps_raw_return proves, for every r>=1,
`wordIter 240 W_r = template 0 (r+3) C_W`.
Assembly.caps_word_trace supplies the entire trace:
`wordIter n W_r = template (phase n) (r+cut n/20) (smallCentre n Q_n)`, n<=240.
AssemblySafety.caps_lychrel_at_reserve gives positivity 和 ordinary Lychrel at every r>=1. This respects the complete accepted binder; an accepted cap is still absent.

Width is cap-row length; r is exterior W20 reserve. SourceCapture's argument q is neutral-nine stock. They must not be conflated.

- [Assembly](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/W20ScalarT240/Assembly.lean), blob f219001eed49016885b72a38313df27a522974e2.
- [AssemblySafety](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/W20ScalarT240/AssemblySafety.lean), blob bd12bf95e24c489a1ea08b5b37797b179b3b0bbd.
- [Spec](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/W20ScalarT240/Spec.lean), blob de7351243e4138128234e625253cd72c0a45e6e8.
- [AssemblyData](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/W20ScalarT240/AssemblyData.lean), blob2b6b93ac8cf4ec694f74f716d10de9306f56bbdd.

## Direct phase-zero identification is incompatible

SourceCapture.originalValue is the valuation of a phase4 moving-wall raw word:
`mwtm (B4) (U4) (originalJunction neutral c) (V4) (C4) outer inner`.
By original_value_capture, its actual pairword has cap phase5.

The accepted actual_pair_step gives
`sourceWord(val10(template0 r C_W)) = template1(r-1)(nextCore0 C_W)`
for r>=1. Here sourceWord N=pairs(digits10 N).

Thus the first two actual pairword coefficients are [8,13] for the W20 seed, versus [8,16] for the captured V3 source. Existing cap_prefix_two_injective separates the phases without assuming raw val injective. This is an audit deduction from accepted APIs; no separate new disequality endpoint is claimed.

- [SourceCapture](https://github.com/taco-jpg/p196-algorithm/blob/05fc4a27765577a4c18ae25fcbf790d73f02df1e/lean/P196/V3ProtectedFront/SourceCapture.lean), blob f26226b7957a4227ea70f0bf21a1310d4e850fc5.
- [Actual](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/P8UniversalPump/Actual.lean), actual_pair_step, blob fb69bd7849e4a8848d8ffb8394746e9f1a946953.
- [Phase](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/P8ReturnReachability/Phase.lean), cap_prefix_two_injective, blob7d6d2669f32040c3e802cdcaf0f8d100af571d14.

## Correct aligned candidate and exact missing equalities

Set S_r=orbit10(val10 W_r)4. Existing orbit_wordIter 和 caps_word_trace yield
`S_r=val10(template4 r(smallCentre4 Q_4))`,
because cut4=1, hence cut4/20=0.
Definitions give
`smallCentre4 Q_4=frame[2](Q_4++[2,2]++Q_4.reverse)`.

The correct actual-pairword comparison is
`sourceWord S_r = wordIter5 W_r = assembledWord r 5 rows`.
It is not raw time4. Also val10(sourceWord N)=step10 N, so using that valuation as the initial integer introduces an ordinary-step shift.

The source bridge would need
`originalValue neutral (a+1) inner c = S_r`.
To use a return exclusion, the returned integer also needs
`originalValue neutral' (b+1) inner' d = S_(r+3)`.
One source equality alone does not identify the return target with the same captured construction.

No such binding theorem was located in the accepted V3 consumer package or the complete W20 interface. SourceCapture.lean is absent at main4901050e (contents404); the accepted research SourceCapture/ReturnTiming/UniformPump package contains no W20ScalarT240/capsB consumption. Default-branch search returned zero even for known symbols, so it was not used as evidence of repository-wide absence.

The V3 raw centre is
`frame(originalJunction neutral c)(rp[4,10,10]inner++[4,10,10,4]++rp[4,10,10].reverse inner)`.
Its two central coefficients10,10 differ from W20 time4 scalar stock2,2. Hence the bridge is not a definitional centre rewrite. Numeric disequality would require an actual-digit/pairword lemma; raw valuation must not be treated as injective. This is a concrete unformalized proof target, not an established numeric exclusion.
For equal exterior reserves, literal raw length matching requires width=length(originalJunction neutral c)+3*inner; this geometry calculation supplies no cap acceptance.

## Exact consumer consequence

W20 return yields the shifted ordinary return
`orbit10 S_r 240 = S_(r+3)`.
If both bindings hold with source outer=a+1>=2 和 positive target outer=b+1, the already accepted SourceNoReturn.original_no_240_return immediately contradicts them, regardless of changes to neutral/inner stock or suffix choice.

ReturnTiming.original_return_time_before_contact proves
`t+88*b=88*a`
for actual original-family returns before contact.
UniformPump.no_uniform_nondecreasing_original_pump excludes a positive fixed-time nondecreasing-outer pump uniformly on any tail of these original families. Applying it to W20 needs a uniform family bridge; the completed W20 theorem neither supplies nor assumes that bridge.

Therefore the V3 exclusion 和 complete conditional W20 Lychrel theorem are compatible. The exclusion applies only after both source 和 target integers are bound to the actual captured families; it does not refute capsB, arbitrary W20 centres, or P196.

- [Iteration](https://github.com/taco-jpg/p196-algorithm/blob/4901050eb671f0c420a08b306067d17a4a545f8f/lean/P196/P8UniversalPump/Iteration.lean), orbit_wordIter/wordIter_add, blob e71a9250008d4d0e4b9ee363dbf43e509d129f2e.
- [ReturnTiming](https://github.com/taco-jpg/p196-algorithm/blob/05fc4a27765577a4c18ae25fcbf790d73f02df1e/lean/P196/V3ProtectedFront/ReturnTiming.lean), blob3549c5a1ccc22a21309485342413fd8305dcd3cd.
- [SourceNoReturn](https://github.com/taco-jpg/p196-algorithm/blob/05fc4a27765577a4c18ae25fcbf790d73f02df1e/lean/P196/V3ProtectedFront/SourceNoReturn.lean), original_no_240_return.
- [UniformPump](https://github.com/taco-jpg/p196-algorithm/blob/05fc4a27765577a4c18ae25fcbf790d73f02df1e/lean/P196/V3ProtectedFront/UniformPump.lean), blob3548cc2e9c2b5c3507ab842456c4dc467d837c1a.

No census, cap search, build, replay, or ref mutation was performed.
