# Original R5 seventh-two selects one forward profile

Status: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

Endpoint: `W20ScalarT240.Terminal31AThirdFiveTwoProfile.caps_phase31_ten_nine_thirteen_A_third_five_two_profile`.

# Original R5 seventh-two profile

Verification: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED. Full independent source, mathematics, API 和 metadata review is complete; compilation, official replay 和 endpoint audit remain pending. Exact review: FULL_SOURCE_REVIEW.json (91f80857ff0936893eeec6adab3f302c56e81650).

Premises are exactly original caps, b in{0,80,160}, phase31.take5=[8,10,10,9,13], phase27.take5=[14,13,6,4,6], phase25.take5=[8,12,10,5,11], phase23 seventh5, phase36 fifth15 和 phase27 seventh2. The public endpoint adds no carry hypothesis.

Existing sourceb2a0 excludes actualH27(7)=1. The original partial-edge bound gives H27(7)<=1, hence its remaining value is0. Existing original R5 refinement derives width>=10; Remaining 和 AForwardSixth select phase27 sixth5, H27(6)=0, phase28 sixth10 和 phase29 fifth4.

The actual27 clock-zero edge now gives phase28.take7=[9,7,13,8,12,10,4]. On the SAME original28/29/30 edges, set d=H28(7), e=H29(6), f=H30(6), F=phase29 sixth, G=phase30 sixth, D=phase31 sixth. All d/e/f are original carries in{0,1}. Their equations are:

F=(4+1)%10+(10+floor((4+d)/10))%10=5;
G=F%10+(F+e)%10=10+e;
D=G%10+(9+floor((G+f)/10))%10=e.

The existing shared521889 phase36-fifteen profile permits D only1,3,5,8. Since D=e<=1, e=D=1. Selecting the paired tuple gives

(phase31 sixth,H31(6),phase32 sixth,phase33 fifth,H33(5),phase34 fifth,phase35 fifth,H35(5))=(1,0,3,10,1,1,7,0).

Consequently phase29.take6=[17,11,12,11,4,5], phase30.take6=[15,4,6,3,9,11] 和 H29(6)=1. These are necessary conditions in one surviving R5 branch; P196 和 ordinary196 entry remain unresolved.

Four structural helpers are complete exact copies from sourceb2a0. The new scalar lemma, private same-row adapter 和 public carry-free consumer are present in the Lean source. The eight-case JavaScript diagnostic checks only the new scalar identity/profile join; native acceptance remains pending.
