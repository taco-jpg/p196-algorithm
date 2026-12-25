# R5 prior eighth paired domains

Status: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

Endpoint: `W20ScalarT240.Terminal31AThirdFiveTwoPriorDomains.caps_phase31_ten_nine_thirteen_A_third_five_two_prior_domains`.

# Original R5: paired prior eighth domains

PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

The endpoint retains exactly original caps, independent b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,5,11], Q23 seventh5, Q36 fifth15 和 Q27 seventh2.

The existing eighth refinement selects SAME-row histories
(Q22 eighth,Q23 eighth,H23(8),Q24 eighth)=(3,13,0,6) or(7,17,1,15), with Q25 seventh9. Existing Remaining gives Q24 seventh12 和 Q25 sixth10; its earlier-history theorem gives Q22 seventh9. PriorEighth gives U=Q25 eighth>=11 和 U!=12.

Write Y=Q22 ninth,f=H22(9),Z=Q23 ninth,g=H23(9),D=Q24 ninth,h=H24(9). The actual22/23/24 depth9 edges, with target25 depth8, give:
Z=(Y+floor((Q22 eighth+1)/10))%10+(Q22 eighth+floor((Y+f)/10))%10;
D=(Z+floor((Q23 eighth)/10))%10+(Z+g)%10;
U=(D+floor((Q24 eighth+1)/10))%10+(Q24 eighth+floor((D+h)/10))%10.
All three carry bits are original omitted suffixes. H23(8)=floor((Z+g)/10).

First history: Q24 eighth6 gives U=D%10+(6+floor((D+h)/10))%10<=16 for D<=18,h<=1. Intersecting with the prior lower bound gives U in {11,13,14,15,16}.

Second history: Q22 eighth7 gives Z=Y%10+(7+floor((Y+f)/10))%10<=17. Q23 eighth17 和 actual H23(8)=1 give D=(Z+1)%10+(Z+g)%10<=16. Q24 eighth15 then gives U=(D+1)%10+(15+floor((D+h)/10))%10<=14. Therefore U in {11,13,14}.

The output preserves each history paired with its own U-domain. No row or carry is selected independently. All depth requirements follow from existing width>=10. Eight complete helpers are exact copies of reviewed sourcea068; nine new private lemmas use small scalar/profile contexts. The public actual-row adapter contains no omega invocation.

The scalar diagnostic checks only these formulas. It is not a cap census, a physical realization, a Lean compile or kernel acceptance. Phase23 has clock0; clock1 nine-tail exclusions cannot be applied there. P196, original196 entry 和 the whole R5 branch remain unresolved.

Complete independent review94cc0c5967e49abcb705664cabf0624c3662e4e2 covers all18 declarations, eight exact helper copies, seven imports 和 all seven original files. Lean compilation, official replay 和 endpoint audit remain pending.
