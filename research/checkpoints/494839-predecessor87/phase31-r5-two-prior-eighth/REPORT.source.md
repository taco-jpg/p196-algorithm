# Original R5 prior eighth coefficient

Status: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

Endpoint: `W20ScalarT240.Terminal31AThirdFiveTwoPriorEighth.caps_phase31_ten_nine_thirteen_A_third_five_two_prior_eighth`.

# R5 two: prior eighth restriction

Complete independent source review passed. Lean compilation, official replay 和 full endpoint audit are pending. Review0581815460e910c48e412ef6097f9361108d78b9 checks all15 declarations, all7 imports, the six dependency APIs 和 all7 packet files.

Under exactly the original caps,b0/80/160,R5,actual36 fifth15 和 actual27 seventh2 premises, the endpoint forces actual25 eighth>=11 和 actual25 eighth!=12. It adds no carry or width premise.

The existing R5 eighth refinement selects actual25 seventh9,H25(7)=1,actual26 seventh0. Existing Remaining supplies actual25 sixth10. The SAME actual25 depth7 edge therefore gives Q26.take7=[17,5,1,12,3,2,0]; actual26 depth7 gives Q27.take7=[14,13,6,4,6,5,2] for either true depth7 carry. Existing TwoProfile supplies Q28.take7=[9,7,13,8,12,10,4] 和 Q29.take6=[17,11,12,11,4,5]. Existing TwoNextPairs supplies Q29 seventh>=10.

Set U=Q25 eighth,e=H25(8),M=Q26 eighth,f=H26(8),V=Q27 eighth,g=H27(8),B=Q28 eighth,h=H28(8),A=Q29 seventh. Every carry is the original bit, and the four actual edges give

M=(U+1)%10+(U+e)%10;
V=M%10+floor((M+f)/10)%10;
B=V%10+(V+g)%10;
A=B%10+(4+floor((B+h)/10))%10.

ActualH25(7)=1 gives floor((U+e)/10)=1, hence U>=9. If U=9, e=1,M=V=0,B<=1,A<=5. If U=10, M=V is1 or2,B<=5,A<=9. If U=12, M=V is5 or6,B is10 through13,A is5 through8. Each contradicts the existing lower bound A>=10. Thus U>=11 and U!=12.

All six structural helpers are complete exact copies from source859252. Two index helpers, two finite-profile selections, the concrete26 prefix, the29 pair lower bound 和 the two scalar exclusion lemmas are explicit in source. All actual prefix lengths are derived from width>=10; there is no new unrestricted witness. The320-case formula diagnostic is supplementary and has no Lean or cap-census acceptance credit. P196, ordinary196 entry 和 whole R5 exclusion remain unresolved.
