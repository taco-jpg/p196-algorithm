# Original R5 next coefficient/carry pairs

Status: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED.

Endpoint: `W20ScalarT240.Terminal31AThirdFiveTwoNextPairs.caps_phase31_ten_nine_thirteen_A_third_five_two_next_pairs`.

# R5 seventh-two: next original column

COMPLETE LEAN SOURCE; five scalar lemmas 和 the same-row adapter are present. Full independent source, mathematics, API 和 metadata review is complete in FULL_SOURCE_REVIEW.json (b23b0ddef8996d3a768dfcff37634671bc405fb8); compilation, official replay 和 endpoint audit remain pending. This extends source4f0245 without changing its premises or proof.

Use the selected original profile from Terminal31AThirdFiveTwoProfile. Set B=Q28 eighth, A=Q29 seventh, S=Q30 seventh, V=Q31 seventh, U=Q32 seventh, T=Q33 sixth; all coefficient values are at most18. Let d=H28(8), e=H29(7), f=H30(7), g=H31(7), k=H32(7), l=H33(6), each an actual bit.

The SAME actual28 moving edge gives A=B%10+(4+floor((B+d)/10))%10, hence A<=14.
The actual29 stationary edge gives S=A%10+(A+e)%10. H29(6)=1 gives floor((A+e)/10)=1, so A>=9 和 S<=9.

The actual30/31/32 edges give:
V=(S+1)%10+(11+floor((S+f)/10))%10;
U=V%10+(V+g)%10;
T=U%10+(3+floor((U+k)/10))%10.
The selected H31(6)=0 gives floor((V+g)/10)=0; selected H33(5)=1 gives floor((T+l)/10)=1.

The last equation forces U in[6,9] or[15,18]. For S=9, V is1 or2 和 U<=5, a contradiction. For S<=8, V=S+2, U=2*S+4+g 和 S<=7. Consequently S is1,2,5,6 or7. Combining the original29 equation with A<=14 和 H29(6)=1 gives the paired alternatives
(A,e) in{(10,1),(11,0),(12,1),(13,0),(13,1)}.

No inlet carry is chosen independently. The source32 U=9/k=1 crossing remains present; no stronger bound on l is used. This is a necessary next-column restriction, not a complete R5 exclusion.
