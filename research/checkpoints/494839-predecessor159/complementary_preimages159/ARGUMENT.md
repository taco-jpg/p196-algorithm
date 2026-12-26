# Complementary actual incoming predecessors

Status: source complete, independent source/API peer pending, Lean NOT_INVOKED.

The new source ac36fa5b948d827798f4fb1d7523ad697b9342d4 fills the two actual predecessor identities not covered by4634. It retains the same actual phase21 and phase22 rows, width>=12, the displayed actual prefix10, and the actual carry and coordinates of each root. It does not use an independently chosen saved preimage.

For root(6,0,0,10), put a=Q21[10],d=Q21[11],c=H21(12),h=(d+c)/10. The bounds give a,d<=18,c<=1. Since K=(a+h)/10=0 and x=a%10+(a+h)%10=0, nonnegativity forces a=0,h=0. Then d+c<10, and y=10 becomes2d+c=10. Consequently d=5,c=0. The actual prefix12 ends in[6,0,5], and the actual depth12 inward carry is0.

For root(14,1,0,0), the low contribution into a is1. From x=(a+1)%10+(a+h)%10=0 and a<=18, the first remainder forces a=9, while the second forces h=1. The second zero output has form(d+1)%10+(d+c)%10=0. The bound d<=18 forces d=9, and then c<=1 forces c=1. The actual prefix12 ends in[14,9,9], and the actual depth12 inward carry is1.

The two arithmetic inverse theorems are zero_ten_preimage_unique and fourteen_zero_zero_preimage_unique. Their actual-row wrappers are caps_six_zero_ten_preimage and caps_fourteen_zero_zero_preimage. Both wrappers apply the complete retained caps_phase21_incoming_twelfth and incoming_twelfth_output_formula declarations. Every quotient and output is tied to the same actual source coefficients and inward carry.

Together with the existing two predecessor identities in4634, these sources identify all four phase21 contexts needed for the saved third-column exclusions. This source does not assert any additional first-extra exclusion, unforced future closure, or P196 conclusion. The next mathematical dependency is the same-row three-column projection into the already existing five-row carry supplier, followed by a finite certificate. Compiler acceptance remains pending; neither source review nor the old computational result substitutes for it.
