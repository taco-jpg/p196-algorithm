# Original19/20 eleventh source triples

Status: qualified local Lean pass; independent source review pending; official acceptance absent.

Let X=Q20[10], Y=Q19[10], H=H19(11), and K=H21(10). The theorem keeps exactly the original caps, block offset, width>=11, two ten-prefixes and actual H19(10)=1/H21(9)=0 premises.

The original20 moving depth11 edge gives Q21[9]=X%10+(8+(X+H20(11))/10)%10. The original21 high-carry step gives (Q21[9]+K)/10=0. The first finite lemma forces X=0, or X=1 with K=0, or X=10 with K=0.

The original19 stationary depth11 edge gives X=(Y+1)%10+(Y+H)%10. Its original prefix fixes the lower carry1, while actual H19(10)=1 gives (Y+H)/10=1. The second finite lemma yields (X,Y,H)=(0,9,1),(1,10,0),(10,14,1). The coefficient9/carry1 crossing remains explicit, and no value of K is selected for X=0.

Only the retained structural Support is imported. No uncompiled A3 supplier or global bridge is used. Two finite lemmas have no axioms; the actual theorem uses only propext, Classical.choice and Quot.sound. The current source passed in3.0515795049977896 seconds under qualified local Lean4.19. Both earlier preparation failures and complete logs are retained. This is conditional source progress, not a whole-arm exclusion or official native acceptance.
