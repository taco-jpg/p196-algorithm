# Actual15 correlated witnesses

Status: qualified local compilation PASS; independent source/API review pending.

Use the SAME original rows 和 base b=0/80/160. Write U=Q15[10], V=Q15[11], K=L15(10), L=L15(11), H=H15(11), e=H15(12), B=Q16[10], C=Q16[11]. The existing actual15 depth12 theorem supplies H=(V+e)/10, L=(U+K)/10, B=(U+K)%10+(U+H)%10 和 C=(V+L)%10+(V+e)%10. The five new finite implications use these actual correlated carries, with each coefficient≤18 和 each carry≤1.

For B5/14 the FirstCorrelated predicate fixes U relative to L 和 the exact K/H pair. For C4/13 the LastCorrelated predicate fixes V relative to H 和 the exact L/e pair. ZeroPair retains six complete (U,V,K,H,L,e,C) tuples, including genuine U9 with V11/16. NinePair retains six complete (U,V,K,H,L,e) tuples, including genuine U9. The lists are complete necessary profiles obtained from the finite kernel implications; no branch is silently removed.

A separate actual15 stationary depth10 adapter proves Q16[9]=13 implies Q15[9]=6+10*L15(10) 和 L15(9)+H15(10)=1. It uses the original leftLow15=0, the actual partial-edge omitted high carry, the same full rows, 和 the retained getD/take API.

The original V5 wrapper preserves exactly the earlier original-cap hypotheses. R=Q17[9]9/14 with X=Q17[10]9 retains H17(11)=0 和 the First/Last correlations. R4 with X4 retains H17(11)=1 和 either B0/ZeroPair or Q16[9]=13,B9,C13/NinePair plus the new tenth-column predecessor correlation. The genuine U15=9 cases remain. No contradiction, new forward census, or chosen carry is asserted.

Attempt01 failed only the four finite Decidable synthesis obligations for named Prop predicates. Attempt02 inserts four explicit unfold lines; all twelve declaration types 和 eight other complete declarations are exact. Attempt02 passed 7.35827819500264 seconds. Three scalar axiom lists are empty; ZeroPair 和 NinePair kernels use propext/Quot.sound; all three actual endpoints use propext/Classical.choice/Quot.sound. The original failure/log/actual runner are retained. The prewrite runner differed from its materialized snapshot by one terminal blank line, explicitly recorded. Compiler provenance remains qualified unauthenticated reportedLean4.19; no official acceptance is claimed.
