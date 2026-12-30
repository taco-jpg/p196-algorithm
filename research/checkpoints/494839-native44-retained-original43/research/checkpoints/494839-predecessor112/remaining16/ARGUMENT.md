# Actual16 witnesses for the remaining original V5 branches

Status: qualified local compilation PASS; independent source/API review pending.

The wrapper retains original caps, b=0/80/160, actual20 first four [12,15,9,3], fifth3, sixth5/14, seventh2/11, eighth7/16, actual18 low first four, actual20 ninth15, actual21 ninth12 和 tenth5. Width is at least12. No phase27/31/36 filter or chosen carry is added.

Write B=Q16[10], C=Q16[11], e=H16(12), L=L16(10). The same actual16 moving edge at depth12 gives
(C+(B+L)/10)%10+(B+(C+e)/10)%10=Q17[10].
Actual high recurrence gives H16(11)=(C+e)/10. The same left normalization gives L16(11)=(B+L)/10 和 L16(12)=(C+(B+L)/10)/10. Original leftLow16 is1 for every allowed b; coefficients are at most18, carries at most1.

For R=Q17[9] in {9,14} 和 X=Q17[10]=9, the retained earlier theorem gives B in {5,14}. A finite lemma forces C in {4,13}; H17(11)=0, H16(11)=L16(12)=C/10, L16(11)=B/10. Both C choices 和 both boundary carry values remain available when actual equations permit them.

For R4/X4, the retained actual17 inverse gives H17(11)=1. Its actual16 B0 alternative gives C4/13, H16(11)=L16(12)=C/10, L16(11)=0. The other alternative has Q16[9]=13, B9, H16(11)=1. Hence L16(10)=1; a finite lemma forces C13, with L16(11)=L16(12)=1.

These are correlated earlier witnesses. Neither genuine X9/H17(11)=0 nor R4/X4/high1 is declared impossible. The preceding physical16 theorem remains the separate exclusion of X4 only when R9/14.

Attempt01 failed after9.39794320800138 seconds in the new actual-equation adapter: four local alias transports 和 a redundant rfl. Five exact replacements repair that one body. All six types, three finite proofs, the private arithmetic helper 和 original-hypothesis wrapper remain exact. Attempt02 passed5.213737832003972 seconds. Finite lemmas printed no axioms; actual endpoints printed only propext, Classical.choice, Quot.sound. No successful proof/dependency was recompiled; no state enumeration occurred.
