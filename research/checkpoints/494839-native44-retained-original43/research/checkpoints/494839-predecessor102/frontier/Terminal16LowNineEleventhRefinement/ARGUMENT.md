# Original16 low-nine eleventh-coordinate refinement

Assume original caps, b in {0,80,160}, width at least11, actual original16.take10=[17,P,X,R,S,T,U,V,W,A], actual original17.take10=[10,7,6,4,6,6,8,9,13,B], B in {12,16,14}, 和 the original branch A=18 or A=9 with actual H16(10)=L16(10)=0. P through W gain no domain assumptions.

Writing C for actual original16 coordinate10, the conclusion retains all three correlations:

- B=12: A=9 with C=3, or A=18 with C=3/12.
- B=16: A=9 with C=7, or A=18 with C=7/16.
- B=14: A=9 with C=5, or A=18 with C=5/14.

The width bound appends the genuine eleventh coefficient. Original16 is moving, so the actual depth11 edge projects target coordinate9 as

    (C+(A+L9)/10)%10+(A+(C+H16(11))/10)%10=B,

where L9=(norm [17,P,X,R,S,T,U,V,W] 1).2. Source bounds give C<=18, H16(11)<=1, 和 L9<=1. The A18 branch imports the existing finite carry fact (18+L9)/10=1, then uses only the two new output16/14 consequences. In the A9 branch, the actual high-carry recurrence gives (C+H16(11))/10=0; the given actual low-carry zero reduces the same edge to C%10+9=B. The new finite lemma then forces the single C=7 or5 value. No high inlet is chosen.

The public composition reuses the existing cf79 public theorem for output12. Its impossible output17 alternative is discharged by the literal12=17 contradiction. The new actual16/17 adapter handles outputs16/14. It has no omega call 和 retains explicit membership arguments 和 both coefficient9 crossings.

Verification: first qualified local Lean4.19 attempt passed in 6.598619598000369 seconds under6GiB/1200s/-j1. Both new finite lemmas have no axioms; the public actual-row composition uses only propext, Classical.choice, 和 Quot.sound. The exact source hashes match before/after. The retained cf79 object was imported without recompilation. Independent source review 和 official native/canonical acceptance remain pending; the local distribution provenance remains qualified.
