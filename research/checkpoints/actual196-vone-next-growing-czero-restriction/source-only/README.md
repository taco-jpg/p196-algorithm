# SAME next-growing c=0 restriction

Status: SOURCE_ONLY_UNCOMPILED. Source 1e86dde8e9d7b8609d7cb871e3e719af1a20c8d1; full audit 7d3cb6eb50b234555b4b2741caff648cac84448e. Author 872/0 literal source/API/import checks are separate from independent review 和 native Lean execution.

For the supplied original PreviousColumnRow in growing mode, the current family is [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z], with a,b,c,w,u,z bits, u≤w 和 own width≥6. The complete previous NextGrowingHistory remains the first conjunct. Its existing a=0,b=1,c=1→w=0 restriction makes c=1 imply w=u=0.

The resulting local overflow tail [7,13,15,1+9*z] reuses the original top-output contract at A=5. It forces p=0, q=1 和 the third source cell9. The final emitted digit forces z=0; the NEXT reverse-carry equation then fixes the final source cell11. Consequently the SAME actual predecessor has prefix [9,17,5,9,11], which reaches the separately saved actual exclusion. No source change, reset, external clock, missing reverse equation, or omitted bit case is supplied by metadata.

The new predicate retains the entire original NextGrowingHistory before u<2, z<2, u≤w 和 c=0. The complementary nongrowing predecessor is still an open branch. The source proves no global first-hit coverage theorem 和 no resolution of P196.

Exact closure: 154 original accepted imports, two explicitly pending new compositions, 308 original source/object roles, 159851046 raw bytes. Parent A source1b0 has sole1174+focused89 reviews; parent D source1e0 has sole1860 review 和 native run53151834879 in progress. Original CP159 contextual qualifications 和 original209/210 receipts remain literal.
