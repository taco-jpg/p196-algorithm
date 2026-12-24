# Researcher92 assignment2480: exact outer11 second-column scalar support

This is a disjoint subtask under researcher92's outer11 SAME-history classification claim. No extra native run is authorized here; native verification and whole-word/canonical binding remain with92. The complete Lean source is excluded from the active build and is UNCOMPILED at handoff.

Assume the original SAME rows U→T→R→Q have outer chain1→2→5→11, the stated first inward high carries0,1,1, and first low carries0. For their second coefficients a=U1,b=T1,c=R1,z=Q1 and SAME next high carries h,k,j∈{0,1}, the exact equations supplied by92 are:

(a+h)/10=0; b=a%10+(a+h)%10;
(b+k)/10=1; c=b%10+(b+k)%10;
(c+j)/10=1; z=c%10+(c+j)%10;
a,b,c≤18; z∈{0,2,3,4,5,9,11,12,13,14}.

A direct evaluation of these local scalar equations gives exactly12 tuples in scalar-tuples.json. This is computational evidence, not whole-word realization. The complete Lean attempt uses a kernel decide certificate over just80 inputs (a:Fin10 and three Fin2 carries); b,c,z are computed, not independently selected. The unrestricted Nat theorem derives a<10 from the original quotient0 equation, substitutes the SAME forward equalities, and applies that fixed certificate. Its converse checks each complete tuple. The second endpoint gives the requested classification:
- z∈{0,2,3} implies a=7.
- z∈{4,5,11} implies a=8.
- z∈{12,13,14} implies a=9.
- z=9 implies a∈{4,7,8}.

The last class has three distinct tuples: (a,b,c,h,k,j)=(4,9,9,1,1,1), (7,14,9,0,1,1), (8,17,14,1,0,1). Do not collapse those carry states before the next-column argument.

Two public endpoint attempts: scalar_support_iff and first_coefficient_cases, namespace P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport. The private finite_forward certificate is used by the first. All original scalar assumptions are retained. No tuple asserts complete admissibility, physical width, a positive predecessor, orbit196 membership, or a palindrome. Researcher92 owns those bindings and the f9 consumer. P196 remains unresolved.
