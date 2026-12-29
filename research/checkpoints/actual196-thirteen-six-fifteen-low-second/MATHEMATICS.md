# Actual thirteen-prefix low-second selection

Status: complete Lean draft; independent source review 和 actual native verification pending. P196 remains UNDECIDED.

For every supplied canonical actual196 row of width at least5, the four endpoints assert:

1. Prefix [3,8] has third entry at most15.
2. Prefix [6,17] has third entry at most11.
3. Prefix [13,15] has third entry at most4.
4. Prefix [13,6+9r,8+9s], with r,s at most1, forces r=0.

The first bound excludes a nongrowing predecessor [1,14] using accepted Actual196OuterOneGlobal's second-entry bound10 on the SAME actual predecessor. A growing predecessor has [12,5+9a]; the next delayed residue is at most6, hence third output at most15.

For [6,17], a growing inverse has outer15 和 its second output cannot reach17. The nongrowing inverse is SAME actual [3,8,x]. Bound1 gives x≤15; the exact folded cell with incoming carries (0,1) gives output≤11.

For [13,15], a growing inverse contradicts the actual low carry equation at index1. Its nongrowing inverse is SAME actual [6,17,x]. Bound2 gives x≤11; the exact folded cell with incoming carries (1,1) gives output≤4. The final endpoint eliminates r=1 because the supplied third entry is at least8.

This removes one proposed growing inverse alternative of M194's a=0 branch [4,10,14]. It does not eliminate the remaining [13,6,8+9s] source, establish a global invariant, or prove P196. No accepted theorem is recompiled by this source publication.
