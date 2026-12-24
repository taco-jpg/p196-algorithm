# Incoming1000 original source-prefix consumer

Status: complete frozen Lean source, pending its first isolated native gate. This records the target and proof structure, not an accepted result. Original raw source and all accepted imports are unchanged.

For a complete source q of width L>=2, assume one overflowing addition followed by three nongrowth additions ending in a palindrome. With a=q(0),x=q(1), the target necessary restriction is either a=10 and x avoids2,7,11,16, or a=11 and x belongs to{0,2,3,4,5,9,11,12,13,14}. Original admissibility already bounds x<=18.

The post-overflow width is L+1 and its first coefficient is a mod10+1. Both subsequent carry layers start in the actual product state0, whose first label is at most2. The original terminal carry1 then forces a=10 or11. The exact second coefficient is (x+1)mod10+(a+floor((x+c)/10))mod10, with c the SAME original reflected incoming carry at L-2. First-edge and second-mask facts share the exact product state at position1. No freely chosen carry or independent temporal word is substituted.

The canonical adapter constructs the literal first overflowing output with canonical_next_overflow. A complete function equality identifies its columnSum with the original nextColumns. Applying accepted canonical_three_nongrowth_small to step(n) gives all-position smallness of the row before the fourth output from the remaining three terminal-carry-zero hypotheses and supplied palindrome. The raw whole-word theorem then applies to the original source.

The actual196 adapter keeps canonical orbit196(t), the original four carry decisions1,0,0,0, width L>=2 and exact palindrome at t+4. The final contrapositive excludes that palindrome for a source prefix outside the stated classes. There is no first-hit minimality assumption or even-width restriction, and no all-time P196 conclusion.
