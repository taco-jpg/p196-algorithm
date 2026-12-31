# SAME neutral c=0 seventh coordinate

Status: SOURCE_ONLY_UNCOMPILED.

The starting history is the complete selected whole-neutral source 59a26e64d20b99c8b315bdc828c3a4fb25c7f6a5. Its outer predecessor P has reflected sixth carry zero. Its SAME inner predecessor R, when c=0, has a=1, b=1, low sixth carry one, reflected sixth carry one, and exact head [1,7,7,8,14,11].

Write x=R6, y=P6, A=carry R 7 and B=carry R (n-7). The unchanged nongrowing cell at coordinate6 gives A<=1, B<=1, 1=(x+B)/10, and y+10*(A+1)=2*x+1+B. The reflected recurrence for the SAME P gives 0=(y+carry P (n-7))/10, hence y<=9. The R reverse equation and B<=1 give x>=9. The emitted balance, y<=9 and A<=1 give 2*x+1<=29, hence x<=14.

The proof uses width12 already present in the outer history to supply the private interior guard7<=n. It adds no caller width or age premise. Both maps and both canonical rows remain exactly the original witnesses. The inner predicate is the entire old inner body followed by c=0 -> (the exact seven-prefix and the two bounds). The outer predicate changes only its inner predicate name. Projection recovers the original whole history.

The outer P reflected-sixth-zero field is essential to this argument. The hand-chosen local assignment x=15,y=12,A=1,B=1 satisfies the R cell but violates P reflected-sixth-zero. This is a local equation fixture, not an actual-orbit occurrence or a complete-row counterexample.

No inverse graph, original orbit, old finite certificate, accepted supplier proof or native compiler was run. Root owns the six seven-prefix seed computation and its later exclusion.
