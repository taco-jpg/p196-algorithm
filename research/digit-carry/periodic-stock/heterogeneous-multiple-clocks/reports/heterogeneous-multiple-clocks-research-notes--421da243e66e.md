# Heterogeneous multi-clock late aliases and relative charge (2027-01-01)

Status: exact compositional finite result; no Lychrel existence theorem. Source blobs 9b0669aa82ba1c0d61bb76af6dcbd83f4a2339c5 and f8f5336e7ed127d6d7441a3dc822747e49579a75 inspected. Local standard-library replay PASS 350 independent literal cases and all prefix/tile/terminal carry certificates. Lean 4.19 source draft uncompiled: compiler unavailable.

A=[1,3,7,7,3,1,9,5,9], B=[1,3,3,1,9,5,9,5,9]. Both original paths meet at column 8 at port (5,3,31,2). Instead of appending 9, append [9,7,9,5,9], giving C=A[:8]++[9,7,9,5,9] and D=B[:8]++[9,7,9,5,9]. Both close at original seam, emitting 4^9 [8,7,7,8]; their age3 folded words are different.

P=[13,5,9,5,9]++A^3, E=A^3. Tiles X=A^3, X'=B^3, Y=C++A^3, Y'=D++A^3. For any finite tile word containing Y or Y', raw folded P++tiles++E, doubled center 0, has genuine calendar GFGGFFFFGFGFGFFFGF and all 19 ages safe. Numeric representative uses high min(q,9), center digit0, reversed low max(q-9,0). Age4 output X/X'=4^27, Y/Y'=4^9 [8,7,7,8] 4^27. Alias choices yield identical physical age5 numbers. Region lengths/order independent.

Full seam vector per clock (9,3,20,2,0,0,3,3,31,0,4,0,37,3,3,0,4,0). Center sequence 0,None,None,0,None,None,None,None,None,18,18,None,None,10,2,4,10,None,None. Prefix reaches common seam; each tile walk closes at that seam at every clock; suffix accepts actual center. Thus arbitrary words proved by concatenation induction, not by finite sampling. Odd folded sum witnesses in fixed prefix at every age except6, at which Y/Y' supplies the witness.

**Conditional global nonerasure.** For folded q_i, x_i=q_i+l_i-10*l_(i+1), y_i=q_i+h_(i+1)-10*h_i. F outputs x_i+y_i, G outputs x_i+d_i with d_(i+1)=y_i. Set V_i=l_i-h_i (+d_i for G). Exact integer identity: q'_i-2q_i=V_i-V_(i+1)-9(l_(i+1)+h_i). Hence at any closed seam sum(q')=2sum(q) mod9. Comparing equal-width closed-seam regions, relative charge doubles mod9 for arbitrary F/G clocks. At age4, Y has charge14=5 mod9 against homogeneous 4 reference. The reference stock phases cycle4,8,16,14,10,2. Conditional on actual closed seams, its charge can never vanish. Thus a simultaneous exact closed-seam return to a homogeneous same-width stock is impossible; moving-seam flux is required. This is not a palindrome obstruction or an actual recurrence.

Constant 4^7/10^6 stock mixtures tested reach a palindrome at age6. Nonconstant late alias avoids that but widens under G and consumes fixed padding. Actual all-time head/center renewal or recursive variable-rank substitution is unproved. No infinite tape or finite simulation is presented as an existence theorem.

Next precise objective: derive a variable-width two-port renewal allowing quantifiable seam flux between differently charged finite regions while preserving true exterior/center carries and an asymmetry witness. Do not merely increase padding for each finite horizon.
