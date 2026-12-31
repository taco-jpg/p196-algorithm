# Whole-word centre and reflection obligations before computation

The old prescribed48-digit fixture remains unchanged. It satisfies its complete guard and relative first palindrome, but its oldest prefix [15,6,5] fails the original FwdW3 lookup. The earlier9336 fixture has oldest prefix [15,6,6], which has no retained row in the already sealed growing-mode compatibility table. Neither is being repaired or silently substituted.

For a whole canonical row d of width N, q_i=d_i+d_(N-1-i), c_0=0 and c_(i+1)=floor((q_i+c_i)/10). The next digit row is exactly (q_i+c_i) mod10, with the terminal carry appended iff c_N=1. Hence every next paired row is recomputed from both reflected output digits; no independent inner carry can be chosen.

Nongrowing map: Q_i=2q_i+c_i+c_(N-1-i)-10(c_(i+1)+c_(N-i)).
Growing map: Q_0=q_0 mod10+1, and for 0<i<N,
Q_i=q_i+q_(i-1)+c_i+c_(N-i)-10(c_(i+1)+c_(N-i+1)).
Both formulas are direct output-digit/reflection identities. The implementation below uses the complete output digit row, so all endpoint and centre equations are enforced rather than inferred from a prefix.

At width48, the oldest paired row is symmetric with even length. Every entry0..18 is realizable as a digit pair; a canonical leading digit is fixed explicitly. If the oldest map is nongrowing, p and g have width48; if growing, they have width49. The p->g map must be nongrowing. The guarded g map grows once, so its first successor R has respectively width49 or50. Both later maps are required nongrowing.

For the full SourceGuard at g of width P, accepted sourceCoefficient_eq_next identifies every source coefficient with the SAME R_i. The guard is exactly LowGuard(R_i,cR_i,cR_(P-i)) at every0<=i<=P. Reflection exchanges the two carry inputs; it does not choose new inputs.

If R has odd width2M+1 (the oldest nongrowing mode here), its centre coefficient R_M is twice its actual central digit and is even. Both guard ports are the same cR_M. The centre guard is therefore R_M mod10+cR_M<=4, because R_M cannot equal9.

If R has even width2M (the oldest growing mode), its two central coefficients agree. The shared ports are cR_(M-1) and cR_M with cR_M=floor((R_(M-1)+cR_(M-1))/10). Both reflected guards are the same LowGuard value with those ports exchanged. The next carry is also computed from the identical second central coefficient. No prefix-table bit is allowed to bypass either meeting equation.

The finite domain below tests complete symmetric column fillings through those centres. Each candidate must satisfy the four stored shared carry ports, both full maps, complete100 clock, every SourceGuard position, and no palindrome before the fifth relative step. Original FwdW3 membership comes only from the stored635 rows, followed by a direct original-tree lookup for a selected witness. The original classifier is not regenerated.

A canonical digit realization is constructed only after a whole-column solution passes. Its low/high outer digits are fixed1/2 in nongrowing mode or6/9 in growing mode. A bounded residue dynamic program chooses the other actual digit splits with digit bounds0..9 and total residue0 modulo11. The paired sums fix residue modulo9. Nonzero actual196 residue phase is required, using the six already stored necessary phase residues for clocks113..118. This is a necessary-residue match, never an assertion of actual orbit occurrence.
