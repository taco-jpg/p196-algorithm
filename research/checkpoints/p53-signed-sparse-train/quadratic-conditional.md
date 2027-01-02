# CONDITIONAL quadratic P53 finite-witness criterion

**No witness has been found.** This is a concrete sufficient finite feasibility target for a decimal Lychrel seed, not a proof of existence. Two exploratory exact-digit MILP runs (literal scalar return and weaker terminal coalescence) reached their time limits without a primal candidate. No infeasibility theorem follows.

The 25 outer signed cap pairs A_t,E_t are copied from the exact twelve-phase P53 cap recurrence, with its growth accounting through two cycles. The true cap width is d_t=54+floor(t/4), t=0..24. There are six original growth clocks in the 24-clock macro. In particular A_24=10^6 A_0, E_24=E_0.

For a positive scalar tape W_t<10^{d_t}, define its signed middle coefficient B_t=-W_t when E_t>0 and B_t=W_t when E_t<0. The finite witness consists of W_0,...,W_24 satisfying the exact signed middle response at each of the 24 clocks, and the terminal scaled same-next equality for the middle coefficient. All outer cap bounds, borrow signs, outer coefficient responses at every phase, and the final outer scaled same-next equalities are **proved by kernel computation** in the Lean module. A finite nondivisibility check comparing the reflected top cap and low cap proves nonpalindromicity at every phase, independent of the unknown W.

Writing V_t=W_t-1 and R_d for reversal padded to d places, the scalar feasibility equations are:

- if E_t and E_(t+1) have opposite signs: V_t+R_d(V_t)+V_(t+1)=10^d-2;
- otherwise: V_t+R_d(V_t)-V_(t+1)=10^d;
- terminal: V_24+R_60(V_24) equals (1000V_0+999)+R_60(1000V_0+999).

In particular these equations enforce the physical signs, not just the absolute-valued recurrence. The final condition can be expressed by mirrored raw digit sums: the 60-digit folded raw word for V_24 is obtained by putting three outer pairs of 9 around the 54-digit raw word for V_0.

Let T=10^r, r>=60, and N_t(T)=A_t T^2+B_t T+E_t. The proof constructs the actual normalized decimal blocks with exact borrows via the original signed block oracle. It proves:

1. Every N_t has true width 2r+d_t and is an actual nonpalindrome.
2. f(N_t(T))=N_(t+1)(T) for t<24.
3. f(N_24(T))=f(N_0(1000T)), by the finite coefficient seam.
4. For the single finite root N_0(10^60), all N_0(10^(60+3j)) lie in its original safe undirected component. Those vertex values are unbounded. The original safe-component theorem then gives IsLychrel of that root.

The Lean module QuadraticCoalescent.lean imports SmallSignedBlock from research/checkpoints/aligned-pulse-rank-migration/ (exact verified blob 30dba8c7ea54149e74212426a84520440bafb89a), which in turn imports CompressedRankBridge from research/checkpoints/compressed-rank-relay/ (0ad15817952104d8324601507c50724a422ed291) and the original project foundations. Compile those two modules under their respective module names in LEAN_PATH before compiling QuadraticCoalescent.lean. Strict Lean 4.19.0 and independent official lean4checker passed the exact module, all eleven printed endpoints using only standard Lean axioms. No synthetic arithmetic operation or modified palindrome definition is used.

The principal endpoint Fusion196.QuadraticCoalescent.scalar_witness_lychrel is conditional on ScalarWitness, which is just the finite set of scalar arithmetic conditions above. The module does not contain a value inhabiting ScalarWitness.
