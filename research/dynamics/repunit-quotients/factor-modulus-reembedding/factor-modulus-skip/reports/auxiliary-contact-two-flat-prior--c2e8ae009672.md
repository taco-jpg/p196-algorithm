# Exact two-flat ancestry of an auxiliary rank contact

This extends the verified coalescent predecessor by one actual flat clock, with a different source and target. Let `F` denote **ordinary integer reverse-and-add**, and `Phi(D)=10^digits(D)+D-rev(D)` the auxiliary map (not original). At rank p=117, take the same P53 skew and M=Phi^11(D0)+1 as auxiliary-skew-rank-contact.md. The exact integer witness in the companion script has actual width 464 throughout. It satisfies

* F²(seed) differs from the literal rank-contact source C=A Q²+L, but has exactly the same full folded pair sums and center.
* F³(seed)=F(C)=(H/100)((10Q)²−1)+(Dnew+1)(10Q−1), where H=A+rev_pad230(L) is divisible by 100, and Dnew has the exact same signed skew as D0.
* Every displayed ordinary row, the coalescent representative C, and the common target are nonpalindromic.

The exact search used the local signed coefficient equation of auxiliary-skew-rank-contact.md, with two-ended addition and two delayed signed coefficients. Local state counts peaked at 28880; three terminal contact states. Intersected with two flat predecessor layers: each layer checks low digit r+l−10l′ and high digit r+h′−10h in 0..9, output raw sum their sum, next port (l′,h′). Outer and inner port stacks both all zero, with exact center meeting; two unused zero gap pairs remain. The paired Dnew digits are reconciled by scanning from both ends of its 110-column support, reversing the last five contact columns into a terminal set. Mirrored product peaked at 67072. This is a constructive finite example, not an all-time renewal, and no arbitrary prior clock exclusion or assertion of rootlessness follows. The companion script checks the witness directly without trusting the search.
