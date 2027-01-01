# Exact cross-role coalescence and the remaining renewal obstruction

Companion to the four-clock heterogeneous role-transfer theorem. This is a paper proof, not Lean-accepted or an all-time Lychrel certificate.

Let L=24m be the actual width of any source in README.md. Its actual first successor N1 has leading twelve digits P=375336350613 and trailing twelve digits Q=416142733563. The reflected trailing digits are 365337241614. Change the two reflected pairs at exterior offsets 0 and 2 (offset zero is the outermost pair), decreasing the left digit by 1 at offset 0 and increasing it by 1 at offset 2, while doing the opposite on the right. All four modified digits remain in 0..9, the leading digit remains positive, and the mirrored pair sums are exactly unchanged.

The resulting positive integer is

M1=N1-99*(10^(L-3)+1).

Its leading twelve digits are 276336350613 and trailing twelve digits 416142733464. Thus M1 has actual width L and is nonpalindromic (head 2, units 4). All mirrored digit pair sums, including the unchanged true central pair, coincide with N1. By the literal digit-sum addition formula, T(M1)=T(N1)=N2 exactly, with no change to any carry.

Because L is divisible by 24, 10^(L-3)=1 mod37 and 10^(L-3)=10 mod101. Consequently M1 is 0 mod37, 0 mod3 and mod11, and 22 mod101. The actual N1 is 0 mod3, mod11 and mod101 but 13 mod37. These two genuinely different multiplier roles coalesce in exactly one original step. In particular M1 is divisible by 111 but not by 101; N1 is divisible by 3333 but not by 111. This works for arbitrary packet multiplicities and orders.

This is a construction of another finite initial integer with the same subsequent actual orbit, not a license to replace the physical state N1 on that orbit. The physical safety of N1 and M1 was established separately.

## Direct and same-next reentry barriers for this specific packet family

The initial source widths are

L=24m, m=13+62h+76k, h,k>=0.

All m are odd. The exact width of N4 is L+1, and T(N4) has width L+1 or L+2, because an ordinary reverse-and-add step on a positive integer increases width by either zero or one. For every source S in the original packet class, the exact first-step width is its source width, necessarily 24 times an odd integer. Thus neither N4 nor T(N4) can coincide with S or T(S) in the corresponding direct or same-next test. More generally, after N3 the width is at least L+1 forever; any direct return to an original source must have width at least L+48 (the next larger odd block count differs by at least 2). It cannot occur before original time 48. Any same-next reentry with a source S must satisfy T(N_t)=T(S) with width at least L+48 and therefore t>=47.

These are necessary conditions only, not exclusions of all later variable-time returns. The packet family needs a genuinely new phase-offset/rank-changing reembedding, or a different safety invariant, to close. None is supplied by the four-clock theorem or this coalescence identity.

Independent exact replay checked three distinct source widths (312,1800,2136) for all stated coalescence equalities and divisibility; the argument above is exact at every allowed width. No Lean compiler was available in the local environment.
