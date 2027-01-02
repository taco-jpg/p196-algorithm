# Exact extremal slack and the near-extremal physical calendar

2027-01-02. Companion to [Multiplicative rank budget](MULTIPLICATIVE_RANK_BUDGET.md). Same whole-epoch actual guards and birth family. This is a necessary restriction, not a constructive recurrence or exclusion of all multiplicative factors.

Assume the initial three-cap birth is itself one of the 18 large-rank accepted cap types in the terminal-relay theorem (hence its i belongs to {2,4,5,6,7}). A chain of such immediate births at sufficiently large ranks must satisfy this source constraint after its first actual appropriate birth. The following exact bound is stronger than 7r<=5r': equality is impossible.

Let F denote total flat clocks (borrowing or not), G actual growth clocks, P the exterior potential of the previous theorem, q0 and qW the initial and final old-epoch actual outer raw sums. Set the head slack

    H = 3G + P(qW) - P(q0) - F.

This is a nonnegative integer, the sum of local flat excesses P(q')-P(q)-1 plus growth excesses 3+P(q')-P(q). All are nonnegative by the exact head inequalities. If 5r'=7r, the earlier stock ledger gives 4B=3G; cooldown implies F>=4B=3G. Thus H<=P(qW)-P(q0).

For i>=4, q0=2i+3>=11 forces initial actual G. Every G from q>=11 reduces P by at most2 (substitute q'=1+q mod10), so this first edge already contributes slack>=1. But P(q0)>=3 and the final contact qW=i'+1<=8 has P<=3; hence H<=0, contradiction.

For i=2, q0=7 forces F to14 or15, then G to5 or6. Both are actual physical head equations, with no unknown interior assumptions other than the real binary carry. P starts2 and ends2 over these two edges, so their total slack is 3-1=2. But P(qW)<=3 implies H<=1, contradiction. These exhaust the accepted i. Thus 5r'>7r; because r,r' odd, 5r'-7r is even and therefore at least2. An initial isolated non-admitted cap is not covered by this strengthening.

## Near-extremal selected calendar

For a positive-slack return write d=5r'-7r>=2. The exact ledger gives 3G-4B=2d. Hence

    H <= 3G+1-4B = 2d+1.

The only G with zero head excess is q=10 ->1, verified by the finite threshold formula. Therefore at most 2d+1 growth clocks can have a different head, and the sum of flat excesses is bounded by the same budget. Between consecutive optimal G clocks the exterior starts1 and must reach10 using only flats. One flat can give at most3, two at most7, four at least16. Consequently exactly three flats occur, and solving 2(2(2+a)+b)+c=10 for binary a,b,c gives (0,1,0). The complete head is 1->2->5->10->1, a genuine GFFF block (up to phase rotation).

This shows why a nearly extremal repeated reset would need arbitrarily long GFFF runs with the B cooldowns synchronized. The formal limiting calendar has four GFFF blocks, four G and twelve flat clocks of which three are B; ten old stock digits are consumed and seven cap columns added over 16 clocks. It would implement the required approximate multiplicative stock geometry if actual physical body, exterior and center could be coupled, plus nonzero slack for the start/end exceptions. No such coupled full word is produced here.

A simple stationary 16-clock packet insertion at the inner cap with fixed exterior phases is already blocked by the prior [R16 exterior traversal](../r16-mixed-exterior-block-20270101/README.md): its fully enumerated exact stationary GFFF T16 relation has no arbitrary-width exterior (maximum spatial depth12). An inner cap insertion that repeats the same outer-to-inner phase template over arbitrary cap widths would imply precisely such an exterior. This is a scope transfer of the prior paper computation, not a new kernel result, and does not rule out nonstationary phases or variable duration, nor any return at larger slack.

## Verification status

`ImmediateBirthExtremalSlack.lean` imports the local `ImmediateBirthRankBudget` draft and certifies the exact head inequalities/unique ideal head phase, arithmetic contradictions and slack budget; strict Lean 4.19 and official checker are pending for both modules unless a later receipt is supplied. The full actual master epoch adaptation remains in the paper. No cap or trajectory scan is performed. No all-time witness.
