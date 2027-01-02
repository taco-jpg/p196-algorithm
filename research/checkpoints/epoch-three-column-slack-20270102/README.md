# All-calendar three-column stock potential, January 2, 2027

**Status:** an exact unbounded necessary inequality, certified by exhaustive local carry arithmetic and telescoping. Not a birth-to-birth macro; no all-time Lychrel seed. Lean drafts published, kernel execution pending.

## Source and scope

Read [epoch-terminal-consumption-relay](../epoch-terminal-consumption-relay-20270102/README.md), its [rank budget](../epoch-terminal-consumption-relay-20270102/MULTIPLICATIVE_RANK_BUDGET.md) and [extremal slack](../epoch-terminal-consumption-relay-20270102/EXTREMAL_SLACK.md), [master caps](../centered-nine-master-debt-contact-20270102/README.md), [immediate rebirth](../contact-immediate-rebirth-20270102/README.md), [contact safety](../centered-nine-contact-safety-20270102/README.md), and [R16 exterior](../r16-mixed-exterior-block-20270101/README.md). Original step and existence proposition unchanged. No repository-wide novelty claim.

The local relaxation below covers arbitrary nonstationary calendars, not a fixed-clock exterior grid. It does not assert that a sequence of its edges has a single physical whole-word lift.

## Exact projection

Let the actual numeral be A 9^s C with maximal centered stock, s>=1, equal exterior cap widths m>=3. Let Q be the outermost raw pair sum and x,y,z be the first three raw pair sums from the stock boundary outward. Thus 1<=Q<=18, 0<=x<=17, 0<=y,z<=18. The cap widths never decrease before first contact. At m=3 the head and third inner pair coincide; the relaxation intentionally forgets this constraint, so it remains an overapproximation.

Use a in {0,1} for the actual low carry into the third inner pair, h in {0,1} for the actual high carry into the exterior head. The high carry from the actual stock into the first cap pair is one. Compute:

    lz0=z+a; ly0=y+floor(lz0/10); lx0=x+floor(ly0/10)
    hx0=x+1; hy0=y+floor(hx0/10); hz0=z+floor(hy0/10)
    b=1-floor(lx0/10)
    Lx=lx0 mod 10, Ly=ly0 mod 10, Lz=lz0 mod 10
    Hx=hx0 mod 10, Hy=hy0 mod 10, Hz=hz0 mod 10

These are literal ordinary carries. In a flat nonborrow F, the paired digits are unchanged in alignment, so the new state is

    (2Q+h, Lx+Hx, Ly+Hy, Lz+Hz).

In a flat borrow B, the actual inner added pair has digits 9 and 8, moving the old inner pairs one place outward, so the new state is

    (2Q+h, 17, Lx+Hx, Ly+Hy).

In a genuine growth G the old central stock loses one nine; the high cap gains a digit and the low cap begins with the actual digit 9-b. The true shifted alignment gives

    (1+Q mod 10, 9-b+Hx, Lx+Hy, Ly+Hz).

The F/B branch requires 2Q+h<=18; B is selected precisely by b=1. G requires Q>=9. Treat a,h and the head choice independently, admitting extra edges. These are all necessary transitions at the real stock boundary, including exact exhaustion; the sole overshoot (s=1, flat B) is not included because the actual center is then 8. The projection starts from m>=3, not a padded or fictitious center.

## Exact finite potential and unbounded induction

Enumerate the 116,964 states and all deduplicated admitted edges of the formulas above: 234,099. Give an edge weight +3 for B, -2 for G, 0 for F. Starting with p_0=0 at every state, use simultaneous relaxation

    p_(j+1)(v)=max(p_j(v), max_{u->v}(p_j(u)+weight(u,v))).

The integer computation stabilizes at round 31 (including the equality test), with range 0..6. Independently verify EVERY edge satisfies

    p(v) >= p(u)+weight(u,v).

This last finite check is the certificate; it does not rely on a trajectory horizon or assuming the relaxation will stabilize in general. Telescoping over any finite physical prefix gives

    3B + p(start) <= 2G + p(end) <= 2G+6.

Induction on path length imposes no bound on rank, number of clocks, phase changes, or intervening packets. The finite check is a universal check of the local inequality, not a finite-orbit substitute for an induction proof.

For a large immediate return to a three-cap birth, the unique true contact folded row is [i'+1,i'+k'+1,k',9^r'] in outer-to-inner order. For r'>=3 the terminal projected state is (Q,9,9,9), Q=i'+1 in 2..8. The exact potential values at those seven heads are [1,1,2,2,2,2,2]. The source projection for Y(i,k,r) is (2i+3,2k+1,2(i+k-9),2i+3). Combining exact old-epoch stock and actual width ledgers

    2r=G+2B, 2r'=2r+G

with the potential gives

    10r + p(start) <= 7r' + p(end) <= 7r'+2.

In particular 7r'>=10r-2, replacing the previous asymptotic 7/5 lower multiplier by 10/7, and 5r'-7r >= (r-10+5p(start))/7. This forces linearly positive slack, not merely strict slack. The previous upper bound r'+1<=2r still holds for the odd three-cap family. Neither this inequality nor its proof excludes all larger multipliers.

### Variable target caps

The same theorem does not require a return to the old cap width. If the old stock s is exactly consumed and the new stock s' is born in one additional FLAT step, with source/target cap widths m,m', then s=G+2B and s'+2m'=s+2m+G. Hence

    10s+14m <= 7s'+14m'+12.

A growing birth instead adds one to the right-hand width ledger, so its analogous bound has constant 19 rather than 12. These inequalities quantify the required tradeoff between stock renewal and new exterior cap width, without assuming stationary positions. They are necessary, not a construction.

## Actual source-linked control

The literal finite source

    929099999999999909999999909999999953719008264462800917355371900806

has true centered stock two and follows four original steps GFGF, with widths 66,67,67,68,68 and stock lengths 2,1,1,0,62. The fourth output is exactly Y(2,8,31)=418 9^62 913, an admitted three-cap birth; every source and output is nonpalindromic. Its potential is three. A renewed three-cap rank would have to be at least 45, including odd-rank rounding.

From this actual birth, the next complete epoch has G=44, B=9, F=50, length 103, width 112 at exact contact. Its next literal output has zero stock, so this particular root does not immediately renew. All 108 original steps from the initial source, plus the source itself, are nonpalindromic in the exact replay. These are finite controls, not the proof of the all-calendar inequality or a Lychrel witness.

The checker also checks the actual full-column carries and projection on 4,017 independent deterministic literal controls, rather than only comparing simulated raw rows. It regenerates and checks every encoded table entry. The independently implemented Python relaxation agreed on the state count, edge count, convergence round, potential range and endpoints. The true physical epoch safety from the provider is not weakened.

## Positive-slack local target and remaining failure

A tight cycle of the relaxed graph starts at (Q,x,y,z)=(11,17,9,9) and has calendar

    GFFGFBFGFFFGBFFGFBFGFFB

It has length 23, G=6, B=4, F=13, exact stock debit 14 and cap-width gain 10. Thus 3B=2G, and its slack 3G-4B is 2. The complete projected state sequence is in the checker output. The local bound cannot be improved asymptotically within this relaxed graph, because that cycle attains its ratio. This is a prospective boundary target only: there is no proof that the same finite physical word realizes successive cycles, nor that a terminal contact has a sufficiently long raw-nine suffix. No extrapolation of this local cycle is permitted. The fixed GFFF extremal stationary route is excluded by earlier work; the genuinely nonstationary larger-slack/variable-cap route remains open.

## Reproduction and Lean

- [check.js](check.js): executed exact JS certificate and literal replay, published at commit 68956e30c258d6679604cc966b8ca0a31fcc12b2. Run node check.js (or --table for compressed potential data).
- [ThreePairPotential.lean](ThreePairPotential.lean): finite certificate split by head/inner coefficient, projected path induction, terminal and variable-cap arithmetic. Published commit 33d952844ff741bb829f13e031109c7c08043f4a.
- [LiteralRoot.lean](LiteralRoot.lean): literal 108-edge finite trace and original orbit equalities, imports the unchanged original definitions. Published commit 896ee49ccb75311cc45179eefe8a15434e28659e.

Both Lean files are drafts pending strict Lean 4.19 kernel execution and official checker. Local lean/lake were unavailable. No custom axioms or proof placeholders were introduced, no native decision proof was used, no successful kernel audit is claimed. The whole-word projection from the master cap table is proved in the paper and differential checked, not claimed formally connected in the Lean draft. DecimalLychrelExistence is unresolved. The remaining required work is a full physical variable-packet lift from an actual reachable root, with an inductive return, not another local or finite relay.
