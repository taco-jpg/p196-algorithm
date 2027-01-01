# Nonneutral mixed-tile GF² recharge and primitive exterior

2027-01-01 Pacific. **Paper induction and executed exact decimal arithmetic; not a Lean kernel certificate or an existence proof.** Read the original Opp9 stack-head-budget README and recovery.py, previous neutral-GF mixed-tile checkpoint and current main README. Current existence status remains unresolved. This is a nonlinear stock conversion rather than additional local push/pop learning.

## 1. Exact four-clock stock birth

Let the physical even-width folded seed be

    (17,18,5) ++ U_1 ++ ... ++ U_k ++ (4),   k >= 1,

where each U_i is chosen independently from the six tiles

    4  4  5  9  9 5
    4 13  5  9  9 5
    4  4  5 18 18 5
    4 13  5 18 18 5
    4  4 14 18 18 5
    4 13 14 18 18 5.

Every tile has at least three nonneutral (not divisible by nine) coefficients. The source has 6^k distinct folded words. Realize each as a finite positive integer by splitting q into high digit max(0,q-9), low digit q-high, and reading high digits followed by reversed low digits. The outer coefficient17 gives genuine leading digit8 and trailing9. For instance k=1 with first tile gives 89000000004599544599.

The exact autonomous calendar is GFGF. The folded rows are a cap and the indicated stock, with genuine raw center c twice the middle digit, or dash for even width:

    t   cap        periodic tile (except arbitrary source)   stock length    c
    0   17 18 5   U_1 ... U_k followed by 4                 6k+1            -
    1    8 17 14   9  8 9 14 18 14                          6k+1            8
    2   17 15 9    9 18 9  9 18  9                          6k+1           18
    3    8 14 6    0  9 9  0  9  9                          6k+2            -
    4   17 8 13    0 18 18 0 18 18                          6k+2            -

At t>=1 take the displayed periodic tile truncated to the indicated stock length. Thus an initially extensively nonneutral stock becomes a true centered binary period-three stock and gains one ordinary pair. In contrast to the one-GF inverse rigidity for long period-three targets, a four-clock interval can erase an arbitrarily long nonneutral stock, including irregular independent choices. This is an exact counterexample to extending the prior one-macro rigidity unchanged to two macros. It does not contradict the one-GF theorem: the intermediate source at t2 is neutral and contains nines.

## 2. Proof by exact port composition, including terminal

For each clock use spatial port (l,h,d), where l is the ascending carry entering from the left, h the descending carry leaving to the left, and d the preceding high output digit on G (zero on F). The full four-clock left/right cut is

    S = ((0,0,5), (1,0,0), (1,1,0), (0,0,0)).

At a column with input q, choose true high inlet H in {0,1}; compute

    (L,a) = divmod(q+l,10),
    (h,b) = divmod(q+H,10).

The next-row coefficient is a+b on F and a+d on G, and the next spatial port is (L,H,0) on F or (L,H,b) on G. These are the original folded arithmetic equations. Compose four such equalities in time at each column, with the intermediate row coefficient used as the next clock's input.

For each of the six U tiles, the six-column sequence of the displayed five rows has a path from S to S under those equations. All paths give exactly the same t1..4 tile words. The three-column cap table has a path from the genuine exterior root ((0,1,1),(0,0,0),(0,1,1),(0,0,0)) to S. These are finite elementary equalities, independently enumerated in certificate.js: at each column the only two possible H choices are tried, and the asserted output digit and both carry conditions are required. There is no independent assumption of a head calendar: the exterior root forces exactly the displayed overflow bits.

Concatenate the cap path with arbitrary tile paths. This gives the full carry equations up to the last complete tile, for every k and every order of tiles. The residual input is the first coefficient4 of the canonical tile (4,4,5,9,9,5). The periodic canonical continuation has the same S, so its one-cell extension and terminal checks apply to every tile concatenation. For clocks t0..3 the true terminal at the right cut after the stock has respectively:
    
    t0: l=h=0, d=4, even -> c=8;
    t1: l=1,h=0, c=8 -> c=18;
    t2: l=h=1, d=0, center c=18 -> one new ordinary pair, even;
    t3: even -> even.

More explicitly, the cyclic table at the residual position uses the period-six port sequence. At t1, index1 of the t1 row has l=1,h=0,d=0; c+l=9 produces high carry0 and c'=18. At t2, index1 has l=1,h=1,d=0; c+l=19 produces high carry1 and middle digit9, so the new ordinary pair is 9+0=9, precisely the second coefficient of the t3 tile. At t3, index2 has l=h=0, so flat even parity is preserved. The t0 index1 port is (0,0,4). Since stock length differs from these residue positions only by multiples of six, the same equations apply for every k.

Every row has an odd folded coefficient: q0=17 at t0,2,4; at t1 the cap has17; at t3 the stock has9. A decimal palindrome has only even pair sums, so all five genuine physical rows are nonpalindromic. This argument proves arbitrary-k stock birth and four-clock avoidance by port concatenation; the direct integer tests are independent checks, not extrapolation.

## 3. Primitive exterior obstruction

The particular source cap (17,18,5) cannot itself be produced by any previous reverse-and-add clock, independently of the chosen tiles or length. A growth output has q0 <=10. For a flat predecessor of q0'=17 the exterior equation 2q0+b=17 forces q0=8, b=1. Thus the next column has l=0 and h=1. Its high inlet H requires q+H>=10. If q=9, H=1, then its output is 9; if 10<=q<=18, its ascending digit is at most8 and descending digit at most9, so output is at most17. Hence the required second coefficient18 is impossible. (The family has sufficient ordinary width at both clocks.) This is a complete arithmetic obstruction, not a cap bound. The new birth cannot repeat by returning to that exact cap; a different exterior is essential.

An exploratory 8-clock FFFF-GFGF synthesis from four-flat cyclic predecessors of the canonical six-cell source hit a 400000-state limit (400036 seen, 376957 pending); no absence conclusion. The six-tile birth is the concrete positive result; it is not an inductively closed return.

## 4. Reproduction and status

Executed the exact source certificate.js using JavaScript BigInt integer arithmetic:

    tileLoops: 6
    concreteSeeds: 1554
    exactDecimalTransitions: 6216
    nonpalindromicRows: 7770
    flatPrefixPredecessors: 0

All possible tile choices for k=1..4 were checked. The source independently checks full-port closure of each tile, cap, cyclic residue at the actual terminal and direct original decimal integer transitions. Lean 4.19 executable was not present; no new Lean kernel result, altered definitions, sorry/admit/native_decide, Work or Codex. The remaining gate is a contact-to-birth return with an exterior that has genuine ancestry, recurrent head and nondepleting stock. This birth resolves neither the repeated Opp9 stack recovery nor the existence problem.
