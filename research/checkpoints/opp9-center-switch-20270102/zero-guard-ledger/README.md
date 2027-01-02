# Exact zero-guard depletion in the targeted 21-clock switch

2027-01-02. Specific application to the conditional balanced return at e679554db7f4297cef29fba9e735433f6fd3fbab, not a new claim of a complete orbit. The old one-front facts are already available in `lean/P196/UniformZeroCap/Front.lean` (body1_front and body0_front) and `research/checkpoints/crt-complementary-multipacket-rank-relay-20270101/README.md` (right edge of a separated packet), also `zero-doubleton-protected-branching/README.md`. We combine those two directions into the exact *interior zero interval* ledger for the new H / T geometry. There is no comparison between a fixed exterior index and a moving true center.

## Exact two-edge budget

Use exterior-to-center absolute folded indices (zero-based). Suppose q_j,q_a>0 and q_(j+1),...,q_(a-1)=0 with B=a-j-1>=1, and both boundaries lie in ordinary folded positions, separated from the true center. Track this particular zero interval, not a newly selected distant zero run. Let l_i be the actual ascending incoming carry at i, h_i the actual descending outgoing carry, so l_(i+1)=floor((q_i+l_i)/10) and h_i=floor((q_i+h_(i+1))/10). Let A_i=(q_i+l_i)%10 and C_i=(q_i+h_(i+1))%10 be the two actual emitted digits. The ordinary folded next row uses q'_i=A_i+C_i on F, and q'_i=A_i+C_(i-1) on G (leading1 at i=0). These formulas use the old and new physical widths; all claimed local indices are away from the true center.

Zeros reset both outgoing carries to0. Hence h_(j+1)=0, l_a=0, and every strict interior zero emits 0 on both sides except the two edges: ascending digit at j+1 is c=l_(j+1), descending digit at a-1 is d=h_a.

At F:
* If c=1 the left nonzero front advances to j+1. If c=0, then q_j<10 and C_j=q_j>0, so the front remains j.
* If d=1 the right nonzero front advances left to a-1. If d=0, then q_a<10 and A_a=q_a>0, so it remains a.
* No internal zero acquires a nonzero coefficient outside these edge emissions. When B=1 both may hit the same cell: this is contact, not a negative physical gap. As long as the same separated interval persists, its exact length is B'=B-c-d.

At G:
* The new coefficient at j+1 is c+q_j%10>0 (for q_j=10 the carry c must be1). The left front advances exactly one.
* At a, the new coefficient is q_a%10+d>0 (for q_a=10 d=1). The right front stays at a, and the high stream from the final zero is shifted into this coefficient, not into an earlier position.
* Every intervening coefficient from j+2 to a-1 is zero. Thus B'=B-1 if still separated; B=1 is contact.

Consequently, until contact, B_t+G_t+E_t=B_0 with G_t the number of genuine growths and E_t the total c+d over actual flats. E_t is nonnegative. This exact identity concerns absolute exterior indices of *both* physical fronts; the center width can grow independently without regenerating an interior guard.

## Applying it to the actual 16 / conditional 21-clock source

The new conditional switch specifies H 0^L T 9^M followed by its physical center. H and T are nonzero finite exterior packets. Even if the entire genuine head calendar W=GFGFFGFGFFFGFGFFGFFGF were realized and its tip/center/stock returned, its G count is8. Every uninterrupted repeated W would spend at least8 cells of the tracked zero interval per return, so a finite L cannot support indefinitely separated repetition. After k complete returns with a positive remaining zero interval, 8k<L. This is a separate global obstruction to the *separated* recurrence, beyond the head8 gate at t16. It does not exclude a genuine contact/rebirth, a different separator, or safe continuation across contact.

The independent check below reuses only the published actual t0..16 rows (no conditional or future clock is represented as literal). For L=M=64 the tracked gap lengths at t0..16 are

    64,63,62,61,61,61,60,60,59,59,59,57,56,56,55,55,55.

At t16 the gap loss9 is exact: six G and three flat edge carries. Additional L and M merely add homogeneous stock before the first contact; no longer finite choice can turn this same interval into a replenishing one. No compatible full literal 21-clock head was established by this research. A two-column carry projection permits scalar head15 recurrence, but is not a true head synthesis, and it cannot repair the zero-guard budget.

ZeroGuardBudget.lean is the compact local arithmetic and abstract prefix sum proof. It does not pretend to re-prove the whole original transducer; the physical adapter above uses the original bidirectional carry equations and the existing front results. New source strict/kernel replay pending. No new horizon or cap sweep.
