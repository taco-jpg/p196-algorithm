# Signed affine physical seam scout (2026-12-31)

**No Lychrel seed or closed all-time macro.** This is an independent constructive scout, not a verified Lean endpoint. The original operation is unchanged. The overlap source was read from main; the proposed virtual-end draft SHA 8834c654114204d4ba2dfd6d34b5f78041db48cd was not retrievable as a commit (422), so this construction does not depend on it.

## Exact moving-seam transduction

Represent a low-to-high ordinary digit word by canonical runs (d,a,b), each consisting of a*n+b copies of d for every integer n>=N. Require a>=0, all lengths positive, 0<=d<=9, and last digit nonzero. Negative b is permitted; it is an exact signed seam offset, not a negative number of physical cells. Distinct long stocks are correlated by n but may have different rates. All affine comparisons use lexicographic (a,b) order, raising N to ensure every strictly positive affine difference really is positive. The reversal is precisely the reversed run list, including the true center and every column.

Refine both lists at their combined cuts. A segment with constant digit sum q and affine length m is normalized exactly as follows, with incoming carry c in {0,1}:

    c' = floor((q+c)/10)
    output = [(q+c) mod 10] ++ repeat((q+c') mod 10, m-1)
    outgoing carry = c'

Indeed c -> floor((q+c)/10) is constant for q<9 or q>9 and identity for q=9; hence its second application does not change c'. Every affine segment is treated in genuine low-to-high order, from carry zero, and the actual final carry is appended. Merge adjacent equal digits. This is exact original reverse-and-add for all n>=N, not inference from a few sample widths. A canonical nonpalindrome is certified by a mismatch against its reversed run list; unequal affine lengths can agree at at most one n, so exclude that value by increasing N.

The construction can have an evolving width residue and moving seams, with no spatial ring or prescribed growth calendar. For total slope D, any cut slope at any later fixed clock belongs to S union (D-S), where S is the initial set of cut slopes. Proof: reflection changes slope s to D-s; common refinement takes their union; carry transients and the new leading column shift cuts by constants only. Thus there are finitely many possible macroscopic seam positions, even when finite collars become complicated.

## Exact signed polynomial and return criterion

For cut positions A_j*n+B_j, set X=10^n and P_w(X)=sum_j d_j*(10^B_{j+1}*X^A_{j+1}-10^B_j*X^A_j). This rational-coefficient polynomial equals 9 times the genuine finite integer for all admissible n. Signed cut contributions are summed, not digitwise truncated. The reversed polynomial is built from the true reversed runs. An exact physical step satisfies P_next=P_w+P_rev(w). A proposed T-clock return n->n+k must satisfy coefficientwise P_T(X)=P_0(10^k X); this is independently checked, not merely a modular test. As the polynomial equality is evaluated on infinitely many distinct X, equality of integer values for all n is equivalent to equality of coefficients.

If all rows through T are valid and nonpalindromic for n>=N, and the final canonical run list is exactly (d,a,b+a*k) for each original run, k>0, then induction over repeated T-clock blocks proves the actual finite integer at n=N is Lychrel. Intermediate clocks are included; there is no unbounded-width root or fake leading/center port. More generally a repeated seam skeleton can suggest a new growth direction: take a common large parameter n0 and the nonnegative componentwise physical length differences between matching skeletons. Rebuild the root with these differences as the new slopes and recheck every clock from scratch. This permits unequal stock drift rather than requiring the initially guessed proportional rates.

## Bulk phase restriction

Away from all finite collars, consider mirrored constant-stock intervals. If their common pair sum is q!=9, both outgoing bulk digits are the same, namely q for q<=8 and q-9 for q>=10. Their next pair sum is even. The recurrent even bulk pair-sum cycles are (0), (18), (6,12), and (2,4,8,16,14,10). If q=9, opposite actual carries give opposite 0/9 digits and retain q=9; equal actual carries give q'=0 or 18. Once the bulk pair sum leaves 9 it cannot return. Consequently bulk species alone cannot regenerate a lost opposite-nine stock. Any successful macro in this class must rebuild finite seam collars, not just return the bulk phase. This statement concerns open macroscopic intervals for each fixed clock, not a uniform-in-time bound on collar widths.

## Executed tests

- 18,000 direct decimal integer cross-checks on random affine run steps (three parameter values per case).
- 9,477 exact symbolic root families: two positive affine runs or two runs separated by a one-digit seam, with slopes (1,1),(1,2),(2,1),(1,3),(3,1),(2,3),(3,2), plus three positive runs with six slope patterns; all allowed distinct neighboring digits and nonzero leading digit. Limit 160 clocks or 100 canonical runs. 4,690 eventually palindromic symbolic families, 4,787 run-limit exits, no growing return. This is not a global obstruction.
- A separate skeleton-based direction-synthesis pass over the same 9,477 roots found no repeated skeleton before the limits, hence no viable new direction to recheck.
- Exact multi-species folded root (exterior to center): pair sums 11, 9^(n+3), 6^(2n+4), 2^(n+2), 12^(n+5), 10, with true center digit 4. Realize each pair q by low max(0,q-9), high min(9,q). It has genuine width 10n+33. Across 60 clocks, every step passed the signed polynomial identity and slope-closure check; all rows nonpalindromic for n>=40. Width becomes 10n+57, and the actual growth calendar is GFFFGFGFGFFGFGFGFGFGFGFFGGGFFFGFFFFGGGFFFGGFFFGFFFFGGGFFFGFF. At phase 60 the positive-length runs have (digit,slope,offset) (9,1,-33),(3,2,-38),(1,1,-38),(6,1,-31),(6,1,-31),(1,1,-38),(3,2,-38),(9,1,-33); finite collars grew to 294 canonical runs. The six-clock bulk phases recur, but the seam does not, so there is no all-time claim.
- Another correlated three-stock root, ordinary low-to-high 9^(n+1) 4^(2n+1) 8^(n+1), was checked by polynomial identity for 300 clocks, safe for n>=49, 124 growths. Extended symbolic run scout exited at clock 1019 with 1007 runs and threshold 170. Increasing the initial parameter with required depth does NOT supply a bounded-root pigeonhole proof.

## Remaining decisive task

Seek a finite seam skeleton that actually returns with a nonnegative correlated drift, preferably using known physical exterior caps with two different bulk cycles and a finite signed contact that erases accumulated collar defects. Do not confuse recurring bulk digits, large finite horizons, or exact conditional gluing with a Lychrel proof. Lean/lake unavailable in the execution environment; no Lean source is represented as verified. Final all-time certificate completion: 0/1 (0%).