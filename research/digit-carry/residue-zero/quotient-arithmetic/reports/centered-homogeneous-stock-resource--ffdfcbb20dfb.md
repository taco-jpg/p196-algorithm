# Centered homogeneous stock: exact growth-resource obstruction

Status: general analytic theorem for original decimal reverse-and-add. No computational width cutoff, fixed cap, stationary clock, or altered semantics. This is a direct obstruction to a particular all-time architecture, not a positive Lychrel existence theorem or general nonexistence claim. Paper proof, not a Lean kernel receipt.

## Definition

For a positive integer n let L be its actual decimal width and F(n)=n+reverse10(n). Choose b in {0,9}. Set x=n for b=0, and x=(10^L-1)-n for b=9, regarding x as a zero-padded length-L word. Thus zeros of x are b-digits of n. Let r be the least integer in [0,ceil(L/2)] such that all positions i with r<=i<L-r in x are zero (positions are least significant first). Put K=L-2r. When K>=1, K is the length of the maximal centered homogeneous b-stock. A negative K for an odd width just means even the center is nonzero. Exclude the trivial all-nine input x=0 for b=9; it is already palindromic. When K>=1 and x>0 we have r>=1.

## Exact one-clock theorem

Let n'=F(n), L'=L+g, g in {0,1}, and define x',r',K' at the actual new width by the same choice of b. If K>=1 and x>0, then

  r <= r' <= r+1,  and  g=1 implies r'=r+1;
  K+g-2 <= K' <= K-g.

The statement permits arbitrary, evolving cap contents, widths and actual growth clocks.

### Proof

Write x=A*P+B, P=10^(r+K), with 0<=A,B<10^r. Let R_r be numerical reversal of exactly r padded digits. Minimality of r gives
  A mod 10 != 0 or B >= 10^(r-1).
Set S=A+R_r(B), T=B+R_r(A). Since reversal of the length-L padded x gives R_r(B)*P+R_r(A), we have x+rev_L(x)=S*P+T. In particular
  10^(r-1) <= T <= 2*10^r-2.

If b=0, x'=S*P+T. If b=9, padded reversal satisfies rev_L(n)=(10^L-1)-rev_L(x), including leading or trailing zero defects. Consequently
  x'=(10^(L+g)-1)-F(n)
     =x+rev_L(x)+10^(L+g)-2*10^L+1.
Hence in both cases x'=S'*P+T', with
  b=0: S'=S, T'=T;
  b=9, g=0: S'=S-10^r, T'=T+1;
  b=9, g=1: S'=S+8*10^r, T'=T+1.
Since K>=1, 0<T'<=2*10^r-1<P. Nonnegativity of x' then forces S'>=0. No overflow from the low cap reaches the high cap; the formulas are exact at the true center, even for K=1.

The low cap T' has a nonzero digit at some position >=r-1, so r'>=r: specifically, T' has width r or r+1, and if it has width r+1 while the output is too short to place this digit strictly below its center, then r'=ceil(L'/2)>=r anyway. Both caps of x' fit within r+1 positions from their respective ends (the high cap occupies at most r+g positions and the low cap at most r+1), so r'<=r+1.

Suppose g=1. The high cap S' has precisely r+1 digits: for b=0 this follows from the actual increased width, and for b=9 it follows from S'>=8*10^r and x'<10^(L+1). If S' mod 10 != 0 then position r+K of x' is nonzero, exactly r positions below the most significant digit of the new length. Hence r'>=r+1. Otherwise S mod 10=0, since both possible high-cap shifts are multiples of 10. The inner boundary raw sum of the defect word is
  q=(A mod 10)+floor(B/10^(r-1)).
By minimality of r, 1<=q<=18, and by S mod 10=0 it is 10. These are precisely the leading padded digits of R_r(A) and B, so T>=10^r. Thus T' occupies at least r+1 positions, forcing r'>=r+1. Here L'=2r+K+1>=2r+2, so the position r lies on the low half or at its inner boundary, never outside it. In both cases r'=r+1. Substituting K'=L+g-2r' proves the inequalities.

## Consequences

1. A nonpalindromic finite positive seed cannot retain a nonempty centered all-zero stock at every clock; neither can it retain a nonempty centered all-nine stock at every clock. Indeed K is nonincreasing as long as the stock persists, and decreases by at least one at each true width-growth clock. The actual widths of every indefinitely iterated positive reverse-and-add orbit are unbounded, because F(n)>n. A positive K_0 therefore cannot survive K_0 growth clocks. This does not require any bound on cap growth, any fixed physical calendar, or any assumption about the borrow policy.
2. Switching between the two homogeneous types cannot maintain a stock of length at least 3 at every clock. If K>=3, the lower bound gives K'>=1 for the same type, so the output retains that digit at the actual center (or both central digits for an even-width output). The opposite type cannot simultaneously occupy that center. If every clock has a centered stock of either type of length at least 3, induction fixes the type forever, contradicting (1).
3. This applies to a centered lag-two-neutral quotient99 architecture. In the true width-L representation n=99m, the physical digit at position i is m_(i-2)-m_i-beta_i+10*beta_(i+1). Wherever m_i=m_(i-2), the exact borrow recurrence forces beta_(i+1)=beta_i. On any contiguous centered interval of such equalities the borrow is constant and all physical digits are exactly 9*beta_i, so the interval is a centered homogeneous stock. Therefore any proposed all-time construction insisting on a centered lag-two-neutral interval of physical length at least 3 at every clock is impossible, even with nonstationary, arbitrary exterior quotient caps and changing borrow choices. A successful construction must interrupt this neutral stock, use genuinely nonneutral centered digits, or leave the architecture and establish a different invariant.

## Scope

This is a finite, exact resource for a broad direct-invariant architecture, not a proof that all quotient99 orbits terminate. It does not rule out alternating neutral and nonneutral intervals, multiple moving seams, nonhomogeneous central reservoirs, arbitrary-borrow recursive covers with different bodies, or Lychrel numbers themselves. No positive finite seed with all-time safety is supplied.
