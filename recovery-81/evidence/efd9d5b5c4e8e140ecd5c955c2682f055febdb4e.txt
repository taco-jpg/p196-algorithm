# No all-time ternary decimal quotient of9 under original reverse-add

Scope: a genuine positive decimal orbit N_t=9K_t with every decimal digit of every ordinary quotient K_t in {0,1,2}. This theorem does not exclude any orbit that ever leaves the palette, and makes no Lychrel existence claim.

Take K of true width m, digits d_i low-first, i=0..m-1. Exact multiplication by9 uses carries c_i in{0,1}, c_0=0, with c_(i+1)=0 for d_i=0, c_i for d_i=1, and1 for d_i=2. The emitted digit is 9d_i+c_i-10c_(i+1). Let e=c_m, the overflow bit for this multiplication; 9K has literal width m+e (if e=0 its leading digit is9). Reversing the true digits gives the exact arithmetic
\[
K'=f(9K)/9=K+10^e\operatorname{rev}_m K-11 B,
\qquad B=\sum_{j=1}^{m-1+e}c_j10^{m+e-1-j}.
\]
Indeed the reversed carry contributions have coefficient -99 before dividing by9; for e=1 the extra final carry digit completes the same sum. Empty sums are permitted.

The displayed expression has signed decimal coefficients between -2 and4. If K' is itself ternary, every signed coefficient must already be between0 and2: at the units a negative coefficient produces residual8 or9 and a positive coefficient3 or4 produces the corresponding forbidden digit. Thus the units carry is zero, and induction gives zero normalization carry everywhere. In particular this conclusion does not assume the digit normalization away.

For e=0 the original leading digit is1 and c_(m-1)=0. The new units are d_0+1 so d_0 must be0 or1; then c_1=0 and the new leading digit is 1+d_0. Thus K' keeps width m. For e=1 the new units are d_0-1, so d_0 must be1 or2; the new top coefficient at position m is d_0-c_1=1. Hence K' has true width m+1. The only possible units transitions in a ternary orbit are therefore 0→1 without product overflow, 1→2 without product overflow or1→0 with product overflow, and2→1 with product overflow.

## An overflow at units1 cannot extend indefinitely

Suppose e=1,d_0=1 and K' is ternary. Its new leading1 and units0 are as above. We claim its own actual multiplication by9 must overflow again, and therefore the following quotient is not ternary (its units signed coefficient would be -1).

Let a be the first index j>=1 (counting down from the leading end) for which the source high-side digit d_(m-j) is not1. Such an index exists and its digit is2, since carry0 at the units can reach the leading end with carry1 only when the high-side first non1 digit is2. Moreover a<=m-1 since units1. The new high-side digit at position m-j for 1<=j<=a is
\[
D_{m-j}=d_{m-j}+d_j-c_j-c_{j+1}.
\]
Here c_1=0. For c_j=0, the term d_j-c_j-c_(j+1) equals0 exactly for d_j=0 and equals1 otherwise. At j<a the high-side input digit is1. Thus unless an earlier new high-side digit equals2 (already forcing overflow in 9K'), the new digit must equal1 and the low-side d_j must be0, preserving c=0 at the next cut. At j=a the high-side source digit is2; the new digit is then2 or3, and ternary closure forces2. Consequently the first new high-side non1 digit is2, which forces product overflow from its leading1. Since K' has units0, its next quotient leaves the ternary palette as claimed.

## The surviving product clock would force impossible actual head9/18

On an infinite ternary orbit the units1 overflow transition is therefore prohibited. After at most one initial units0 step the unit digit alternates1,2, with multiplication by9 nonoverflow at units1 and overflow at units2. The quotient grows one digit every two clocks. The **original reverse-add** integer N=9K at units1 nonoverflow has leading9 and units9, hence exterior raw sum18, whereas the next integer at units2 product overflow has leading1 and units8, hence exterior raw sum9. The exact widths above show the actual reverse-add clock is G,F,G,F,... with growth sources q0=18 and flat sources q0=9. Eventually there are at least two ordinary folded pairs.

Such an actual alternating clock is impossible even with arbitrary interior. At a G source q0=18, outgoing low carry is1, and the next raw head is9. With inward high bit h1, the next second raw cell is q1'=8+h1+(q1+1) mod10 (the residue is taken only on q1+1). To permit the following F with head9, the new inward high bit must be0, forcing q1'<=9. Hence q1' is8 or9. For that F source the low inward carry is also0. If q1'=8, the F output q1'' is16 or17; if q1'=9 then its inward high carry is0 and the output q1'' is18. In either case the next G source has q0''=18 and q1''>=16, so h1''=1. Its output has q0'''=9 and q1'''=9+(q1''+1) mod10 >=16, forcing another G instead of the required F. This is a direct true-head contradiction, independent of the terminal or unbounded interior. Therefore no positive orbit can keep all quotients by9 ternary forever.

This leaves larger palettes, other representations, and the original existence problem open.
