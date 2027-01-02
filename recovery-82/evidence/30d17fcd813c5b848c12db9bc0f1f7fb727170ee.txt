# Nonuniform alternating packet annihilation and actual merger-to-sparse bridge (2027-01-01)

Status: unrestricted paper derivation and executed original integer regressions, not a Lean kernel theorem or existence proof. Original reverse10, step, orbit, IsLychrel, DecimalLychrelExistence untouched. Read main [affine-run checkpoint](../affine-run-existence-20261231/README.md) blob 66ad84aefb47ecf4e51fba825def85b58aa57e96, [previous merger](../centered-complement-stock-merger-20270101/README.md) blob 18c8a2596e521c3402cfbfdda773bffe1f5b42bd, original foundations, and current recent commits including 50e987919c054a41dbab1a051d387fbe745d9630 (centered-stock consecutive-rank edge) and 819c81bc9aa166ff73a8b345bcbc3a2dbf17ca84 (variable-density ancestry). This is a new explicit forward link in this research lane; repository-wide novelty not certified.

## 1. Arbitrary nonuniform packet family and disjoint contact regimes

Fold notation [q...;c] gives true outer-to-inner pair sums and actual central digit, or even width when c absent. Let k>=1,r>=0. Begin with x=(13,5)^k (indices 0..2k-1). Choose ANY even-length list of interior positions i_0<...<i_(2h-1), with i_j mod 2=j mod 2, gaps >=2, and 0<i_j<2k-1. At even-list positions change 13 to 18; at odd-list positions change 5 to 0. No other symbols change. Initial raw row is [x,18^r;even]. Any digit split gives a canonical positive integer since first raw sum is 13>9, and every split is nonpalindromic since this sum is odd.

Put V=[4] followed by x_(i-1)+x_i-9 for 1<=i<2k. The two consecutive entries affected by each changed position are exactly (14,14) for an increase and (4,4) for a decrease. Because the changed positions are nonadjacent, those pairs are disjoint; every other entry after the first is 9. The packets alternate 14-pair,4-pair and their count is even.

For r>=1, exact original clocks are

  [x,18^r;even]
  G -> [V,14,18^(r-1);9]
  F -> [9^(2k+1),18^(r-1);9]
  G -> [10,9^(2k),8,18^(r-1);even]
  G -> 11*10^(2k+1)*(10^(2k+2r)-1)    (literal integer).

All source and output states are nonpalindromic. Thus arbitrary independently positioned packets, not just a periodic cap, collapse to the same literal future at clock 3, then to a specified large-rank factor at clock 4. This does NOT show the modulus rank increased relative to every input representative.

Proof: in each alternating high-low source pair, incoming low-side carry at the high symbol is 0, outgoing 1, emitted high symbol minus 10; low symbol receives 1, emits low symbol plus 1, and resets to 0. Traversing high side outward gives the same emitted digits on these symbols when r>=1 because the 18 center stock sets carry 1 and the innermost low symbol resets it. In the center stock the first low emitted digit is 8 and every remaining stock digit is 9; the high stock emits all 9. The actual growth digit is 1. Pairing with the shifted high side gives head 1+3=4, interior sums x_(i-1)+x_i-9, seam 6+8=14, stock 18^(r-1), and true center 9. First output is nonpalindromic from actual outer digits 1 and 3.

For F, track (l,h) at a cut: low carry entering next inward column and high carry exiting that column outward. The head4 emits 4 and 5, giving raw9 and initial cut (0,1). A raw9 preserves either opposite cut (0,1) or (1,0) and emits digits summing to9. A pair14,14 takes (0,1)->(1,1)->(1,0); a pair4,4 takes (1,0)->(0,0)->(0,1). In each column the two emitted digits sum9. The alternating packets therefore return to (0,1), and the terminal14 seam at r>=1 emits4 and5 with outgoing inward carry1 and high inward carry1. Stock18 then emits9 on both sides; the true central9 with incoming carry1 emits9, outgoing carry1. The final outward head4 carry is zero, hence genuine F. This gives the displayed all9 cap, with no dependence on packet placement. Its odd pair sum certifies safety. For the following G the 9 stock emits 0 on the outward high side and 9 on low side, the first 18 emits8 on the low side; high center stock emits9. Hence head10, inner seam8 and all other cap sums9, width even. When r=1 there is no ordinary 18 stock in that row: the true odd center contributes the same seam. Safety again follows from a raw9.

For the final literal value put m=2k+2,t=2r-2,L=2m+t,Q=10^(m-1),R=10^(m+t). The full raw symmetric word has all9 baseline plus center-stock excess 10^m(10^t-1) and signed exterior correction 1+10^(L-1)-10^(m-1)-10^(m+t). Their sum is exactly 11Q(R-1), as in the recent consecutive-rank edge. Its leading digit1 and terminal digit0 prove safety and width L+1.

For r=0, true center differs: high traversal begins with carry0, so innermost low symbol emits5 rather than6; this is the new true center, not an ordinary pair. All earlier emitted pair sums are still V. The same packet F dynamics ends at (0,1); true center5 with carry0 emits0 and carry1. Therefore

  [x;even] G -> [V;5] F -> [9^(2k);0]
      F -> literal 9^(2k) 0 9^(2k),

a palindrome at clock3 for EVERY admissible packet layout. This is the exact contact obstruction; no use of padding or same-next substitution as a physical clock.

There are at least 2^floor((k-1)/3) distinct cap layouts: independently include or omit the two changes at positions (2+6j,5+6j) for 0<=j<floor((k-1)/3). This is a constructive parameterization, not a claim about an infinite orbit.

## 2. Actual forward connection from the previous independent-stock merger

Take the previous odd seed [16,4,9^K,14,9^J;2], K,J>=1. The previous GF merger and subsequent G produce [6,9,12,18^s;9], s=K+J+1>=3, after three clocks. It now has the following exact continuation, where each listed prefix is followed by the indicated 18 stock and actual center. The finite cap transitions are direct carry normalization: raw <=8 resets to0, 9 preserves, >=10 resets to1; G pairs the preceding high emission with the current low emission, F pairs same-position emissions. The only stock losses occur on the first G from even width following a last strict low cap, or a flat clock entering stock with low carry0, as in the table; the displayed rows retain positive stock, so no unspecified center contact occurs.

|clock from centered birth|prefix|stock|center|edge from previous|
|--:|--|--|--|--|
|0|6,9,12|s|9|--|
|1|13,9,5|s|9|F|
|2|4,3,15,14|s|even|G|
|3|8,7,11,10|s|even|F|
|4|16,15,3,2|s|even|F|
|5|7,13,9,5,11|s-1|9|G|
|6|15,6,9,12,3|s-1|9|F|
|7|6,12,16,2,6,12|s-1|even|G|
|8|13,5,13,5,13,5|s-1|even|F|

Every row has an odd raw pair witness except row7, whose outer digits are 1 and5 on the actual G. The four-clock packet theorem with k=3,r=s-1 and no changed positions applies. Hence the original independent-stock seed reaches the exact positive integer

  step^15(seed) = 11*10^7*(10^(2(K+J)+6)-1)

with every orbit state at indices 0..15 nonpalindromic. Its initial width is 2(K+J)+7, final width is 2(K+J)+15, actual gain8. This is a finite forward bridge into a sparse-minus-factor state, not a return to the original seed family.

## 3. Verification and remaining obligation

[audit.py](audit.py), commit 4c15a3e2cf2266e90da7cd3e3e457b3169a93dd6, executed with Python original integer reversal/add: 1430 packet/contact instances (1362 nonempty packet layouts), including both r=0 and r>=1 and independent random digit splits, plus 150 independent merger instances checking the literal 15-clock endpoint. These are regression controls of the unrestricted paper argument, not a kernel certificate. Local lean/lake not found; no Lean result claimed. Serotine not used to avoid displacing other agents. No original definitions changed.

Next decisive obligation: build a genuine forward inverse-role return from the sparse-minus-factor output to a new alternating packet cap (or another closed physical chamber) with increased resource, while excluding the exact r=0 contact. Arbitrarily large finite stock is not a fixed finite seed with all-time safety. No all-time return or DecimalLychrelExistence witness obtained.
