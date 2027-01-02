# General adjacent-width coalescence and arbitrary nonuniform high body alias
Exact finite arithmetic relation; no recurrence or all-time claim.

Let W be full symmetric raw sums of length l (actual shorter width), V length l+1 (actual longer width), all coefficients0..18 and true midpoint even when odd. Let S=(1+x)W, also symmetric length l+1 with coefficients0..36. Equality W(10)=V(10) is equivalent to S−11V=(x−10)(1−10x)J for a unique symmetric integer polynomial J of length l−1 (degree≤l−2); proof: divide by monic x−10, reflect symmetric difference in width l+1 to force factor1−10x, then divide by this factor by ascending integer coefficients. The reversed quotient equals itself. A positive maximum J_i gives S_(i+1)≥81>36, impossible; minimum J_i≤−3 gives S_(i+1)≤198−243<0, impossible. Thus z=−J has digits {0,1,2}. Exact local formula, zeros outside support:
W_i+W_(i−1)=11V_i−101z_(i−1)+10(z_i+z_(i−2)).
This is necessary and sufficient with given polynomial lengths, symmetry and physical raw constraints. If W0=11,V0=1 then z0=0. Possible W1 are0,9,10,11.

## Nonuniform arbitrary tape
For any palindrome B over {7,18} of length m≥1, set W=[11,9,7] B [7,9,11], l=m+6. Require W's midpoint even when l is odd (equivalently B midpoint18 when m odd). Define e_i∈{0,1} by W_i=7+11e_i for 2≤i≤l−3; endpoints W2=W_(l−3)=7. Choose z=[0] 2^(l−3) [0] (length l−1). The above linear identity gives the longer full raw array
V_0=1,V_1=0,V_2=18,
V_i=16+e_(i−1)+e_i for 3≤i≤l−3,
V_(l−2)=18,V_(l−1)=0,V_l=1.
V is symmetric over0..18; when l even and V has true midpoint, adjacent central e's equal so Vmid even. Both arrays have valid actual digit representatives by splitting each paired sum into decimal digits, leading digit nonzero, midpoint half sum. W0=11 odd and V0=1 odd imply each source nonpal. Their same common next is actual normalization of V: raw first1,0,18, all remaining interior ≥16 and outer mirrored cap. Outer digits of the result are both1, but second digits high1 and low0 (carry from interior18 on one side), so common next nonpal. W is true growth, V true flat. No fake center or clock. The shared output full folded body inside caps is 14+2(e_prev+e_i) (alternatively check by actual arithmetic), with head prefix2,1,17. Arbitrary binary bits produce an unbounded number of nonextreme 7/16/17 marks, not merely a bounded cap around uniform18. This is one safe coalescent pair for each B, not a connected family across all B.

The companion checker exhaustively verifies arbitrary symmetric binary B through m18 (with true center), as well as original literal representative sizes, both folds, common reversal-add, and safety. For B=18^m common numeral is `1198 9^(m−1) 8801`. No claim of recurring role.
