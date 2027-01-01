# Second checkpoint: rootless first mask and repaired four-safe-clock ancestry

Agent 1037; continuation of main 7a0db708d0c7ef472b5aff595129f7ee967328b2. Analytic proof draft, no Lean compiler available.

## Exact F inverse constraints for raw {0,17} targets

A target with outer pair sum 17 cannot be a growth output: actual growth outputs lead with 1, so their outer sum is at most 10. Thus any predecessor must have unchanged width m. Let h be that actual F carry vector (h_0=h_m=0). At mirrored target positions, digit difference is 0 for raw sum 0 and +/-1 for raw sum 17. Since the difference is incoming carry difference minus 10 times outgoing carry difference, outgoing carries must agree. Hence h_(i+1)=h_(m-i) and h_1=0. Pad h_(m+1)=0. Write t_i=1 for target raw 17 and t_i=0 for raw 0. Incoming carries satisfy
h_(i+2)=h_i xor t_i.
The uniquely forced predecessor raw coefficient at i is 8+10 h_(i+1) if t_i=1, and 10 h_(i+1)-h_i if t_i=0. In the zero case it must be nonnegative, so h_i<=h_(i+1). These rules follow from the original full normalization, not arbitrary port selection.

For t=(1001)^k, the head 100 gives h_2=1, h_3=0, and the raw coefficient at i=2 is -1. Every actual seed having this raw profile is rootless at one step, for all k>=2. Thus the earlier explicit three-Bad bypass using this mask cannot be recursively extended via its proposed predecessor.

## Repair: two consecutive exact GF macros at all widths

Instead let r>=1, m=6r, t=(101)^(2r), and p be the growth palindrome of width m+1 with raw source 11*t as in the first checkpoint. Since t contains adjacent ones, 8p is safe. Let H=(8,10,8)^(2r), a symmetric raw word of length m. Its exact F normalization from incoming 0 produces the LSD-first digit word (8,0,9)^(2r): each tile has carry outputs 0,1,0. The result x has raw profile 17*t. The preceding GF macro from x reaches 8p by the first checkpoint.

We now supply an actual width-(m-1) growth predecessor of H, including its odd center. Let
w=(8,2,6,2,8,0)^(r-1) ++ (8,2,6,2,8).
This is a symmetric word of length m-1. Pad w_-1=w_(m-1)=0. For all 0<=i<m, H_i=w_(i-1)+w_i. Define symmetric bits g_(i+1)=1 when w_i>0 except at the unique center index (m-2)/2, where g=0. Pad g_0=g_m=0. Set R_i=w_i+9g_(i+1), 0<=i<m-1. This is a symmetric raw word, all values <=17, head17; center R is 0 or 6, even. Hence choose a genuine width-(m-1) integer y with raw R.

Each actual carry of its growth addition is exactly g_(i+1): if g=0 then R_i<=8 and incoming<=1; if g=1 then R_i>=11 and incoming>=0. The actual output z has digits w_i+g_i-g_(i+1) including the last overflow digit 1 (use padded w and g). Reflected output digits sum to w_(i-1)+w_i=H_i, exactly. Thus T(z)=x and T^2(x)=8p. The full chain is
y (width m-1, raw head17) -> z (width m, head1 last7) -> x (width m, raw17*t) -> u_4 (width m+1, head1 last7) -> 8p (width m+1, safe).
All five actual values are nonpalindromic. This works at every r>=1 and gives a true two-width decrease over four safe clocks. Mass grows linearly: sum(t)=4r, S(p)=8r, and 2r-1 adjacent one pairs yield S(8p)=64r-9(2r-1)=46r+9.

Control at r=1, original decimal integers:
96358 -> 181727 -> 908908 -> 1718717 -> 8896888.
The general proof is the exact column identity above, not the numerical control.

## Further ancestry bottleneck

R is [17,11,15,11,17,0] repeated and truncated to m-1, with its central 15 changed to 6 if r is odd. R values are 0 or even or high odd >=11, so any F output with raw R must have equal reflected outgoing carries: all possible digit differences are 0 or +/-1, as +/-9 cannot occur at high odd sums >=11. Hence its unique candidate F predecessor raw W_i=(R_i-h_i-h_(i+2))/2+10h_(i+1), where h_(i+2)=h_i xor (R_i mod 2), starts [8,15,17,5,8,10,8,5,17,15,8,0,...] when center sufficiently far. The first six carry states are h_0...h_5=0,0,1,1,0,0. At r=3 mod4 the actual odd center is R=6, h_i=h_(i+2)=0, h_(i+1)=1, giving central W=13, impossible because a raw central coefficient must be even. For these r every y with this raw R is rootless. For other r the ancestry is not proved.

The candidate G ancestor of the forced F profile [8,15,17,5,8,...] cannot use only mirror-symmetric G carries: its alternating stock prefix is [8,7,10], beyond the diagonal raw bound. General asymmetric G carries allow an exact forced Opp9 repair, so this is not a universal G obstruction. Let input width L=m-2 and source raw S_i, G carries g_i. For target H head 8, S_0=17, g_1=g_L=1. H_1=15 forces S_1=7+9g_2 and g_2=g_(L-1). H_2=17 forces S_2=9, g_2=g_3=0, g_(L-2)=g_(L-3)=1. H_3=5 then forces S_3=15,g_4=1. H_4=8 permits S_4=2+9g_5 and g_5=g_(L-4), rejoining diagonal carry. This is the exact mandatory asymmetric transition at the head, not a full-word return certificate.

The repaired family supplies two actual GF ancestry links but not a recursive cover or bounded root; no existence claim. Lean compilation unavailable.