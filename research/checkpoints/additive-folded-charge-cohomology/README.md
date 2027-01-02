# Exact additive folded-charge cohomology diagnostic (mod 2)

This is a restricted all-width obstruction to a potential proof technique, **not a Lychrel theorem or a general impossibility of an invariant**.

Represent an actual positive decimal by its ordinary raw reflected digit sums q=(q0,...,q_(m−1)), each 0..18 and q0≥1, and a true doubled center c in {0,2,...,18} if the actual width is odd. Use sentinel c=20 for even width. Let p be actual width parity. Consider an additive charge in GF(2)

I(q,c) = H_p(q0) + sum_(i=1..m−1) W_(p,i mod 2)(q_(i−1),q_i) + T_(p,(m−1) mod 2)(q_(m−1),c).

This allows arbitrary nearest-neighbor weights, actual width parity, spatial parity, and distinct head and true center/even boundary contributions. Assume I vanishes on all palindrome folds (all ordinary q even). Without loss normalize H(even)=0, W(even,even)=0, T(even,c)=0: on the all-even subgraph any two prefixes reaching the same index parity and last digit have equal cumulative weight, since each can be finished by the same valid true center. Subtract the resulting state potential from all features, extending it by zero on odd digits. Initial q0=0 is impossible and its unused H may be set zero. This leaves 1260 variables.

## Exact local transition equations

At a source ordinary paired cut, let l be low incoming carry, h reflected outgoing high carry, and h' the next high inward carry. For q=[0..18], l'=floor((q+l)/10), low digit L=q+l−10l', high digit Z=q+h'−10h; both digits are genuine 0..9. A flat output raw sum is r=L+Z. A growth output ordinary sum is r=L+Z_prev, except at the outermost column r0=1+L0. Exterior has l0=0 and h0=g where g=0 flat or1 growth. The source q0≥1 ensures true positive width. The graph state records l,h, previous source and output raw sums, previous high digit, and spatial parity.

For an even source, valid termination requires l=h. A flat output is even; a growth output has doubled center 2Z_prev. For an odd source, choose its true even doubled center c; the normalized center digit D=c+l−10h must be 0..9. A flat output has true doubled center 2D, and a growth output has one extra ordinary pair D+Z_prev and no center. These are exact physical terminal rules, not ghost padding.

Every reachable cut is co-reachable to a physical terminal of either required parity: for odd source choose center 0 if h=0, or10 if h=1; for even source append one ordinary q=0 with h'=0 if h=0, or q=10 with h'=1 if h=1, meeting carries. Thus two prefixes reaching the same state can always finish identically. Every such merge gives a necessary GF(2) equality of cumulative weights; each true termination gives the corresponding full conservation equality. The converse follows by telescoping. The checker explores finite transducer states, not orbit trajectories or bounded-width numerals.

## Results

Homogeneous conservation I(f(n))=I(n) gives 42,568 exact equations and rank 1224, leaving dimension36. A separate physical-word span calculation (all ordinary q≥0, head q0≥1, true center) checks 1822 generators of complete words and prefix-cycle differences: all reduce to zero in the equality row space. Hence the remaining36 dimensions are zero-on-all-physical-words gauges.

For arbitrary temporal weights, use independent source and target copies (2520 variables) with I_next(f(n))=I_now(n). The same local equations have rank2448. Eliminate target variables, then iteratively require the projected source subspace to admit a target in the previous subspace (no period search). Projection ranks are [1224,1224]; the very first projection and its fixed point have only the same physical-zero gauges. Thus even arbitrary time-dependent weights of this same radius, with actual width and spatial parity, cannot furnish a nonzero conserved physical charge that vanishes on all palindrome folds.

The graph uses 152 reachable states /2888 edges for each flat parity, and 872 states /16568 edges for each growth parity; terminal counts are 76,436,760,4360 in even-F,even-G,odd-F,odd-G order. It independently validates the literal reverse-add local equations on 4350 actual numerals of widths2..30 (33750 ordinary columns). This computation is a hosted exact diagnostic and not an additional Lean kernel theorem. It does not exclude longer-range, nonadditive, one-sided monotone or calendar-restricted invariants; none of the actual Lychrel existence questions is resolved.
