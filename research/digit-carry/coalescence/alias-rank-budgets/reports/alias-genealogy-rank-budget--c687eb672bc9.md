# Global width-skew genealogy: alias-invariant clock budget and one-slack obstruction

2027-01-01. Paper proof, not a Lean kernel receipt. Original semantics: Lychrel196.step in lean/P196/Foundations/LychrelDigitSums.lean, n + reverse10 n on positive decimal integers. No all-time seed or timer accessibility is asserted. Distinct from fixed FFF/two-relation cap enumeration.

## 1. Outer head and exact aliases

Write w for physical decimal width and h for first digit plus last digit (1..18; for width one, h is twice the digit). The raw coefficients are q_i=d_i+d_(w-1-i). Let g=w(step n)-w(n) in {0,1}. Column addition with high incoming carry c in {0,1} gives the following exhaustive overapproximation:

- 1<=h<=8: g=0, h'=2h or 2h+1.
- h=9: (g,h')=(0,18) or (1,10).
- 10<=h<=18: g=1, h'=h-9.

Some abstract edges need not be realizable at particular widths. No additional abstract edge is used as an actual witness.

If step n=step m, their widths differ by at most one. At equal width both take the same g, and the units digit identifies h uniquely within the relevant range [1,9] or [9,18]. In fact their entire raw vectors coincide: if two symmetric length-w vectors p,q with coefficients 0..18 evaluate equally at 10, the difference of their outer coefficients is a multiple of 10. A nonzero such difference has absolute value >=10 at the highest place, larger than 18*(10^(w-1)-1)/9, the absolute maximum contribution of all lower places. Hence the difference is zero, and stripping both outer coefficients and dividing by 10 proves equality by induction (including the center). Thus same-width aliases do not reset the raw dynamics.

If w(n)=w(m)+1, the common output has the longer input's width, so the longer input is flat and the shorter grows. The common output begins with 1, forcing h(n)=1 and high incoming carry 0. Its units digit is 1, forcing h(m)=11. Conversely no sufficiency is claimed from these heads alone. This handles trailing zeros and the physical terminal: the long alias must begin 1 and end 0, the shorter input has outer sum 11.

The simple rank rho=w-1_[h=1] is equal on every same-next alias and nondecreasing under step. Therefore arbitrary forward steps and arbitrary same-next substitutions, including both alias directions, never reduce width by more than one in total.

## 2. Alias-invariant clock potentials

The following tables are indexed by h=1,...,18:

u = [3,2,2,1,2,1,1,1,1,2,1,0,0,0,0,0,0,0]
v = [0,1,1,2,2,2,2,3,3,3,4,3,3,3,3,4,4,4]

A=2*w-u[h], B=4*w+v[h].

Both potentials are equal on same-next aliases (u[1]-u[11]=2 and v[11]-v[1]=4). For every actual step, 0<=Delta A<=1 and 1<=Delta B<=4. The finite check is exhaustive over the 27 head edges:

    u=[0,3,2,2,1,2,1,1,1,1,2,1,0,0,0,0,0,0,0]
    v=[0,0,1,1,2,2,2,2,3,3,3,4,3,3,3,3,4,4,4]
    E=[(h,2*h+c,0) for h in range(1,9) for c in (0,1)]
    E += [(9,18,0),(9,10,1)]
    E += [(h,h-9,1) for h in range(10,19)]
    assert len(E)==27
    for h,k,g in E:
        assert 2*g+u[h]-u[k] in (0,1)
        assert 1<=4*g+v[k]-v[h]<=4

For an actual orbit segment of t clocks gaining d widths:
2d-u[h_end]+u[h_start] <= t <= 4d+v[h_end]-v[h_start].
The coefficients 2 and 4 are best possible in the relaxed head graph by cycles 8->17->8 and 1->2->5->10->1, respectively; no physical recurrent realization follows.

Consider arbitrary finite compression walks made of actual forward clocks, actual inverse clocks (requiring exact numerical preimages), and exact same-next substitutions. Let q be the number of inverse clocks, F1 the number of forward clocks with Delta A=1, and R0 the number of inverse clocks reversing a Delta A=0 step. If width drops D, the exact accounting is

    q - (A_start-A_end) = F1+R0 >= 0,
    q >= 2D-3.

For an asynchronous equality step^a(n)=step^b(m) with a,b>=1, strip the final step on both sides into one same-next substitution: the walk uses a-1 forward and b-1 genuine inverse clocks. The bound applies to any chain of such equalities, any signs, any number of widths, or arbitrary mixtures with direct clocks. In particular a budget of at most D+C genuine inverse clocks cannot compress widths unboundedly.

## 3. Head-1 portal rigidity: 3 inverse clocks for a one-width drop, and larger jumps

Call a head-1 number a portal. At two portal endpoints with width loss D, A_start-A_end=2D. The slack S=q-2D equals F1+R0. Slack-zero edges are forward Delta A=0, reverse Delta A=1, and aliases. At the head level, the only cross-width aliases are 1->11 (width -1) and 11->1 (width +1); same-width aliases leave the head and raw vector unchanged.

For clarity the complete slack-zero adjacency (ignoring same-width alias loops) is:

    1: 10,11     2: 1,5,11    3: 1
    4: 2,8,9,13  5: 10        6: 3,15
    7: 3,16      8: 17        9: 18
    10: 9        11: 1,5      12: 3,6
    13: 6        14: 5,7      15: 7
    16: 8        17: 8        18: 9

The set reachable from 1 is P={1,5,9,10,11,18}; the set reaching 1 is Q={1,2,3,4,6,7,11,12,13,14,15}. Their intersection {1,11} has only the two opposite alias directions, whose net width loss on a closed head walk is zero. Consequently for D>0 every portal-to-portal compression has q>=2D+1. In particular each one-width portal-to-portal contraction costs at least three inverse clocks, independent of all intervening forward clocks and alias signs. For a concatenation of k positive portal contractions the total cost is >=2D+k.

Head-level slack-one permits the variable-width-jump route obtained by reversing 1->2->4->9 (18->9)^r, with the initial 9->18 edge of each repeated pair understood, followed by 9->10->1. More explicitly the forward calendar is FFF(FG)^r GG, width increase D=r+2, length 2D+1. This abstract route cannot be pumped: the exact two-column calculation below blocks three consecutive 9->18->9 cycles.

## 4. Exact physical second-column obstruction for the 9/18 cycle

Consider an actual head-9 flat step at physical width >=3, so high incoming carry is zero and low carry out of the head is zero. Let x=q_1 (second raw coefficient, the true doubled center when width=3), and v be the incoming high carry at that column. Then x+v<=9, and its second raw coefficient after the flat step is y=2x+v. The new head is 18.

The next step necessarily grows, returning head 9. Its second raw coefficient z, obtained from the old second low digit and the old highest output digit (not from a fictitious fixed-width mirror), satisfies:
- if y<=8, z=y+9;
- if y=9, z=8 or 9, according to the high carry;
- if y>=10, z=y.

Here y<=18 by x+v<=9. A further head-9 flat step requires z<=9, so only y=0 or y=9 work, and then z>=8. The next flat step has y_new=2z+v_new>=16 and <=18, hence after the next growth z_new=y_new>=16. A third head-9 flat step is impossible. At width two, a head-9 flat step gives 99, then 198 (second raw coefficient 18), so it cannot start three such cycles either; width one has no head 9. Same-width alias substitutions do not change raw coefficients, as proved in section 1. Thus the obstruction also holds for the reversed zero-slack walk, even with such substitutions interspersed.

## 5. Global one-slack bound D<=6, including arbitrary signs and detours

A walk from portal to portal with S=1 consists of a zero-slack prefix, one paid edge, and a zero-slack suffix. The paid edges from P to Q are exactly

    F 1->2, F 1->3, R 5->2, R 9->4,
    F 5->11, F 10->1, F 11->2, R 5->14.

Only R 9->4 can follow an arbitrary 9/18 loop. Before that edge the first head 9 occurs at width L-2: either reverse 1->10->9, or alias 1->11, reverse 11->5, forward 5->10, reverse 10->9. Any closed alias excursion at 1/11 has zero net width loss. Each reversed 9/18 loop costs one width; section 4 bounds them by two. Thus the paid edge 9->4, reversing a flat step, occurs no lower than L-4.

In the zero-slack suffix from 4 back to 1, the branch 4->2->1 (or via 11 and its alias) loses net zero widths. The other returning branch goes 4->13->6, then either 6->3->1 or 6->15->7->3->1; it loses at most two widths. Branches from 4 into 8/17 or 9/18 cannot reach 1 at zero slack. Thus D<=6. The other seven paid edges can lose at most two widths overall (check the listed prefix/suffix adjacency; the largest is alias 1->11, reverse 11->5, paid inverse 5->14, reverse 14->7->3->1). Hence:

    portal endpoints, D>=7 ==> q>=2D+2.

The bound D<=6 is an upper bound, not an assertion that D=6 is physically attainable. This excludes arbitrarily large optimal-budget jumps regardless of nonuniform clocks or alternating alias signs. It does NOT exclude paths with increasing slack, or arbitrary inverse matching.

## 6. Constructive pivot and exact safety obligation

For each positive n, let tau(n) be the first positive clock gaining one width, and E(n)=step^tau(n)(n). The head recurrence gives 1<=tau<=5 (four flats at most); E(n) always has leading digit 1 and exactly one additional physical digit. A genuine safe entry edge requires every actual number from n through E(n), inclusive, to be nonpalindromic. An arbitrary time-skew coalescence can be aligned at a common width entrance after at most five extra clocks once merged. This permits a variable-clock, width-graded inverse matching construction, rather than fixed FFF/two-relation cap enumeration. Need actual entry preimages and actual nonpalindrome checks, not just head paths.

If H-safe means every state t=0..H nonpalindromic, and step^a(n)=step^b(m) with a<=H, and m is b-safe, then m is (H+b-a)-safe. This follows by splitting times <=b and >b, using determinism. For a bounded positive root set, unbounded such certified horizons imply a Lychrel seed by finite pigeonhole (otherwise the finite maximum of first palindrome times bounds all horizons). No accessibility of any proposed timer is assumed here. A viable next target is a genuine safe entrance-preimage grammar with growing slack (or many actual contractions); the head model alone cannot supply it.

Status: exact all-width paper obstruction; finite 27-edge arithmetic and head graph checked independently in Python. No Lean executable was available in the working environment, so do not count this as kernel-checked. No seed, all-time certificate, or complete positive construction is claimed.
