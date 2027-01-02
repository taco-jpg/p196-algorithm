# Temporal exterior fingerprint through the first two actual flat clocks

Scope: the arbitrary-rank source N(m,k) in ../rank_multiplier.md and its exterior in ../rank_alias_rigidity.md, including independent permitted padding. This is an immediate two-clock design constraint, not an all-time exclusion or rank-retention claim. No numerical horizon or cap search.

Write h=min(L_f,L_b), W=H+r in the original interval notation, and use outside-in paired raw sums q_i. All interval lengths are at least (k+1)m, m>=3,k>=2, with at least six intervals. Hence h>=3m and h is strictly before the true center in either width parity. The original endpoint argument sharpens to q_h=16 when L_f=L_b and q_h=17 otherwise: a shorter exterior interval has boundary digit 8 while a longer one still has digit 9.

The exact ordinary exterior from index 0 through h-1 is

    q = [1,1] 0^(m-3) [1,10] 18^(h-m-1).

For one actual flat step, let l_i be the units-inward carry entering pair i and u_i the leading-outward carry leaving that pair. With l_0=0, both carries are binary, and the physical output digits at the paired positions are
    low_i = q_i+l_i-10 l_(i+1),
    high_i = q_i+u_(i+1)-10 u_i.
Thus q'_i is their sum. At a strict low q_i<=8 both outgoing carries are zero; at strict high q_i>=10 both outgoing carries are one. No tie or center assumption is needed for these cells.

At age 1, q_0=1 guarantees no overflow, and there is no width loss because the original positive integer increases. The two physical digit sequences from the exterior through h-1 are:
    low = [1,1] 0^(m-3) [1,0] 9^(h-m-1)
    high= [1,1] 0^(m-3) [2,1] 9^(h-m-1).
Hence
    q' = [2,2] 0^(m-3) [3,1] 18^(h-m-1)
    q'_h=2 q_h-19+u_(h+1) in [13,16].
In particular q_h itself really carries, so the final stock pair at h-1 remains 18, even if the interior after h is arbitrary.

At age 2 the actual autonomous clock is again F (q'_0=2). Now the strict lows reach m, and the strict high begins m+1. The physical digit sequences are
    low = [2,2] 0^(m-3) [3,1,8] 9^(h-m-2)
    high= [2,2] 0^(m-3) [3,2,9] 9^(h-m-2).
Thus
    q''= [4,4] 0^(m-3) [6,3,17] 18^(h-m-2)
    q''_h=2 q'_h-19+u'_(h+1) in [7,14].
Again q'_h is strict high, and nothing is assumed about the actual carry from the later interior.

Consequences: both steps keep the genuine width W (and parity), and both output numerals are nonpalindromic by the strict18 witness in their respective source raw words (the original flat palindrome criterion). The source is already nonpal by the original rank gain proof. The first index with q>=9 moves from m to m+1 in the first F and stays m+1 through the second. Its coefficient evolves 10→18→17. Both full raw prefixes differ from every original N(m',k') source (their first entries are 2 and 4, not 1). This is an actual two-clock obstruction to immediate temporal restoration of that exact source geometry, even under allowed stock changes. It does not exclude other source classes, a later multi-clock return, unequal-width common-future relations, or rank gain after loss.

The Lean companion is a conditional arithmetic core for the stated exact carry equations and profiles. The actual embedding into the original interval source (including physical width and center) is the universal paper deduction above, not a formal theorem about all original numerals. Independent strict Lean 4.19.0 warnings-as-errors compilation and official lean4checker replay both exited 0 for exact RankFingerprintFF.lean blob f5159580118e8bdc3a95a612d1044c28c2ea1c5a. Its one printed endpoint uses only propext, Classical.choice and Quot.sound. The physical original-word adapter remains the paper deduction above.
