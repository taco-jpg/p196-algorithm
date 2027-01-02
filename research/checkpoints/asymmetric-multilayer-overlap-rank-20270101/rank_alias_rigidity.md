# Rank parameter rigidity under exact same-next coalescence (2027-01-02)

Universal paper obstruction, exact literal decimal diagnostics; not all-time renewal. Pivot from finite compensation-stock enlargement to identifiability of the rank parameter by the original folded trajectory. This strengthens inverse_width.md: even SAME-width alternative geometries in the rank_multiplier.md family cannot coalesce across different base ranks.

## Exact exterior fingerprint

Take any rank-multiplier source N(m,k), m>=3,k>=2, including permissible independent increases of interval lengths and separated gaps by multiples of km. Let Q=10^m, r=m+1, L_f,L_b the first and last interval lengths, H the final endpoint, W=H+r, h=min(L_f,L_b). Write q_i=n_i+n_(W-1-i) in actual width W. All lengths are at least (k+1)m.

The first m low digits are zero and the low digit at m is 9: the first negative endpoint is -Q, normalized modulo 10^L_f. Its digits m..L_f-1 are all 9. The next endpoint, at L_f, is Q-(Q+1)=-1; the incoming borrow is one, so the digit there is 8. This is an actual negative contact, not a formal repunit residue.

The top adjusted coefficient is B-1=Q+10^(m-1)+11, because the final borrow is one. Hence its m+1 high digits, outside-in, are 1 at indices 0,1,m-1,m, zero elsewhere. Immediately below the top packet is the normalized block of the last merged negative endpoint. The last separated gap g>=2m, preceding amplitude A=Q+2, and adjusted endpoint is A-B*10^g-1. Its guard length is g+r; the normalized guard is (10^r-B)*10^g+(A-1). Since A-1<10^g and 8Q<=10^r-B<9Q, its high digit is exactly 8. The digits between the top packet and that guard are all 9 (outgoing borrow one). In outside-in indexing the high digit at L_b is therefore 8, and the high digits at m+1..L_b-1 are all 9. The preceding argument includes all independent allowed stock/gap increases. Thus

    q_i<9 for i<m,
    q_m=10,
    q_i=18 for m<i<h,
    q_h<=17.

These are exterior pairs strictly before the center (at least three intervals, and h is at most either exterior interval length). In particular m is the FIRST index with q_i>=9, and h the FIRST subsequent index with q_i!=18. The physical width is W, not a padded source width. At the high side q_(m+1)=18 sends carry one into q_m=10, which sends one into q_(m-1)=1; that clears before the outer q_0=1. Thus actual output width is W, with terminal zero. Source/target nonpalindromicity follows from the original rank-gain argument and the q=18 carry witness. Calendar F, 2G-T=-1.

## No rank-changing same-next relabel

If two such sources have the same actual next numeral, inverse_width.md proves all their predecessors have width W and the same folded word. The fingerprint determines m uniquely, regardless of all independent allowed padding. Therefore the base rank cannot be changed at all by same-next relabeling within this family. Even though a target is divisible by 10^(km)-1, the same target cannot be represented as the next of an original multiplier source with that larger base rank km. This rules out both a numerical and a folded-word rank reset, not merely a width-changing reset.

Without stock increases, h=(k+1)m also recovers k uniquely. With padding, h/m-1 is a positive multiple of k. If two different multipliers k,k' with the same base rank share a next target after arbitrary allowed padding, necessarily lcm(k,k') divides h/m-1. In particular h>=m(1+lcm(k,k')). This is a physical exterior plateau cost for a same-base-rank alias, not a sufficient alias condition. The two exterior plateaux cannot overlap in these sources, so W>=2h.

Scope: this is an obstruction to relabeling the original signed-contact multiplier at its actual edge, for all parameters and allowed stock, not an all-depth obstruction to a different multi-clock orbit. The compensated C/A/B/D/H unequal-width family has altered exterior guards and is not claimed excluded by this theorem. A genuine temporal return must actually transform this exterior fingerprint or leave this geometry. No finite horizon or rank-only divisibility is offered as closure.

480 literal decimal replays (m=3..12,k=2..9, six independent first/last padding choices each) verify actual width, reversal, rank gain target divisibility, both nonpalindromic states, and the exact two decoded indices. Universal quantification follows from the exterior guard arithmetic, not the diagnostics. Lean draft only formalizes conditional uniqueness of the two index markers; no local Lean executable and no kernel receipt. Private workspace AGENT_LIMIT; repository root and current public sources report no accepted decimal existence proof.
