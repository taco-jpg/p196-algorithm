# Autonomous GFFG signed-defect amplification and repair

2027-01-02 Pacific. Exact arbitrary-width paper construction, executed decimal regression, NOT an all-time proof. Read the requested stack budget README and recovery.py, moving anti suffix, signed-nine repair and recent Opp9 commits. This is a nonlinear suffix property return, not native local stack learning or generic cap enumeration.

## Scalar defect ledger

Let U=[a] V [b] with V anti-reflected and its endpoints strict (not 9), as are a,b. Let d=a+b-18, e=L_into_V+H_into_V-1, epsilon=L_into_U+H_into_U-1. Each is evaluated using actual folded normalization. The strict endpoints imply e=cat(a)+cat(b)-1 with cat(x)=[x>=10]. For a flat, V remains anti iff e=0 (the hypothetical complementary descending normalization differs from the actual one only at its last digit, by e). The endpoint sum after the flat is 2(a+b)+L_into_U+H_into_U+1-10(1+cat(a)+cat(b)). Hence its defect is

    d' = 2d + epsilon - 10e.

In particular, on an interior-preserving flat (e=0), d'=2d+epsilon. This permits defect amplification rather than immediate repair. The earlier signed-nine even-to-odd growth rule repairs exactly when d=9e, with a one-column cut advance. It is therefore possible to generate a repairable defect from -2 by two actual flats: -2 -> -5 -> -9, provided their outer discrepancies are -1,+1 and their inner discrepancies are zero.

## Arbitrary finite payload physical four-clock return

Let W be ANY finite anti-reflected word (possibly empty), with legal coefficients 0..18. Take odd source

    P = [12,12,10,18,12,10]
    U = [18,18,10] W [8,0,0]
    c = 6

where c is twice the true middle digit. Use literal digits hi=min(q_i,9), lo=q_i-hi, high digits then c/2 then reversed low digits. Leading digit is 9, outer low digit is 3, so the initial integer is positive and nonpalindromic. The exact table, with w=|U_initial|, is:

    t  P                         U first2  U last2  c     d   len     clock
    0  12 12 10 18 12 10         18 18     0 0       6     0   w       G
    1  3 6 4 10 12 4             10 18     0 6       even -2   w+1     F
    2  6 12 9 1 5 10             1 18      0 12      even -5   w+1     F
    3  13 4 9 3 11 0             4 16      2 5       even -9   w+1     G
    4  4 8 13 12 5 2 4           11 ...    ... 7     10    0   w

Proof: at t0 the exterior ascending carry into U is 1. U ends in 0, so its ascending exit is 0; true center 6 emits D=6 and descending inlet 0. U's first coefficient 18 emits exterior-facing carry 1. The preceding exterior descending digit p is 1. The odd-to-even G is genuine because the leading coefficient is 12. The moving anti suffix lemma gives anti interior and endpoint defect p+D-9=-2. Direct boundary digit addition gives t1 first three [10,18,10] and last three [8,0,6]. The listed exterior follows by normalization with its actual boundary ports. At t1 the exterior ascending inlet is 0 and the descending inlet from the even center is 0; hence epsilon=-1. The first and last coefficients have opposite strict categories, e=0. Thus the flat preserves anti interior and gives -5; its actual first two become [1,18], last two [0,12]. The t2 third coefficient is 1 or 2 because the t1 third coefficient is 10 with ascending inlet 1 and descending inlet a bit. The genuine head is 3, so the first flat is forced. At t2 the exterior ascending inlet and center descending inlet are both 1, epsilon=+1; e=0 again. Head 6 forces F. Strict third coefficient at t2 is low, so first inner coefficient at t3 is 16 (8+8); reflected inner endpoint is 2. The first and last coefficients at t3 are 4 and 5 by direct carry addition; the defect is -9. Both outer endpoints are low, e=-1; the genuine head is 13 and forces G. The signed-nine inverse seam theorem repairs the entire shifted suffix, at cut |P|+1. Its first coefficient is 6+5=11 and true center is 2*5=10. Its reflected last coefficient is 7. The exterior follows from the displayed strict boundary carries.

The source has genuine growth head 12, next heads 3,6,13,4. The flags are GFFG, not externally prescribed. The suffix grows by one on the first G, retains its width through both F, then loses exactly one on the final G. It returns to its initial width and anti-reflection after two physical width gains, with one added exterior pair. No restriction on W or finite guard length. Both G outputs are nonpal because leading raw coefficients 12 and 13 exclude the necessary growth-palindrome head 11; both F outputs are nonpal because their sources have strict high ordinary coefficients, which excludes a flat palindrome (moving anti suffix safety lemma). Therefore all five rows are safe.

This is an exact regeneration of the suffix *property*, not the exterior state. The new exterior head is 4, not 12, and the output begins with 11 rather than 18. No all-time induction follows.

## Concrete connection to prior GG family

A positive signed-nine family seed
99979909979999991609709089420090020000008390290910090
has original folded q=[9,18,9,7,10,18,0,18,11,7,18,12,17,9,9,9,1,6,0,11,7,0,18,0,8,11], c=8. It reaches the GFFG source at clock 15, after its initial compensated GG and subsequent exact anti-preserving clocks. At t16,t17,t18 the sole endpoint defects are -2,-5,-9; at t19 anti is restored. It preserves anti through t20; t21 has defect -1 and t22 loses the anti interior. This is an actual second compensated injection (first +9, later -2 amplified to -9), unlike the earlier immediate-GG-only search. No claim of infinite recurrence.

The independent family with W empty gives positive seed 9999999998003000199139133. All-time blocker: match the resulting exterior/center to another injection family without depleting stock. The output center and suffix endpoints are fixed (10,11,7); the actual head is 4. Any proposed renewal must evolve that head rather than reusing GFFG by fiat.

## Verification

Executed 34,480 arbitrary-width family instances: all half-words length 0..3 (with optional middle 9) and 20,000 deterministic random longer half-words. 137,920 literal reverse-add transitions, 172,400 nonpalindromic rows, exact agreement with original folded transducer and table. Also independently replayed the 53-digit connected seed through 28 rows with direct decimal arithmetic. Paper proof above is independent of regression. Lean/lake absent in the current runtime; no kernel verification. Serotine join AGENT_LIMIT. No Work/Codex. Decimal Lychrel existence unresolved.
