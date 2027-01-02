# Targeted 21-clock central switch with balanced two-front stock

2027-01-02 Pacific. Read stack-head-budget README and recovery.py and normalized-center-return README on main. Compared 3e8b5f402b72e0febb4c300b5f3e88b521ecffb8 against main (43 ahead, connector returned no file list); inspected main tip 5f89ab821f36ee9beb073ed889dc869663f47b2b and free-calendar-center-head-product/check.py. This is a specific return from the previously synthesized center 8438, not general cap enumeration or independent local stack learning.

## Exact conditional return

Use the normalized center map established in opp9-normalized-center-return. For a padded k-digit X with strict outer sum >9, put Q=10^k and Z=X+rev_k(X)-Q. Under G the next X is 10Q-1-Z, flipping orientation. Under F strip all exterior pairs summing 9 from the padded Z, then complement if its new outer sum is <9. This is exact under persistence of the separated opposite-port gap. All arithmetic uses the true center.

The following specific calendar W returns X=8438, with orientation flipped, eight G and four right retreats. A left tail realizing the same port sequence is T=[1,7,6,3,13,7,16,2,18,2,0,17,14,12,7,4], preceded by a sufficiently long zero guard and followed by a nine gap. The table is a direct evaluation of the original folded recurrence, with prescribed flags (not a claim of an autonomous orbit). Columns are t, flag, X, ascending gap bit, left displacement, cumulative right retreat, left tip.

    0  - 8438    0 0 0 4
    1  G 93213   1 1 0 14
    2  F 75547   0 0 0 4
    3  G 949895  1 1 0 14
    4  F 5115    0 1 1 8
    5  F 9769    1 1 1 18
    6  G 90551   0 2 1 8
    7  F 93939   1 2 1 18
    8  G 912121  0 3 1 8
    9  F 966659  1 3 1 18
    10 F 923328  1 3 1 17
    11 F 746657  1 3 1 14
    12 G 9496695 0 4 1 4
    13 F 53635   1 2 2 11
    14 G 992729  0 3 2 1
    15 F 920028  0 3 2 3
    16 F 740057  0 3 2 8
    17 G 9509895 1 4 2 18
    18 F 989     1 4 4 17
    19 F 978     1 4 4 14
    20 G 9142    0 5 4 4
    21 F 8438    1 4 4 16

Net left stock +4, right stock and gap unchanged: the center width returns and dx=dy=4. Both fronts remain strict with opposite ports by the table. In particular at t18 the right pops twice, while the left does not retreat; balance need not be simultaneous. The terminal left tip is the complement of the initial one, but the rest of the tail has not been shown to regenerate. The same finite local calculation is valid for any zero and nine guards of lengths at least 64: a zero cell resets both carries to zero; its interior remains zero under F or G (at most two cells lost per clock). Opposite-port nines transmit carries and their interior remains nine under both maps; at most one boundary column per side is lost per clock from an interior subblock. Inserting extra homogeneous cells at a surviving interior cut therefore commutes with each of these 21 local updates. The center formula includes the genuine odd/even center. Conditional safety follows from the emitted unequal mirror digits 0 and 9 in the preserved gap. This is a finite arbitrary-width *conditional* return, not a physical all-time construction.

## Actual positive family for the first 16 clocks

Let H=[15,2,1,18,11,1,12,8,18,10,13,14,1,16,7,8,2,4,9,10,9,1,8,1,12,9,17,15,10,14,1,8,17,16,4,1,9,9,9,7,18]. Define q=H ++ 0^L ++ T ++ 9^M, L,M>=64. Split each q as high=max(0,q-9), low=q-high. Concatenate the high digits, literal center 8438, and reversed low digits. This is a positive finite integer with true width 2*len(q)+4. The outer raw coefficient 15 is odd, so the initial number is not palindromic. The actual first 16 clocks follow W and preserve the gap. The heads at t0..16 are 15,6,12,3,7,14,5,10,1,3,7,14,5,11,2,4,8. This is verified by original decimal reversal and addition, not by prescribing flags. The zero guard has ample surviving interior for the 16-step exact local argument above. At t16 the required next G cannot occur: head 8 plus any incoming bit is at most 9. Thus the 21-clock controlled return is not physically realized by this family. The family cannot close the return by modifying the distant center or inserting more zero/nine guard cells. It does not rule out another exterior or calendar.

## Verification and limitations

Executed audit.py: 81 actual seeds, 1296 matched literal transitions, 1377 nonpalindromic rows, 21 controlled joint transitions. Specific return obtained by exploring paths from fixed center 8438 and the necessary scalar head transition, then targeted left-tail/head carry synthesis; no generic cap scan. Scalar head feasibility alone is insufficient. Paper argument is conditional for 21 clocks and actual for 16. Lean 4.19/lake not available locally; no actual kernel verification. Serotine AGENT_LIMIT. No Work or Codex. No decimal Lychrel existence proof. Next gate is actual head synthesis for this or a different balanced switch, followed by regeneration of the complete stock rather than only the center and tip.
