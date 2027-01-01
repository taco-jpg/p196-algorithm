# Actual two-clock nonuniform ancestry of a minimal-mass repunit jump
2027-01-01; follow-up to 479020280652575c9ae519bcece88e85c8d7f87e. Analytic exact finite identities, arbitrary parameter, no Lean replay, no all-time witness.

Let d=4m+1, m>=1, L=8d-1. Eight blocks j=0..7, each d slots, omit the last slot (7,d-1). Each row below specifies the vector in increasing j order at slot r mod 4 for r<d-1, with the special vector at r=d-1. Define actual integers A_d, B_d, D_d by the three rows R,M,T:
    r      R        M        T
    0      01048900 10539450 20087991
    1      00120849 31020948 71132886
    2      90009903 84911004 68813118
    3      04509491 14484501 29977002
    special 2307690  2274723  5449455

True carry vectors for the two successive additions:
    r      C        E
    0      00101010 00010100
    1      01010100 00101000
    2      00110001 00000101
    3      10001100 10100000
At ordinary slots r<d-1, the reflected source slot is d-2-r, congruent to 3-r mod 4. At the special slot it is the same slot in block 6-j. For (S,D,H)=(R,M,C) and (M,T,E), all 32 ordinary identities
    S[r][j]+S[3-r][7-j]+H[r][j]-10 H[(r+1)%4][j]=D[r][j]
and all seven special identities
    S[special][j]+S[special][6-j]+H[0][j]-10 H[0][j+1]=D[special][j]
hold literally, with output digits 0..9 and carries 0/1. Initial carry H[0][0]=0 and terminal H[0][7]=0. Because d-1 is divisible by four, every seam has exactly the printed carry. Both clocks are actual nongrowth additions at true width L, including the actual center. Thus B_d=A_d+rev(A_d), D_d=B_d+rev(B_d), without a folded alias. The endpoints of A_d are 1 and 0; B_d and D_d each differ at their second outer digit (B_d: 0 vs 3, D_d: 8 vs 7). Hence all three are nonpalindromic.

Every M column has digit sum 9 in each j mod 3; every T column has digit sum 9 in each j mod 4. Hence B_d is an actual positive multiple of 10^(3d)-1 with minimal digit mass 27d, and D_d a positive multiple of 10^(4d)-1 with minimal digit mass 36d. The landing quotient is strictly less than 10^(4d). A_d also has mass 27d (sum of four ordinary columns 108, special column 27), but its block residue sums are not all 9, so no claim of the earlier repunit divisor is made. Example d=5:
  139009040949896990870024050103400120900
  -> 148030045250947410948123749052441021831
  -> 286150189501894732797138498104981052672.

Exact integer controls at d=5,9,13,17,33,101 agreed with both carry identities, widths, masses and nonpalindrome checks. All-parameter proof is the finite identity table above, not the controls. This is a true higher-mass/nonminimal (relative to the 3d divisor) root genealogy with one actual earlier clock, not a shorter-width predecessor or all-time closure. In particular the prior F gauge's special vector need not be fixed when seeking ancestors. A fixed-width predecessor already existed outside that restricted gauge (at d=3); no global rootlessness assertion. Direct width-reducing ancestry into the constructed jump family has not been proved. Need a variable-scale recurrent macro or unbounded safe histories descending to a bounded root pool. No Lean runtime in this environment, no kernel check claimed.
