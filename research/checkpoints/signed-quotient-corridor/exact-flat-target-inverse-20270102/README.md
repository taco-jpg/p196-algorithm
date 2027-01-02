# Exact two-clock inverse language of flat palindrome targets, with divisible-11 ancestry

2027-01-02. New target-side inverse characterization, not the earlier mixed-source grammar c6a5dac2 (which characterizes the source of a G-F hit). Read requested d0c384a524a19522b45249c5908c39fd1d463bca and current common-three-clock-hit-forbidden checkpoint. Current repository README and public references still report no accepted existence proof. No global invariant found. This pivot includes both calendars FF and GF and retains modular source realizability and actual centers.

## Exact theorem

Let P be any positive decimal palindrome with width L, digits y_i indexed exterior to center. Fix g=0 or 1, W=L-g>=1. There exists a positive W-digit N divisible by 11 such that A(N)=N+rev(N) has width L and A(A(N))=P by a flat final step **iff** the following finite path test succeeds. (Removing the residue test gives the same equivalence for arbitrary positive N.)

Start with state (u,v,h,r)=(0,g,g,0); u and v are low incoming and high outgoing carry, h is saved high digit (used only for g=1), r is accumulated alternating digit sum mod 11. For each old paired column i=0,...,floor(W/2)-1, choose actual source digits lo,hi in 0..9, with hi>=1 at i=0, and b in {0,1}. Set q=lo+hi, (a,s)=divmod(q+u,10), (v0,t)=divmod(q+b,10). Require v0=v and y_i=s+t if g=0, or y_i=s+h if g=1. Advance to (a,b,t if g=1 else 0, r+(-1)^i lo+(-1)^(W-1-i)hi mod 11).

The following exact terminal conditions are necessary and sufficient:
* W even, g=0: u=v, r=0.
* W even, g=1: u=v, r=0, y_(W/2)=2h.
* W odd: choose actual central source digit d in 0..9 (nonzero if W=1). Write (v0,s)=divmod(2d+u,10). Require v0=v, r+(-1)^(W/2 floor)d=0 mod 11, and y_floor(W/2)=2s for g=0 or s+h for g=1.

Proof: a flat palindrome successor has all raw mirrored sums <=9, and its digits equal those sums. For completeness, if a flat successor is palindromic, comparing its digit equations at i and L-1-i gives c_i-c_(L-1-i)=10(c_(i+1)-c_(L-i)); both differences vanish since carries are binary. Together these equalities and c_0=c_L=0 force all carries zero. Conversely all raw sums <=9 yield no carry and a palindrome. Thus the test needs to reconstruct precisely the pair sums of A(N) from the target digits. The first-step paired carry equations are exactly the stated divmod equations. In G, the newly emitted leading 1 is saved h initially, and each low output pairs with the *previous* high output, not the simultaneous one. At the true old even center the two carries join, and if growing the new single center digit is the last saved high output h. At the true old odd center the single old q=2d is processed once with outgoing carry v; if growing it pairs with h, otherwise doubles. All digits of the full symmetric pair-sum word are thereby constrained, including center. The initial high carry g fixes the actual first width (for F the first nonzero high input ensures nonzero high output). The alternating sum test is exactly N divisible by 11 since 10=-1 modulo 11. Conversely concatenate the chosen source digits in the unique reflected order, with the chosen center if odd. Joined carries satisfy every original column equation and both ends, so uniqueness of ordinary base-10 normalization gives exactly A(N) and the asserted width. The target sums are literal digits of P, hence no carry on the second clock. This reconstructs a real finite ancestor from every accepting path; no relaxation is used in this equivalence.

## Universal new target exclusion, independent of both calendars and modulus

Drop residue and head constraints to get all-port graphs F (4 ports) and G (40 ports). F edge uses q=0..18 and b=0..1, output s+t, successor (a,b). G edge uses the same q,b, output s+h, successor ((a,b),t). Allow any starting port for an interior block. Exact finite scans show:
* F cannot emit 00d00 for d in {1,3,5,7,9}.
* G cannot emit 00d00 for ANY d in {1,...,9}.

For W odd, g=1, the last paired target column is the old single center; it is also an allowed relaxed G edge by taking q=2d and b=u. Therefore this exclusion applies to every complete exterior-to-center **paired half**, including its final pair, but not a block using an unpaired target center. F's ordinary paired half is exact without this relaxation.

A growing palindrome is 11 times a symmetric binary decimal word (known exact growing-hit characterization in Foundations/LychrelDigitSums.lean). Its literal digits are sums of adjacent bits with zero exterior padding; a nonzero digit cannot be isolated between zeros. Hence for EVERY palindrome reached at time >=2 (flat or growing), its paired half excludes all five odd singleton patterns 00d00. This is a necessary backward language, not a claim that an orbit avoids all palindromes.

Strict all-width separation in the divisible-11 sector: take H=2001001002 and N_r=H followed by len(H)+2r zeros, r>=0. H has alternating sum zero, so N_r divisible by 11. The first exact step gives the palindrome with half H followed by r zeros, reflected. No carry; source nonpalindromic. That palindrome contains 00100 in its paired half. It cannot occur at time>=2 of any positive original orbit (even one not divisible by 11). In particular arbitrarily wide divisible-11 palindromes with a one-clock ancestor have no two-clock ancestry. This is strict target-side pruning rather than another obstruction to local compensation.

## Evidence

The literal audit (verify.py) enumerates every divisible-11 positive source of widths 1..5, then independently checks EVERY palindrome candidate for the two calendars and corresponding widths. Exact distinct target counts (F-F, G-F) by source width: 1:(0,0), 2:(2,2), 3:(2,4), 4:(22,35), 5:(19,56). 3087 decisions, 142 accepted; all matched. The separate strict family was checked for r=0..100. The finite all-port exclusion was evaluated for all nine singleton patterns, using the formulas in verify.py. These checks support the symbolic all-width argument but cannot establish infinite avoidance.

Core.lean is an uncompiled Lean 4.19 local graph/arithmetic draft; no local Lean installation. Physical embedding and modular completeness are paper/Python only. Serotine authenticated status but join returned AGENT_LIMIT. No Work/Codex or paid credits. No all-time seed. The exact modular inverse enables target-side pruning with actual realizability rather than merely intersecting local necessary conditions.
