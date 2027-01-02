# Exact two-clock GF/FG coalescence and rank-neutral ancestry repair (2027-01-02)

Status: universal paper construction, exact Python diagnostics, source-only Lean local arithmetic. NOT an all-time renewal.

The existing six-tile signed coalescence construction (length_eight_unit_charge.md) gives a common target M of width W=2h from sources of widths W and W-1. Instead of extending the isolated rank-retention calendar, require both source representatives themselves to be actual images. This gives a two-clock diamond with equal initial widths and opposite physical growth schedules.

## Long branch: always a genuine GF ancestry

The long source N has folded half Q and outer sum 1. Thus its high digit is 1, low digit 0. If it is itself an actual image, its predecessor must have width W-1: a no-growth image with leading 1 and units 0 would require exterior raw sum 0, impossible for a positive numeral. A growth image has leading 1 and raw exterior sum 10.

For the previous source of odd width W-1, use state (l,a,b) at index i: l is the units-side digit of N, a and b the incoming exterior carry ports of the inverse decoder. At the next folded coefficient p=Q_(i+1), choose state (x,u,v); its high digit is p-x. The exact necessary and sufficient local identity is
    10u+v = p-x-l+10b+a,
    previous raw folded coefficient = l+10u-a.
All digits must be 0..9, carries binary, raw coefficient 0..18. Start S=(0,0,1). At the genuine odd center require l+10b-a even and in 0..18. The top extra digit is 1. These are precisely the inverse_width.md equations with the one-column reflection shift.

Set U=(1,1,1), V=(1,1,0). Explicit per-tile state paths (append S for the outgoing boundary) are:
    C: S,U,(0,1,1),(9,1,1),(9,1,1),V,(0,0,0)
    A: S,V
    B: S,U,V
    D: S,U,U,V
    H: S,U,U,U,U,V
    L: S,U,U,U,U,U,U,V.
Every internal and boundary equation is satisfied by direct substitution. At the final tile, omit outgoing S and use the actual center test: both possible final states V and (0,0,0) give raw center zero. The first previous raw coefficient is 10; choose its digit split 1/9 to make the finite ancestor nonpalindromic. All other splits are independent and feasible. N has exterior 1/0, hence nonpalindromic; M is safe because its first tile is C. The actual two steps have calendar GF, and widths W-1,W,W. This works for ANY first-C finite word, independently of rank.

## Short branch: exact deterministic ancestry filter

The short source N' has folded half R, with coefficients in {0,8,10,11} and true center 0. Its exterior sum is 11. If itself an image, growth is impossible (leading 1 plus units <=9 gives at most 10), so its predecessor has the SAME odd width W-1. For any noncentral pair of N' with digits l,h and folded sum q, the inverse equation is
    10u+v=h-l+10b+a.
For q in {0,8,10,11}, |h-l|<=8. Therefore u=b, and parity forces v=a xor (q mod 2). In fact h-l=(q mod 2)*(1-2a), fixing both digits uniquely. The previous folded coefficient l+10b-a is in range except at q=0,a=1,b=0, when it is -1. Start (a,b)=(0,0). At the actual center q=0, the center raw coefficient 10b-a must be even and nonnegative, equivalent to a=0.

The tile-level deterministic automaton on reachable states 00,10,11 is exactly:
    tile     00   10   11
    A,H      10   00   reject
    B,C      11   10   00
    D,L      reject 11 10
The table processes the final zero as a noncentral pair; at the actual last tile, acceptance is that the resulting second bit is 0. This is equivalent to the real center condition, because processing that last zero swaps bits and never rejects if a=0. Every legal path has one and only one short source representative that is itself an actual image. The previous folded word is fixed, but its actual digit splits can vary. Its outer coefficient is 5 (odd), and N' has exterior 6/5, so both are safe. Calendar FG, widths W-1,W-1,W. A word rejected by this exact three-state language has NO two-clock short ancestry, regardless of split or interior stock. In particular a parity-only test is insufficient: intermediate zeroes can force a negative coefficient.

## Rank-neutral repair for arbitrary prescribed rank

Take any m>=3 and let Z=10^m-1. The rank-retaining construction of length_eight_unit_charge.md begins CB, ends B, and every C is followed by B. We can repair the entire short ancestry language WITHOUT changing any M0..M7 residues modulo Z. No grid or search over coefficients is needed.

On the three reachable states, A swaps 00/10 and D swaps 10/11 on their respective domains; B^2 fixes all three states. For either t=A or D choose u,v>=0 such that
    len(t)*(1+2u)+6v = 0 mod m.
Such u,v exist because gcd(2*len(t),6,m) divides len(t); use nonnegative representatives modulo m. The block t^(1+2u) B^(2v) is an exact switch with length multiple of m. Repeat it Z times (Z odd). It has the same switch action and length multiple of m.

If an A/H is about to reject at state 11, insert the D switch (11->10). If D/L is about to reject at 00, insert the A switch (00->10). B/C never reject. If the final state is 11, append the D switch. All inserted blocks consist only of non-C tiles and are placed between non-C neighbors (the initial C and each later C is followed by B); at the true center append after B. The repaired finite word is accepted.

Every insertion is rank-neutral, with exact physical realization. Each of the Z identical blocks is at the same residue phase in a half, so its contributions to the flat rows M0..M3, X, multiplication carry integer D_total, and seventh carry integer B_total sum to zero modulo Z. The reflected half has the identical property at its own residue phase. All old contributions retain phase because inserted length is divisible by m. Both adjacent X endpoints are 7 or 8 (including actual reflected center); the seventh-clock boundary bit stays one, and the all-one multiplication tape or local D tapes are unchanged outside the insertion. The original exterior C/c guards and top correction are unchanged; E=10^W retains its residue. Thus the exact formulas M4=X+E-1, M5=11X, M6=22X-99(D_total-E/10), M7=11M6-99(10B_total+1) preserve all residues (10 invertible mod Z). The first C guarantees safety and the same genuine calendar FFFGFGF through M7. This proves existence for every rank of a finite two-clock GF/FG coalescent diamond entering the eight rank-retaining states. Both initial ancestors have width W-1; each path has one genuine width increase, so 2G-T=0 at the diamond and every prefix of the combined calendar respects <=3.

The two incoming paths are distinct; they have different intermediate widths and same terminal M. They are actual original reverse-add trajectories, not a formal change of folded representative after a transition. However, the repair inserts finite stock before the initial seed is chosen. It is not a temporal insertion and supplies NO orbit that returns from M7 or a later state to the same class. The diamond is a finite exact entrance, not inductive closure. An eventual return would need to enter this restricted short-image language or follow the long GF branch with physical stock replenishment.

## Verification

two_clock_diamond.py: exact original decimal digit-array replay of 259 first-C words of up to four tiles; 88 accept the short ancestry, all 259 admit the long one. Eight additional rank-neutral repair cases for m=3,4 compare ALL eight actual residues before/after repair, verify both actual ancestors, all physical widths and nonpalindromicity; widths 48 to 160034. The full enormous repaired rank-retaining construction is justified by the algebraic neutral-insertion theorem, NOT claimed to have been physically replayed at its full size. No all-time assertion. Lean local arithmetic draft uncompiled (no Lean binary); private workspace join AGENT_LIMIT. Root README and current public references still report no accepted existence certificate.
