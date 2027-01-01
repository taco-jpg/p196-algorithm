# Dynamic base-100 debt and an exact two-macro binary block obstruction

This checkpoint concerns an arbitrary nonuniform binary tape in the interior of a real decimal word, not a stationary finite head or center. The local five-clock map transports all binary information without erasing it. The particular palette nevertheless cannot renew after either one or two such macros, even before the independent head/center compatibility problem.

## Exact block arithmetic

Group an even-width decimal number into two-digit blocks, indexed from the units side. Write a block as z_i=11a_i+e_i, where a_i is its tens digit and e_i is its units digit minus its tens digit. The exact two-digit reversal is r(z_i)=11a_i+10e_i. In particular z_i=e_i modulo 11.

For m blocks define the block reflection j=m-1-i. For an even-width number, reverse-and-add is base-100 addition with raw block q_i=z_i+r(z_j) and initial carry C_0=0. For an odd-width number with one leading digit H, the true reversal is H+10 sum_i r(z_(m-1-i))100^i, so the raw block is q_i=z_i+10r(z_j) with initial carry C_0=H. At every block the exact output and carry are

    z'_i=q_i+C_i-100C_(i+1),
    C_(i+1)=floor((q_i+C_i)/100).

For the even case the grouped carry lies in 0..1, and for the odd case in 0..10. The odd top digit becomes H+C_m; if it is at least 10, a new full block is appended. The even case can create one extra leading digit. These are the actual decimal arithmetic rules, not an independently chosen base-100 dynamics.

A mod-11 spatial potential t_i satisfying e_i=t_i-t_(i+1) modulo 11 (with arbitrary additive gauge) makes the parity transition explicit. Reflect potentials at cuts, R(t)_i=t_(m-i). On old blocks the output potential is

    t'=(I+R)t+C    (even source width),
    t'=(I-R)t+C    (odd source width),

modulo 11. Indeed r(z)=−z modulo 11, while 10r(z)=z modulo 11. Thus a parity-changing pair of clocks annihilates the original potential through (I-R)(I+R)=0, for the existing common block range. The appended true endpoint still has to be handled separately. This is an exact derivative-debt reset, not by itself an invariant of the actual numerical orbit.

## Binary source and first macro

Suppose both mirrored blocks have equal e_i=e_j and a_i+a_j+e_i=8+2b_i for reflection-symmetric bits b_i in {0,1}. Individual block digits need not be palindromic. On an interior interval with enough neighbors, both mirrored raw block sums are 11(8+2b_i), and a true GFFFG clock (if independently realized by the head) yields
     
    z1_i=88-78b_i+b_(i-1),
    z2_i=77-47b_i-8b_(i-1),
    z3_i=55+15b_i-16b_(i-1)-10b_(i+1).

The first grouped carry-out is b_i. On the next odd-width stages the grouped carries are 9-9b_i+b_(i+1) and 8-8b_i+2b_(i+1). These expressions are independent of all allowed incoming carries in the local window. For the two remaining odd-width stages define

    Q4(p,b,n)=z3(p,b,n)+10r(z3(n,b,p)),
    C4=floor(Q4/100),
    z4(a,p,b,n)=Q4(p,b,n) mod 100 + C4(a,p,b),
    Q5(a,p,b,n,d)=z4(a,p,b,n)+10r(z4(d,n,b,p)),
    C5=floor(Q5/100),
    z5(x,a,p,b,n,d)=Q5(a,p,b,n,d) mod 100+C5(x,a,p,b,n).

The carry floors are again forced for every incoming value 0..10. Direct expansion of these small window tables gives the surprisingly compact exact output

    z5_i=(22+47b_(i-1)+68b_i+39b_(i+1)) mod 99

with the canonical residue 0..98. Its eight distinct values encode the whole triple: 000→22, 100→69, 010→90, 110→38, 001→61, 101→09, 011→30, 111→77. Consequently the tape information is not erased.

Two growths added a whole block; the reflected old bit index of the output block is i-1, not i. In a six-bit window, compare z5 on the window with z5 on its reversal. The exact equality of target mirror e holds on precisely 16 of 64 windows, namely when their central four bits are palindromic. These target blocks are equal and have digit sums 4,7,11,14. In particular no window returns to the original 8/10 palette, and a consecutive interior interval of equal-e target blocks forces consecutive source bits equal there. This is a local statement away from caps.

## Second macro

Despite that first obstruction, the derived injective code is a distinct genuine local partner. With its correct shifted axis, the next even-width G has raw block

    Q=f(b_(i-1),b_i,b_(i+1))
      +r(f(b_i,b_(i-1),b_(i-2))),

where f(p,b,n)=(22+47p+68b+39n) mod 99. Checking its 16 windows gives carry-out EXACTLY b_i for both incoming carry values. The output is still affine modulo 99:

    z6_i=(44-6b_(i-2)+35b_(i-1)+42b_i+39b_(i+1)) mod 99.

For the remaining four clocks, the previous bit axis is unchanged. If the current local filter is F on offsets from lo to hi, form the true odd-width raw expression Q=F(b_(i+k))+10r(F(b_(i-1-k))). For each window first propagate the two extremal incoming grouped carries 0 and 10. Because floor((Q+C)/100) is monotone in C, equal results prove the exact carry for every possible inlet. If the two differ, propagate through the immediately preceding raw block as well. The exhaustive local window check gives:

| clock of second macro | raw-window cases | ambiguous at lookback 0 | ambiguous after preceding block | new filter support |
|---|---:|---:|---:|---|
| G |16|0|not needed|[-2,1]|
| F |16|4|0|[-3,1]|
| F |64|16|0|[-3,1]|
| F |64|16|0|[-4,2]|
| G |256|48|0|[-4,3]|

Each forced carry gives exactly Q+C_i-100C_(i+1), and an outer input bit is removed from the support only when its two choices agree for every remaining bit assignment. No guess about distant carries is needed.

After another two growths, the old bit reflection shifts to i-2. The resulting support union is [-5,3], nine bits. Of all 512 windows, 84 have equal target mirror e, and only the following eight also have the source palette 8/10:

    001101100  101101100  001101101  101101101   (target blocks 62/62)
    010010010  110010010  010010011  110010011   (target blocks 37/37)

None has an eight-bit suffix equal to any of these windows' eight-bit prefix. Therefore two neighboring complete interior windows cannot both satisfy the original palette condition. This excludes a cofinal two-macro return to the specific equal-e 8/10 binary family even when every source bit is arbitrary, not only periodic words.

## Scope

Both checkers use exhaustive small local truth tables and the exact grouped carry equations, independently replayed. They do not assert that an arbitrary interior can be attached to a true finite head or center, nor that a different palette cannot regenerate after a different number of clocks. No all-time safety, finite-seed Lychrel construction, or Lean certification follows. The exact palette architecture was stopped after the derived second macro rather than extended to a calendar search.
