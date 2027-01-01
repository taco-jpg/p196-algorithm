# Aligned intrinsic contact and two-parity near-anti transport

**Scope:** Actual finite positive odd source obtained by setting the middle orientation run to v=2 in the heterogeneous GGF family. Choose w=u+1, u>=12, to align a real near-anti folded core after its intrinsic contact. Exact fourteen-clock safe transport; core length remains unchanged during the subsequent two parity macros. One directed fixed-strip insertion controller fails; no Lychrel proof or all-time recurrence, no Lean claim.

## Exact short contact and near-anti alignment

Use the original folded source in the [GGF relay](README.md), now v=2, independently variable large outer u,w. At age3 the formerly separated two opposite wall collars overlap by one period. Their true merged five-block collar is

    [9,8,9,18,14,18,18,5,13,0,0,4,0,9,10],

total135=5*27, exactly neutral. The actual next clocks FFG at age6 annihilate the intermediate species, leaving the same pure p3 body (global phase [9,12,6]) on both sides. The resulting compact 15-column disturbance is

    [7,8,7,9,11,16,12,9,6,2,7,9,11,10,11]

replacing [6,9,12]^5, at positions 3u-1 through 3u+13. It is exactly anti-reflected, and its integer sum equals the undisturbed reference. This is a real contact, not virtual concatenation.

At age6 the true folded row is even, length m=3(u+w)+9, head [1,6,12,...] and tail [...,9,5,12]. For w=u+1, m=6u+12 and the pulse axis is exactly m/2. Thus q[1:] is anti-reflected about that axis, with its single defect pair q_2+q_(m-2)=17 (all other mirrored sums18). This is the deliberately aligned outer-stock relation, not a contact grid.

## True two-parity defect strip

For the anti core starting at index a and ending at m-1 define defect e_i=q_i+q_(a+m-1-i)-18. The next real clocks are FFFG FFFG; actual source widths/centers below. At G, the anti axis advances by 1/2, so update a by1 for even-source G and leave a unchanged for odd-source G (the latter grows m by1). F leaves a unchanged.

The anti defect strip, writing each mirrored pair once from the outer edge of the core, is

    age6:  a1, even, defect (relative index1) -1
    age7:  a1, even, index1 -2
    age8:  a1, even, indices0,1 -1,-4
    age9:  a1, even, indices0,1 -2,-8
    age10: a2, c6,   indices0,1 -1,+1
    age11: a2, c14,  indices0,1 -3,+2
    age12: a2, c8,   indices0,1 -5,+4
    age13: a2, c16,  indices0,1 +9,+7
    age14: a2, even, indices1,2 -2,-2.

Thus the core length m-a stays constant while the true guard grows from1 to2 and the defects remain confined to the first three cells at each end throughout these eight clocks. This is an exact nondepleting **finite** core transfer; the final defects and head guard are not the original ones.

## Exact all-parameter pump certificate

[near-anti-contact-two-parity.js](near-anti-contact-two-parity.js), exact blob `04dde366106ff112b5698eb7a3036e71cabd87ca`, uses actual literal reverse-add and original two-direction carries with genuine terminal parity throughout. Base u=12,w=13 and independent one-period increases give full carry/previous-high-delay loops at fixed cuts19,65 for all fourteen clocks (calendar 11000100010001). Repeating either three-cell tile preserves the emitted insertion, clocks, and actual center at the same cut. Equal numbers of both pumps give all u>=12,w=u+1. At age6..14 the right pump may also be placed at the mirror cut a+m-19; its tile is the reverse complement of the left, and its one-insertion word agrees with the fixed-cut insertion. As U B=B V implies U^k B=B V^k, this sliding identity holds for arbitrary repeat count. Therefore the same bounded mirror defect pairs are preserved, not merely tested at a few lengths. All fifteen real folded rows have an odd raw witness strictly before cut19, so cannot be palindromic.

The earlier exact separated GGF source proof remains independent; this is specifically the short contact v=2 and the alignment w=u+1.

## One bounded moving-guard recurrence attempt

The pure near-anti seed `[1,6,12](9,12,6)^8[9,5,12]` even replaces the symmetric interior pulse by perfect p3, retaining the same head, terminal and one near-anti defect. For this single actual seed, use defect radius3 and guard bound8, with exact numerical reverse-add and true carry verification. The controller compares earlier/later states only if the entire anti core and true center and body phase agree, then tests whether the later outer guard is the earlier guard with a literal tile inserted. A genuine candidate is accepted only if that tile has a full physical low/high/delay cut loop throughout the complete actual macro and returns as the same tile. This would pump arbitrary copies, rather than merely observe a similar cap at two times.

Exact checker blob `eec03e3ac1c15a91b9177d2980f7a267efc92be6`: no insertion recurrence before the defect exits the fixed strip at age11 from this pure seed. Through age8 it gives the same FFFG×2 defect sequence; next actual F,F,F, head1→2→4→9, yields relative defect values [-1,2,-7,+1] at indices0..3 (and mirror) at age11. All twelve inspected integers remain nonpalindromic. The +1 at relative index3 lies outside radius3, so the controller stops. No enlarged guard/strip, phase search, or subsequent horizon was attempted. This is a scoped failed bounded-insertion architecture on a single directed family, not a general near-anti no-go.
