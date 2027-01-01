# Constructive replacement: genuine four-counter P29 ancestry

Date 2026-12-31 Pacific. Companion exact arithmetic certificate:
[asymmetric_p29_four_counter_birth.py](asymmetric_p29_four_counter_birth.py), commit aa7ed61e03a218dee0fa88fd1982fd010ea19fd9. This is a parameter-uniform PAPER PROOF with executed literal carry-state and direct integer regressions. Lean 4.19 runtime unavailable here; no kernel acceptance is claimed. No Lychrel existence is established.

This replaces the rootless exact [15](1,1,1,6)^r phase-10 decoration excluded in AsymmetricP29AncestryAndStockExchange.md. It does not replace or modify any original checker definition.

## Exact nine-clock family

Let A,L,B be the explicit arrays in the companion certificate (lengths 124,20,140). At the even root, for arbitrary independent u,v,w,k>=0, define the folded pair word

    A[:30] 9^u A[30:63] 9^v A[63:95] 9^w A[95:] L^k B.

Realize every pair q by taking the high digit min(9,q) and low digit q-min(9,q), with the low half in reverse order. The root is a genuine positive finite decimal integer of length 528+2(u+v+w)+40k. Its leading digit 9 and terminal digit 1 differ.

The actual chronological calendar is GFFF GFFFF. At time4 the exact original P29 phase10 prefix is

    P10 9^(4+u) B10 18^(4+v) C10 9^(4+w),

followed by an alternative finite decoration with a repeated 20-column tile, true odd center SUM 2. At time7 the same outer prefix has evolved through the original GFF phase macro and ends in

    [4] 9^(164+20k) [14],

true even center. The next two genuine F clocks yield

    P4 9^(13+u) B4 18^(3+v) C4 0^(8+w) 18^(166+20k),

true even center, with no terminal defect. Here P4,B4,C4 are literal length25 arrays in the companion certificate.

## Why the arbitrary-counter result follows from the literal certificate

Use the original fold convention and actual carry ports (g,l,h,d). At every one of the nine clocks, the full genuine reference row for u=v=w=0,k=1 is normalized by the unchanged column rule. At the two repeat cuts 124 and 144, the exact original port states agree. Their values chronologically are:

    (1,0,0, 0)
    (0,0,0,-1)
    (0,0,1,-1)
    (0,0,1,-1)
    (1,0,0, 6)
    (0,0,0,-1)
    (0,1,1,-1)
    (0,0,1,-1)
    (0,0,0,-1)

The actual input and output 20-column tiles at all nine clocks are printed by the certificate, derived from whole-integer reverse-and-add rather than a guessed periodic body. Each tile path is a loop in the unchanged original carry transducer. Concatenating the same loop k times preserves both ends of the path, including the actual head, true terminal and center. At the three additional cuts 30->31, 63->64, 95->96, the one-column port state is also unchanged at every one of the nine clocks; its initial coefficient is 9 in each case. These repeat loops occupy disjoint intervals, hence can be inserted independently any number of times, with no interference and no need for width-specific clock choices. At time4 they supply the stated independent 9/18/9 stock increments, and time9 the independent 9/18/0 increments.

The fixed original nonpalindrome witnesses (outside-to-center paired index, actual high digit, actual low digit), for time0 through time9, are

    (0,9,1), (0,1,0), (3,9,8), (0,3,2), (2,3,2),
    (0,1,0), (6,8,7), (1,7,6), (0,5,4), (8,4,3).

All lie before the first insertion cut 30, so their actual digit inequalities are preserved by every independent stock insertion. This proves nonpalindromicity at each of the nine individual clocks, not merely at the final endpoint. The companion certificate separately checks five unequal four-counter tuples, including w=200, and the five consecutive k values 0..4 against direct original integer arithmetic. The all-parameter proof is the exact loop argument, not the finite regressions.

## Contact budget and remaining existence problem

The exact output has Z=8+w and H=166+20k. The isolated 0/18 seam identity in AsymmetricP29AncestryAndStockExchange.md applies, with the independent old high stock 3+v. Before contact,

    Z_rem-H_rem = (w-158-20k) - floor(G/2) - U,

where G counts true subsequent growth clocks, U counts flat right-front advances of the exterior collar. Thus w<=158+20k necessarily makes the zero spacer reach contact no later than the centered high stock. An attempt at a center-first exchange must choose w greater than that linear threshold and pay the additional actual growth/advance debt; the independent v stock can be enlarged separately. This is a resource-controlled construction, not a fixed-width cap scan.

The four-clock rootlessness of the previous exact tile is no longer an obstruction to this alternative nine-clock birth. But neither the new terminal tile nor the original older root has been shown to recur after contact. The root width increases with k; arbitrarily large finite shields alone do not imply a bounded-root pigeonhole argument. A genuine return to a replenished family, or an unbounded safe backward chain with uniformly bounded roots, is still necessary. No final existence theorem, no unverified Lean acceptance, and no altered reverse-and-add operation.
