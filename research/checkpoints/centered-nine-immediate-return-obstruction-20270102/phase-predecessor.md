# Alternative contact birth: exact flat predecessor phase restriction

2027-01-02. Independent audit of the alternative cap family in [README.md](README.md). The original paper/chained contact master is unchanged. New result: every long replacement packet is either rootless or necessarily a singleton-nine birth through a specific stock-free odd-width center-4 predecessor. The exact phase restriction is not an all-time Lychrel theorem.

## Scope and physical row

Let r=2u+1 be odd with u>=1 (r>=3), 1<=i<=7, 0<=j<=8 and i+j>=9. The actual odd-width target N has outer-to-inner raw row

    [10+i,j,(0,9)^u,0], true center digit 9.

We classify predecessors of **any genuine same-fold representative of N**. Existence means some such representative has that predecessor; it does not claim a literal predecessor of every possible digit split. The subsequent original G,F dynamics is determined by this fold, as in the earlier birth. The case r=1 is outside the rootlessness and delay claims.

Every genuine predecessor has width equal to N or one less. A growth output has leading1 and a units digit in 0..9, so its first raw sum is <=10. Since the target's head is 10+i>10, no G predecessor exists. Thus any predecessor is an odd-width physical F.

Write two-sided cuts as bits ab = incoming low carry a / outgoing high carry b, with new inward cut cd. The actual F emission v of source raw x is governed by

    c=floor((x+a)/10), b=floor((x+d)/10),
    v=(x+a) mod10+(x+d) mod10.

This is exactly the arithmetic in original `P196.FoldedCarryTransducer.Definitions` (`nextState`, `emit`, `Transition`), with overflow0, initial cut00 and actual odd terminal. No arbitrary carry or padded center is substituted. The accompanying Lean core proves the arithmetic relation and word induction (it does not import the full original transducer or formally prove the entire original-digit adapter).

## Exact all-length classification

The only v=0 edges are 00 --0--> 00, 01 --10--> 10, 11 --9--> 11. The v=9 edges are

    00 --4--> 01
    01 --9--> 01, 01 --14--> 11
    10 --4--> 00, 10 --9--> 10
    11 --14--> 10.

The pair of emitted labels (0,9) has cut relation

    00 -> 01
    01 -> 00 or 10
    11 -> 10
    10 -> none.

A physical F predecessor with true output center digit9 has old center e=4 and terminal cut10, or e=9 and terminal11: solve (2e+a)%10=9 and (2e+a)/10=b with e<=9 and binary a,b.

Terminal11 requires the last zero-label edge to start11. No (0,9) pair can end11, so for u>=1 this is impossible. Thus the old true center is necessarily4, terminal10. The final zero edge to terminal10 must start01, with raw10. In the preceding u pairs, the sole recurring cuts are 00 and01, alternating. A branch to10 cannot consume a subsequent zero or serve as the required final cut01. Therefore the required input cut for the full suffix is (0,eps), where eps=1 for even u, 0 for odd u. Moreover its unique source raw pairs are (0,4) on 00->01 and (10,4) on 01->00, followed by raw10. This is a genuine all-u induction; no rank grid.

At the first physical F cell, initial cut00 and target v=10+i force source x=floor((10+i)/2) and next cut (0,i mod2). At the next cell, its outgoing low carry is0 and its inward high bit is eps. Thus x'= (j-eps)/2 if the old high-out bit is0. If i odd, the old high-out bit is1; this forces x'=9 and eps=1, which emits j=9, outside the allowed range. If i even, high-out0 forces j=2x'+eps. Hence exactly

    i even and j mod2 = eps

is necessary and sufficient for a physical same-fold predecessor.

For the surviving case, the source raw row is uniquely determined:

    [(10+i)/2,(j-eps)/2] ++ alternating raw pairs (0,4)/(10,4) ++ [10],
    with the first raw pair selected by cut (0,eps), true center digit4.

Every local carry and the true odd terminal meets. A canonical positive literal realization is obtained by high digit min(9,q), low digit max(0,q-9), and the center4. Its head is one of 6,7,8 with units0, hence is nonpalindromic. Its original F output has exactly N's fold and center and is nonpalindromic: the actual F has a nonzero carry at the final raw10, and a flat output with a carry cannot be palindromic. The subsequent G,F output is exactly the previously proved Y=(i+2)kj 9^(2r) (j+1)k(i+1), k=i+j-9; all intervening rows safe. This yields an additional genuine F ancestry, not a cycle.

## Consequence for contact renewal

For u>=1 no new replacement packet can occur as a positive-time state inside an already-positive centered-nine epoch: the only possible physical predecessor has odd center4, i.e. zero centered-nine stock. In particular it cannot be the final shrinking positive-stock state of the old epoch.

Also the unique-fold F predecessor P (head6/7/8, true center4) cannot itself be the old first-contact state: an odd first contact is the flat overshoot with center8. More strongly P cannot be one clock **after** an old first contact:

* If the contact-to-P clock is F, its source is odd, hence overshoot center8. Its new center is6 or7, not4.
* If it is G, its source is even. A flat exact contact has inner raw17, which emits center8 under G (actual inner binary cut11). A growing exact contact starts1, so its outer raw sum is <=10. If it grows again its old raw head is9 or10, and its new outer raw head is10 or1, not6/7/8.

Thus N cannot occur at or in the first two clocks after the old first contact. The alternative birth Y via this particular packet cannot occur through that bridge before **five clocks after old contact**. For odd i or wrong j parity the long packet has no positive antecedent at all, so cannot be reached at positive time before or after any contact. This is independent of old stock depth and cap width, but does not exclude longer stock-free bridges for the surviving even-i/parity cases, the separate r=1 case, other birth packets, or all-time existence.

## Exact verification

`AlternativeBirthPredecessor.lean` is local arithmetic / finite carry relation with an arbitrary-u `Pump` induction and full head/terminal classification. Exact source blob `1f056b74f28c26a3045e2ae53bb931d4db15c6df`; independent strict Lean 4.19.0 (-t 0, warnings as errors) PASS14 and official `lean4checker` replay exit0 on the exact source (Git blob hash equality verified before file compilation), standard axioms only. No `sorry`, `admit` or `native_decide`. Original-digit adapter, contact-delay proof and finite literal check are separate paper/executable arguments, not additional formal original orbit theorems.

`phase-predecessor-audit.js`: four selected exact literal representatives for u=1,2,11,12, both parity classes and actual F,G,F chronology. All 12 literal steps and 16 rows safe; full fold/center and Y exact. No seed or horizon enlargement inferred as proof. The actual multi-clock return from an old cap contact remains unknown.
