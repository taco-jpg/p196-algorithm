# Global signed packet-contact stock ledger

2027-01-02. Exact one-clock multi-contact calculus, not a recursive orbit. Uses the original full decimal raw word and actual growing or flat width. Related prior work: normalized-extreme-wall-erosion-20270101 gives sharp isolated-wall depletion; multistock-coalescent-rank-transfer-20270101/alternating-stock-compression gives specific multistock unequal-age aliases; opp9-neutral-gf-tile-renewal-20270101 classifies all-period neutral bodies (stronger than our earlier local pure-run observations); opp9-center-switch-20270102/contact-rebirth.md gives the selected actual one-cell birth/recontact. Neither a pure-run periodic classification nor a new finite cap trace is claimed here. The distinct extension is simultaneous arbitrary contacts at a fixed physical step, exact two-direction signed transfer and global raw-zero accounting with shared strict reset sites and changed reflection.

## Physical packet law

Use the full raw symmetric word q in least-significant-first order, not a cyclic period or an independently prescribed folded row. Partition the word into nonempty packets P_0,...,P_m, each containing at least one strict coefficient (not9), beginning and ending with positive coefficients, separated by positive zero intervals L_i. Fix a reflected set of separators to remove entirely. The remaining full word is symmetric, and must be a legal physical source (positive exterior raw, true odd center even if present). This is automatic for legal symmetric deletions of whole zero gaps unless the whole source vanishes; we explicitly keep the admissibility premise. The new true width is the old width minus the number of removed full raw columns. A symmetric zero interval at the center may itself be removed. No extra artificial center padding is supplied.

Let D(P) be the actual padded emitted digits of P with incoming carry0. Let rho(P) be its outgoing bit:0 if its last strict coefficient is <=8;1 if >=10. Let lambda(P) be the corresponding category of its first strict coefficient. The binary carry property implies rho(P) is independent of the initial carry; likewise lambda for descending propagation. Every retained nonempty zero separator resets the outgoing bit, and its low emitted digit sequence is rho(previous packet), then zeros. On removal of a separator, the actual incoming bit to the following P is rho(previous), instead of0. The initial inlet remains the real0. At the end of the whole word, the actual final carry g=rho(P_m) is unchanged by all contact choices.

If incoming carry changes0->1 on P, its emitted digits change by -9 at each leading consecutive9, then +1 at the first strict coefficient, with no later change. This follows at each9 because 9+0 emits9 and carry0 whereas 9+1 emits0 and carry1; a strict coefficient synchronizes both carries, and its digit increments1. This signed packet has evaluation1 in base10: -9(1+10+...+10^(k-1))+10^k=1, so the padded block's numeric output is D(P)+1, with identical final carry and no further adjustment. Descending propagation gives its reflected counterpart, at each trailing9 and its strict reset. Since every P has a strict coefficient, these two runs are disjoint, though their first/last strict reset may be the **same** site. Distinct contact effects add at the emitted digit level; they are not independent freely chosen bits. A packet consisting wholly of nines needs explicit propagation through neighboring contacts and is excluded from this formula.

The actual short emitted digit word is precisely the old output digits with the deleted gap columns removed, plus these signed corrections on retained packet columns. Append the same literal leading1 iff g=1. Thus the full new true output width and center are exact. This is an identity of ordinary reverse-and-add, not fixed-width reversal or a merely formal transfer vector. The new raw word is the sum of those actual digits and their reflection at that new true width.

In particular direct same-next stock relocation within this fixed packet skeleton cannot connect different total widths (the common g makes the next widths unequal); if total widths agree, the existing equal-width same-next rigidity forces identical full raw words. Thus only a genuine multi-clock packet-species-changing macro, or unequal skeleton, could use stock transfer for an unbounded component. This does not exclude such macros.

## Exact flat raw-zero ledger

Count zero coefficients on the **full** symmetric raw word after normalization and reflection: a noncentral folded zero counts twice; a genuine middle zero counts once. Compare the long reference with all gaps positive to its contacted version. Both have the same actual flag F or G by the packet law.

In a flat clock, removal of symmetric raw gap columns commutes with reflection when the emitted digits are deleted at exactly those columns, *before* the contact correction. Each removed reference gap length L has zero-count L-c-d for L>=2, where c=rho(left packet), d=lambda(right packet); the two edge emissions are at distinct sites. If L=1, the two emissions fall at one site, so the count is 1-max(c,d). All retained gaps have exactly unchanged emitted digits and raw-zero count (outgoing bits independent of inlet).

At each affected packet:
* The leading run of k consecutive nines receives -9 in the ascending emitted digits iff the previous contact gives inlet1. At every such site the descending emitted digit is constant0 iff the first strict reset of P is high, otherwise9. It was an opposite (9,0) emitted pair in the former case, and becomes (0,0). Thus this contact births exactly k raw zero coefficients in that run iff its inlet is1 and its first strict reset is high. In the latter case no raw zero is born. The trailing directional statement is identical.
* These leading and trailing runs are disjoint, since P contains a strict coefficient.
* At the first or last strict reset with a contact, the affected emitted digit increases by1. It cannot birth a zero coefficient. It destroys an old raw zero iff that old coefficient was zero and at least one correction hits the site. If both contacts hit the same strict reset, count just **one** lost raw zero (the coefficient may rise by2).

Therefore exactly

    Z_short(F) = Z_long(F)
        - sum(deleted gaps' own old zero counts)
        + sum(contacted leading/trailing nine lengths with high reset)
        - number(distinct positively hit reset sites that were old raw zero).

The sums are over the full physical tape, with both reflected sides included, not a guessed factor2 at a possibly odd center. It gives simultaneous transfer even when several gaps are deleted and both neighboring contacts hit the same packet. In particular it proves the exact source of nonlocal new zero stock: a suitable contacted leading Opp9 stock can become matched11, and yield an entire zero block of its arbitrary input length in one F. That source reservoir is the preexisting leading nine run; the ledger does not replenish it.

## True growing reflection and the multi-contact G ledger

For G the low emission at old index i pairs with the descending emission from old index i−1; at the genuine outer boundary the added leading1 supplies the partner. For a deleted gap of reference length L>=1 between old positive edge coefficients x,y, the long reference G contains the two positive boundary outputs c+x%10 and y%10+d, with L−1 zero coefficients between them. (For x=10 the first is positive due to c=1; similarly y=10; every other positive edge has nonzero residue.) Delete exactly that gap's original emitted digit columns, on both reflected sides, but do **not** yet add the contact correction. Refold this deletion baseline at the short actual output's width. The two reference boundary coefficients are replaced by the single baseline seam x%10+y%10. This is zero iff x=y=10. All unaffected interior packet pairings stay unchanged because the one-column delay within each packet is retained; only its first site may have a new previous packet. These replacement sites are distinct for different deleted gaps since intervening packets are nonempty. A symmetric central deletion is included just once in the full indexing. Thus exactly

    Z_base(G) = Z_long(G) - sum(L_i-1 over deleted gaps)
                            + count(deleted seams x=y=10).

This formula is for the deletion baseline, not the actual contact output (the two can differ). Let N be the actual short output width, including leading 1. Let z_i be its baseline digit-zero indicator. Let epsilon_i be the change in that indicator under the **actual** signed contact correction: +1 at a 9->0 emission, -1 at a 0->1 strict reset emission, otherwise0. At the appended leading1 epsilon=0. A raw coefficient at i is zero exactly when both actual partner digits are zero. Put j=N-1-i, using the true shorter reflection, and expand:

    Z_short(G)-Z_base(G)
      = sum_(0<=i<N) [ z_i epsilon_j + z_j epsilon_i + epsilon_i epsilon_j ].

The mixed term accounts precisely for overlapping corrections from both sides; omitting it double-counts or miscounts simultaneous birth/destruction. The same indicator identity also gives the F result using the flat deletion baseline above. It is exact for all admissible widths, including a symmetric middle gap removed and the new genuine center. This provides an explicit signed multi-site conservation law on zero stock without a fixed global period or constant-length packet trajectory.

## Verification and bottleneck

MultiContactLedger.lean is a local arithmetic/count-expansion module (independent strict/kernel replay pending). The physical adapter and its finite sum over full raw coordinates are the paper proof. The checker uses fixed constructed packet words with two or more simultaneous contacts, both genuine flags, both types of central geometry, verifies actual canonical integer realization and the signed normalized digit law, independently checks the separated and contacted raw zero counts including the baseline G seam count and mixed term, and checks the explicit distinct-site F count. It is not a horizon search. Exact source scope is only this single physical transition for arbitrary packets with strict resets. The example rows are arithmetic controls, not a proposed new orbit.

The useful constructive implication is that guard lengths can move across multiple contact sites only by spending actual leading/trailing neutral-run reserves or through the exact growth seam terms, and the shared reset/mixed indicator terms must match the desired whole-word successor. The old pure p3 cyclic body classification rules out using neutral bulk alone to implement arbitrary calendar replenishment. No nonneutral packet-species return simultaneously satisfying the actual head and center has been obtained here; a genuine self-covering family remains missing. No all-time safety or Lychrel existence claim.
