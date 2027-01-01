# Genuine cross-clock nonuniform aliases, but universal antecedent gate

**Scope:** The first true G image of our heterogeneous orientation source has actual alternative F sources of one greater width, with independently pumpable nonuniform stocks. Nevertheless every such F alias is rootless after three clocks, and the true G source is unique and rootless after four. This rules out sufficiently mature returns to this particular folded target language, not other heterogeneous contacts or longer distinct time-skew targets. No Lychrel/Lean claim.

The [orientation→amplitude source and relay](README.md) begin at

    X: [9](14,4,9)^u [14,16,9](2,16,9)^(v-1)[2,4,9](14,4,9)^(w-1), c18

for u,v,w>=4. Its true first G has even folded image

    Y: [10](4,9,14)^u [4,12,6](12,9,6)^(v-1)[12,6,14](4,9,14)^(w-1)[8].

An explicit different actual even F source for the same folded Y is

    Q: [5,2,4,17](1,9,17)^(u-1)[1,16,2](16,9,2)^(v-1)
       [16,2,17](1,9,17)^(w-2)[1,14,16,13], cNone.

It has exactly one more decimal digit than X (same width as Y). Its head5 forces F and guarantees the initial integer nonpal. Both actual successors are nonpalindromic because Y has odd raw9. Their folded successors agree with true even center, though literal first successors need not coincide; hence the two original seeds have the same actual second output.

The exact four-port F relation gives independent loops: head/first A block input00→10, outer (1,9,17) loop10, switch [1,16,2]→01, middle (16,9,2) loop01, switch [16,2,17]→10, right loop10, A exit [1,14,16]→11, final13→11 (true even terminal). Here pairs are (low inward, high outward). This proves the all-parameter alias through physical folded transitions, not just sample agreement. Further A inverse arcs give arbitrary nonuniform choices (e.g. 10→11→01→00→10); the following obstruction applies to all of them.

## Universal antecedent gate for all immediate aliases

Any genuine F predecessor of Y begins [5,2,4,17]: its first cut is00, head target10 gives uniquely5→00, and the first target A=(4,9,14) then uniquely emits [2,4,17]→10. This follows by the exact F local relation with low/high cut l,H and next high H': require l'=[q+l>=10], H=[q+H'>=10], emitted y=(q+l)mod10+(q+H')mod10. No center constraint is needed for this forced prefix.

For any actual row with head5, a last F forces predecessor head2, two Fs back forces head1, and a third preceding F cannot produce head1. If an actual history has >=3 clocks, there must be a previous G followed by h=0,1,2 F. Direct G into [5,2,...] is impossible: its canonical shadow z starts5 then difference2-5=-3 is outside allowable [-1,10]. For h1/h2 the exact inverse stack (same physical relation as [orientation-source rootlessness](orientation-source-rootlessness.md)) has cut counts along prefix [5,2,4,17]

    h1: 2,2,0,0
    h2: 2,4,4,0.

Thus ALL F aliases of Y are rootless after >=3 clocks, independent of their later raw symbols and true center.

The G alternative cannot escape by a different raw alias: Y uniquely fixes its canonical G shadow (z'=tau(y-z), starting z=0); in the original X every q9, including head9 and last9, is genuinely Opp, so its shadow extremum fixes that raw9 and the categories of its strict neighbors. Every strict cell is adjacent to such a q9, so all its alias categories are forced as well. True odd center is also fixed: the right opposed last9 has high carry1, low carry0 and last high digit0, the extra target pair8 forces c mod10=8 and high carry1, hence c18. Therefore the G predecessor is exactly X as a folded row, already [rootless after >=4 clocks](orientation-source-rootlessness.md).

Consequently Y cannot occur after >=5 genuine clocks of any positive orbit: its immediately preceding F source would then have depth>=4, or its unique preceding G source depth>=4, both impossible. This is a scoped all-width no-go for returning to Y or directly sharing its same G/F folded future; longer time-skew contacts to other targets remain open.

[Exact checker](cross-clock-alias-rootlessness.js), blob `87217193c311faddb9b013897b37b9d1e65689dd), verified the independent physical loops, true terminal, ordinary BigInt safety and literal second-output equality, uniqueness of the F alias head, and both necessary old-G prefix deaths. All assertions passed; no width grid or wider h.
