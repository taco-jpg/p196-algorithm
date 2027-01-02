# Rootlessness of the exact orientation-relay source after four clocks

**Scope:** No actual antecedent of depth≥4 exists for the raw source of the orientation→amplitude GGF relay in [README.md](README.md), when its first orientation1 stock has at least two periods. This is a stronger obstruction to returning to that exact source than any fixed contact scan, not an obstruction to alternative guard or same-future alias languages. No Lychrel claim.

The target begins

    [9] (14,4,9)^u [14,16,9] ... , true odd c18, u>=2.

If the target had a preceding flat clock F, its first raw9 forces previous first raw4 (with inward high1). A second preceding F forces raw2; a third forces raw1, which cannot be an F output from a positive leading raw. Thus any actual history of length≥4 must have its last preceding G followed by h=0,1,2,3 genuine F.

For h=0 use the canonical G shadow recurrence z' = tau(y-z), starting z=0, tau swapping -1/10 and otherwise identity, allowable symbols -1..10. Guard9 leaves cut z=9. Each (14,4,9) toggles z9↔10, with triple outputs either [5,10,10] or [4,0,9]. At the following switch (14,16,9) the first output must be5 or4, so the second difference 16−5=11 or 16−4=12 is outside the range. Therefore no actual preceding G.

For h=1,2,3 use the exact multilayer prefix carry relation. At each layer t of the fixed macro G F^h, a cut stores low/high carries l_t,H_t; for the first G it also stores the previous high output digit d. Initial cut has all low0, H0=1, all other high0, d=1. For any raw q∈0..18 and next high H', the only physical local step is

    l'=[q+l>=10], H=[q+H'>=10],
    a=(q+l) mod10, b=(q+H') mod10,
    y=a+d for G, with delay d'=b; y=a+b for F.

Given a target symbol y in the last layer, enumerate these finitely many exact possibilities backward through the h F layers, then through G, to produce the next complete cut. This is an exact necessary prefix relation, omitting true terminal and nonpal constraints (so it may admit extra, not exclude real ancestors). Feed only the seven target symbols [9,14,4,9,14,4,9]. Exhaustive cut counts per symbol are:

    h1: 2,0,0,0,0,0,0
    h2: 2,4,4,1,2,0,0
    h3: 2,4,4,8,5,0,0.

Companion [orientation-source-rootlessness.js](orientation-source-rootlessness.js), immutable blob `c52166b0a9349bf2c5c7ae0a7235e817790f2f4b`, verifies these counts without any cap. In every case the necessary prefix relation is dead before completing two outer periods, independent of remaining stock widths, terminal choices, or source safety. Thus no history of four or more true clocks may arrive at the exact orientation source. Recursive renewal through a different alias is not excluded; literal return to this raw language is impossible.
