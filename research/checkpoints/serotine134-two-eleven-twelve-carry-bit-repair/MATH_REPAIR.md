# Reflected carry normalization

The measured failure lies entirely inside the private proof of `actual_two_eleven_twelve_impossible`. The actual predecessor, its canonical clock, width, all-column join and every caller remain unchanged.

Write `x = columnSum p L 1`, `h = carry (columnSum p L) (L-1)` and `c = carry (columnSum p L) (L-2)`. The existing hypotheses give `x <= 18`, `h <= 1`, `c <= 1`, `h = (x+c)/10`, and `11 = (x+1)%10 + (11+h)%10`. The repair first rules out `h = 0`: the emission equation would require `(x+1)%10 = 10`, contradicting `Nat.mod_lt`. The binary bound then yields `h = 1`. Rewriting that exact value in both correlated equations gives `1 = (x+c)/10` and `11 = (x+1)%10 + 2`. These imply `x >= 9`; together with `x <= 18`, the remainder equation forces `x = 18`. The existing actual eleven-eighteen obstruction is then called on the same canonical predecessor.

Only one local proof block is replaced. The exact inverse recovers all 66,664 baseline bytes. All 33 declaration headers, 32 other complete declarations, both public proof bodies, imports, options, axiom-print commands and the complete audit are literal. The public raw types remain 2,664 and 19,408 bytes with nine callers each.

The 70 author checks verify structure, immutable bindings and exact transformations. They do not compile Lean or certify a new native result. No scalar census, accepted proof replay, original terminal, parser, archive, object payload, workflow or ref operation is performed. Independent review remains Root-owned.
