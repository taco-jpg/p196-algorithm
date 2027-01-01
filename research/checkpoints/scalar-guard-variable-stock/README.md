# Repaired actual high guard and variable scalar stock

Odd folded source q=[13,2,7]·4^k·[7,2], true center2, k≥4. Exact full physical macro:

- G → [4,6,9,11]·8^(k−1)·[11,9,4], even.
- F → [8,13,9,2,17]·16^(k−3)·[17,2,9,9], even.
- F → [17,6,9,6,15]·14^(k−3)·[15,5,18,18], even.

All four rows have genuine safety including the high guard13 at the intermediate flat row. The two finite outer/terminal caps and scalar stock are not an artificial body cut.

## Exact autonomous symbolic trace

Source blob `4736458f59d3c0b6942568df5b53be94fe08f0da`. Run from this directory:

`python3 scalar_guard_contact.py ../anti-overlap-parity-alias/parity_alias.py`

Provider exact blob `283dbe6a205a32a63682e514cb88746206ac6c91`, original physical folded step with full low/high/pending port. One scalar-stock self-loop insertion checked at each phase, true terminal and actual clock, literal integer trajectory independently verified. No width or phase grid.

Controller independent exact source/provider SHA verification and Python exit0: fixed128-clock cap reached, delta −85 scalar cells, minimum k94, 129 literal states safe. No full normalized repeat and no left-only (actual exterior cap, scalar value) repeat in this span. Status UNKNOWN beyond fixed horizon, not exclusion of later variable-time contact or other guards. No horizon expansion or positive recurrence.

## Related mass obstruction

The earlier period5 high-guard body has tile charge20≡2 mod9, preserved as a unit under each ordinary F/G ring phase (doubles modulo9). Any exact same-cap/body/center/phase recurrence adding d full tiles for arbitrary N forces 2^T≡1 mod9 by comparing N and N+1, then d≡0 mod9. Thus T≡0 mod6 and at least 45 additional folded pairs (90 decimal digits) are needed. Corrected growth bound: define p(q0) for q0=1..18 by [0,0,0,1,0,1,1,1,2,1,1,1,2,1,2,2,2,3]. Each actual head edge satisfies 2g−1≤p(q0)−p(q0′), hence a closed head macro has at most T/2 growths. Therefore T≥180, still excluding the 128-clock P5 scout. (The earlier 299 bound using n+rev(n)≤2n was erroneous and is retracted.) The proposed 128-clock P5 scout was deliberately skipped as incapable of proving its objective; exact draft source 35b5a6f89fae7e9d7f29e41e861373d66d578e8b not run.

For the one scalar stock, the corresponding minimum is nine added folded pairs (18 decimal digits) and T≥36 for same center parity; this justified the single scoped trace above. A left-only scalar cap repeat with genuine safe pure center could instead permit odd growth count9 and T≥18 first, then repeat twice for parity. Neither occurred through checked age128.

No all-time finite Lychrel seed established.
