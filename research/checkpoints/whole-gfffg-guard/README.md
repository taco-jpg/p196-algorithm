# Whole GFFFG guarded recurrence

This checkpoint is a **finite, exact physical relay**, not an infinite-orbit certificate.

Let `R_n` denote padded decimal reversal of width `n` and `P=10^n`. Write the actual number as the digits `1 | complement(W) | 9`, where the normalized padded word is `W=9 | 5 | K | 3 | 6`, and `K` has exactly `n` digits. The endpoint and carry conditions for a five-clock return `GFFFG` yield the inner macro

```
L  = 8P + K + R_n(K)
L2 = L  + R_(n+1)(L)  + 1 - 10P
L3 = L2 + R_(n+1)(L2) + 1
L4 = L3 + R_(n+1)(L3)     - 10P
K' = 30P + L4 + R_(n+1)(L4).
```

All intermediate `L` words must lie in `[0,10P)`; the returned word has width `n+2`. The formulas follow by peeling two outer digit pairs from the original normalized W recurrence (ordinary G, wrap F, wrap F, no-wrap F, special G). The two possible equal-endpoint intermediate numeral phases are handled by an actual inner mismatched digit pair. One of these mismatches is already forced by the outer relay; the other is checked by the exact transducer and its terminal conditions.

The general recursive type has two leading constants, five unit increments and three wrap flags. Peeling one digit pair produces another type by exact digit carry identities. The source checker includes terminal cases of widths zero and one, an exact paired type product, and original integer reverse-add replay.

Result: padded `K=00693` goes to `3992299`, then `395655549`. The corresponding actual seed is `10499306639`, with exact original 5- and 10-clock checkpoints `1046007700639` and `104604344450639`. All rows through 15 actual clocks are nonpalindromic; the third actual calendar is also GFFFG, but it loses the inner guard and is not a third recurrence.

Restricted constructions: the complete fixed-type viable-pair graph has 5 reachable types and 4 edges, with no productive terminal birth cycle. The one-exterior-pair traveling age wave has 46 child types and 253 head transitions but 0 compatible joint temporal states. Neither result excludes general nonstationary paths or the existence of a decimal Lychrel number.

Replay: `node recursive-type-relay.js`. Exact checker blob `ed0a38534591a73c0b3d107e223b6edde338076a`, independently replayed on 2027-01-01.
