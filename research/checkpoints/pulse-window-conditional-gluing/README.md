# Exact pulse-window gluing (conditional on head renewal)

Source packet 81671797d39db62e4a9d0a5c08fd79082e4e6fe9 contains the true AB12 pulse local checker, original columns and clock, scalar-port windows, all twelve unequal emitted digit witnesses and conditional finite-head gluing argument.

Independent root replay of the packet's pure JavaScript checker returned exactly its stored result: 360 local arithmetic transitions, including margins and the drift-two temporal wrap; full-window lengths 21,21,21,22,22,22,24,21,21,21,23,19, each phase has an unequal digit pair. Max window length 24 gives disjoint scalar-port concatenation with shared equal cuts at spacing 24 or larger. A true recurrent finite head with compatible scalar boundaries and no overlap with earlier pulses, plus widths and terminal conditions specified in the packet, would yield a genuine infinite nonpalindromic decimal trajectory. 

No such recurrent head has been found. This is a conditional gluing route, **not** an existence proof, and is not yet a Lean kernel theorem. Independent replay confirms the exact local checker output, not the unverified premise of head renewal.
