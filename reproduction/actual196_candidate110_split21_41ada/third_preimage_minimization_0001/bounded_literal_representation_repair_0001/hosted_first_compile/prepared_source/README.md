# Third bounded literal representation repair

This uncompiled source replaces the second 600-second timeout. Both earlier compiler logs were empty; no source-local timeout cause is asserted.

Five large literals become 300 named leaves and 295 balanced named joins. Transition leaves contain at most 64 rows; scalar leaves at most 256 entries. The public arrays retain the same ordered values. Generic lookup preservation connects the tree read operation to Array.getD, including fallback behavior.

The existing 31 finite block bodies and balanced assembly remain exact. Five private lookup equalities transfer the fast certificate to the unchanged public transition_mask_certificate statement. The existing run induction and quotient_language_eq proof are unchanged.

Static checks preserve 14 public signatures, nine other public definition bodies, both theorem statements, all literal entries and exact inverse source recovery. Five declaration-prefix selector failures are preserved and resolved without changing source. No finite predicate, compiler, original, observer or decoder ran during preparation.

Limits remain 600/600/60 seconds, 8 GiB, one thread, stack 262144 KiB and fatal warnings. Independent source/API review and a new Root-owned strict compile, same-object kernel replay and fresh audit remain required. No speedup, physical bridge, invariant witness or P196 resolution is claimed.
