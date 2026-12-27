# Fixed-cycle ports for the sixteenth-row entry search

The existing32-column fifteen-row cycle has four possible post-boundary nongrowing carry states at each phase. This new bounded calculation uses the already saved row0 transition table and the prior two explicit self-loop lifts. It does not re-enumerate the completed fifteen-row graph.

All128 phase/carry vertices can reach one of the original64 rotated productive loop ports. There are132 directed edges. The maximum connecting path is32 columns: depth0 has64 vertices, and every depth1 through32 has two. All1056 connecting edges across the128 explicit routes are retained as indices into the complete132-edge table. Expansion reconstructs the complete16-row inputs and states from the pinned15-row cycle. Independent arithmetic/continuity checks total1576, with zero failures; these are computational checks, not Lean acceptance.

This permits the later search to start backwards from all128 ports. A returned witness must append the saved prelude, the remaining rotation of its selected old self-loop, and its original12-column centre suffix. The continuation length explicitly includes the prelude. Entry into any port is still unresolved. The fixed old prefix remains impossible for a sixteenth row.

The saved even/odd filter is not merely an eventual periodic approximation: the existing9f39657 completion certificate records that both final frontiers exchange under forward image and contain all50 initial states in their union. That union is therefore exactly the complete reachable15 set. The existing closure is reused, not recalculated.

`drafts/search_sixteenth_entry_packed_v2.js` is incomplete integration code. It changes the schema/root identity and preserves prelude length, but the independently found saved-FOUND resumption bug must be patched from repo_survey's frozen repair before large execution. No large graph was loaded or advanced. Lean source for the original one-row semantics is being authored separately and remains pending. P196 and actual196 entry remain unresolved.
