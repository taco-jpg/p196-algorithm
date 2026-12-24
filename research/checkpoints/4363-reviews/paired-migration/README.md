# Exact W23/T240 preserved-frontier review

PASS: all 16,800 original constraints and original variable/geometry/incidence prefixes remain unchanged; exactly 240 checked binary pair tables are added. The pair code is 19 * penultimate + third, applied to actual X[t][20], X[t][21]. All 240 independent rows and the actual 239 -> 0 edge remain literal.

Lean foundation: W20ScalarT240.caps_third_domains, canonical source and checked table e19e8d9ca063995ae0c825d13ebc068b53118975, run 51531231067. The JSON is value-for-value compared with the Lean exporter. No new mathematical theorem is claimed here.

The exact old cursor is 126d1af27b0a0df49976840e290d69d65f539442, research/checkpoints/4363-w20-t240/joined-frontier.json, SHA256 47cded9c2afcc042438ee60de12f909562c9c59efe8ade25675671ff04ded51d. The initial migration is df95d6dd0240bc020bf46dbf48c65e818fb34e79. review.json also binds the later guard-only repair by exact source hash; its immutable owner commit is f0cf24c8def868f2f17999772cb7e31596bdce2b, independently matched by both engine and cursor Git blob IDs. The repair only pins the original fixture and clears/scopes the inherited old-reference flag.

Every one of the 20 frames retains its variable, full value order, next-alternative index and active parent choice. All 28,096 masks in every frame are nonempty subsets of the old masks. Counts remain 52,425 decisions and 47,464 contradictions. The root removes 380 values in 220 variables; the deepest frame removes 323 in 187. The independent decoder does not call the producer's unpack routine. No propagation, search, or compiler was run.

Reproduce with:

```sh
node audit-paired-migration.js /path/to/original-126d-frontier.json /path/to/producer-root review.json [exact-owner-commit]
```

Original input bytes are authenticated. The current retired local pointer can reconstruct them only by restoring status UNKNOWN and deleting active_successor; the resulting full SHA256 must match the original above.

completed-prefixes.json records the exact 34 completed prefix regions. For an ancestor frame, indices below next-1 are completed and next-1 is the active child; at the last frame, indices below next are completed. A prospective SAT encoder must start from rootDomains, not the deepest frame. Block each completed prefix by negating its conjunction of original variable equalities. Check equality membership in rootDomains before encoding a variable-width bit vector: an excluded old value makes the prefix impossible already, and must not be truncated into an allowed low-bit alias. All 34 current prefixes are root-domain possible.

Existing arithmetic and finite-relation sources are separately preserved at 047f3be3f05ba1b7ac1a3da9c4b441bdad446b2b, research/checkpoints/4363-sat-encoder-reuse/. This checkpoint contains no new encoder or solver execution. The engine/CNF translation has no claimed Lean equivalence proof; a candidate still requires original physical validation and concrete Lean return verification. This review proves no cap existence, exclusion, or P196 verdict.
