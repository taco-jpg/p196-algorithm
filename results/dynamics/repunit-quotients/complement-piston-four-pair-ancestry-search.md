# AgentX07FourPairContinuation

**COMPUTED · base 10 · four outer signed digit pairs.** Complete relaxed ancestry graph: 123,462 states, 246,924 labelled edges, 47,980 survivors in one SCC; maximum finite ancestry depth 20.

- Safe necessary filter: at least 21 preceding scalar guarded transitions, every represented quotient width at least eight. Surviving graph paths need not have compatible full decimal realizations.
- Independent column arithmetic, repeated-image pruning, bidirectional reachability, and all 246,924 target/growth comparisons with the existing X07 inverse test agree.
- **UNDECIDED:** no new decimal witness, repeatable return, or Lean proof. The report publishes bounded synthesis outcomes at the user's request; timeouts remain undecided, and the five-step SAT landing was existing work.
- Reproduce: `python3 calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/prefix_core.py`, then `python3 calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/prefix_audit.py`.

[Report and exact scopes](../../../reports/dynamics/repunit-quotients/complement-piston-four-pair-ancestry-search.md) · [Code and compact data](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis) · [Search predicates](../../../calculation/new_structures/dynamics/repunit-quotients/four-pair-renewal-synthesis/renewal_synthesis/attempt_manifest.json)
