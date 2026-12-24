# Exact native closure factoring

Status: source ready, Lean verification pending.

The packet contains5 Lean sources 和35 audited endpoints. The original condition is preserved for the same DFA 和 original native closure relation. Earlier input-first 和 output-first sources have independent source reviews; the new source-union equivalence, exact canonical collectors 和 finite table are awaiting source review 和 canonical verification.

| Representation | Closure clauses |
| --- | --- |
| Original | `1+1535*N^3+46*N^2` |
| Input-first | `1+968*N^3+975*N^2` |
| Output-first | `1+572*N^3+1139*N^2` |
| Shared source sets | `1+392*N^3+819*N^2` |

The new finite structure has512 target/input/output triples,63 distinct source sets,312 source-set/output applications 和80 target/input groups.43 source sets 和4 routing groups are singletons. The proposed count at35 states is17,810,276 closure clauses. These are computed census values with explicit pending Lean count statements.

`SourceUnionNativeClosure.lean` proves the proposed existential equivalence 和 separately canonicalizes both collectors. `SourceUnionFactorTable.lean` links the finite lists to those predicates 和 supplies the two singleton identities. All source files remain uncompiled in this packet; no new state exclusion or P196 resolution is claimed.

The prior3-source warm-cache attempt51617334263 stopped before Lean because every visible cache was absent. A single reusable exact import recovery bundle is being prepared. No new constructor query has run.
