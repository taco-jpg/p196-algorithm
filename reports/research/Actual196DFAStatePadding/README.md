# Language-preserving DFA padding

Status: canonical compilation, complete source-bound kernel checking, and all ten owned endpoint axiom audits passed. The exact-size refutation premises remain explicit. P196 remains unresolved.

The original folded DFA can be enlarged from N counted states to K counted states whenever N ≤ K. The initial state stays zero; each existing transition 和 final flag is retained. Every added state is a rejecting self-loop state. The accepted language is preserved for every full Word, including arbitrary Nat pair symbols 和 every optional center.

The original Closed, Safe 和 actual196 seed-acceptance predicates transfer through this full-language equivalence. The state-bound corollaries require an explicit refutation at the exact target size. In particular, twenty_three_of_no_dfa22 retains a proof excluding every original 22-state invariant as a hypothesis. This packet does not assert that hypothesis or resolve P196.

The ten exported endpoints cover run/acceptance preservation, original closure/safety, the behavior of added states, existence of an equivalent padded machine, 和 the conditional size consequences. The existing finite-prefix Core supplies the original definitions; no transition model or finite distinction is redefined.

The canonical changed-source gate requires one exact source build, complete official kernel checking 和 ten endpoint axiom audits, with the unchanged verifier 和 repository audits. Source review alone is not Lean verification.
