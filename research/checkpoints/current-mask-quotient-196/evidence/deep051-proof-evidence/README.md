# Round051: a 28-transition universal obstruction

`P196.FoldedDFAMonitor.CurrentMaskDeep051` proves that no folded DFA satisfying
these 28 original transition equalities can simultaneously accept the decimal
196 seed, preserve acceptance under the actual physical update, and satisfy
the original safety condition. Every other transition and every terminal bit
remain arbitrary. Thus changing the terminal masks alone cannot repair this
candidate.

The result is a new learned-table exclusion, not a proof or disproof of P196.
It directly reuses the established `CurrentMaskRefutationsSparse` trace
theorems and the accepted `AdjacentCounts.Orbit95.to95_check` positive chain.
Neither accepted dependency was recompiled or independently reproved.

## Exact obstruction

The actual time-68 word is `mlpmkmkgmiciomoqI`. Its 16 transition letters and
the 12 letters of `kodeolkfkqolI` reach the same original state 150361. Both
words have center slot 8, meaning center coefficient 14. The two paths contain
28 distinct transition constraints. Their exact original states are stored
in `sparse_constraints.json`, and their containing original rows are stored
in `selected_original_rows.json`.

The actual word must be accepted in every proposed invariant. The substituted
word must be rejected: its 19 physical folded transitions reach
`eehbdjjbigigcegaA`, which satisfies the accepted forbidden-pattern predicate.
Consequently, the two prefixes must reach different DFA states. The listed
transition equations instead force their states to coincide, yielding a
contradiction independent of all terminal choices.

All Lean endpoints are in `CurrentMaskRefutations.Deep051`:

* `actual_index_checked`: identifies the positive word at index 67 of the
  existing time-1-through-95 list, hence actual time 68.
* `sparse_checks`: checks both paths, their equal endpoints, and valid labels.
* `bad_chain_checked`: checks the complete new negative physical chain.
* `required_distinction`: every valid candidate must separate these prefixes.
* `no_completion`: excludes every DFA completion of the 28 cells.
* `no_passing_boolean_certificate`: the original Boolean checker cannot pass
  for any such completion, regardless of terminal bits or supplied monitor
  and Horn-relation witnesses.

## Verification

Lean 4.19.0 compiled the module in 6.73 seconds. The official `lean4checker`
replayed the identical object in 6.08 seconds. A fresh imported type-and-axiom
audit of all six endpoints passed in 1.03 seconds. Only `propext` and
`Quot.sound` appear where needed; the new physical-chain check has no axioms.

Source SHA256:
`632b3fc7a2fde6aa22908407871b66aee8cb7c1173780b8b5bbe4091efa5a227`.

Object SHA256:
`a590125cc9b167f809f91f4ba9b771918d5c6bc9661da1a8a3f1b6cb09ef3681`.

`PROOF_RECEIPT.json` records the actual commands, source and object hashes,
timings, axiom audit, and dependency manifest. The original logs and source
snapshot are retained. This module passed on its first compilation attempt.
The compressed accepted-object delivery is optional; its hashes are in the
receipt.

## Native provenance and scope

The witness was discovered by the learner's exact-length accepted-word
sampler, after the prior breadth-first product search had stopped at
20,000,003 visited states without a witness. The source current matrix has
171,977 states and SHA256
`6fc4630fd44c76b4243cc9bf78a631ace32328faed3fc213bda5cae2ca67348a`.
`generate.py` independently checks the supplied paths and all 28 cells against
that original matrix before emitting literal Lean data. No native parser,
search, hash, or sampler result is used as an axiom.

The theorem states the sparse constraints explicitly rather than defining
every cell of the large native matrix. The full-matrix provenance is external
and separately documented. The universal Lean result remains valid for any
transition table meeting those explicit constraints.

`probe.replay.json` retains the independent ordinary-decimal evidence: a
representative reaches a palindrome after 20 additions. The formal exclusion
uses the checked 19-step folded chain to the accepted forbidden pattern.

A proposed priority traversal was abandoned before execution when this
decisive witness arrived. The reviewed compact traversal prunes input states
that cannot reach any current accepting mask and otherwise uses breadth-first
order. The proposed alternative would retain its exact product keys and
transition semantics while prioritizing reverse distance to an input
accepting state. No performance, completeness, or correctness result for that
unimplemented priority policy is claimed, and no additional search of the
now-excluded round051 matrix was run.
