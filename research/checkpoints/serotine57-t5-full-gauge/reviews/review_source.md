# Independent source review: complete T5 gauge family

Status: STATIC SOURCE/API REVIEW. No Lean compiler, kernel replay, imported
axiom audit, finite search, or graph census was executed by this reviewer.
This record does not establish acceptance of the new declarations.

## Reviewed bytes

- Source.lean.txt SHA256: 6787097b7dd7bc338e5ec76ecc471e723b6f5db0d29557a43fc0527722867c03
- Residue.lean.txt SHA256: 3e75a61a6d104788e494ffc5cb49804daf8ae2828677f1b7b13d49911ce7bbf7
- Existing source inspection: sparse repository HEAD
  5e2c65788a842d3848ce9f3319e04894f2a3d1cb. The parent must retain its
  separately recovered current-source and accepted-object bindings.

## Findings

No mathematical specification blocker was found in these two source files.

1. `Realizes n A` quantifies over arbitrary bounded digit lists. It does not
   identify A with the chosen canonical representative. The complete literal
   signed word is `[1,5] ++ replicate (n+1) 0 ++ [-5,-1]`; its length is
   n+5, and the number of internal zeroes is exactly h-4 for h=n+5.
2. `reference n` is the old five-step low half, after moving one zero between
   the literal prefix and the repeated zero block. Its paired complement is
   the old complete canonical source digit list. Thus the imported generic
   `same_differences_pairword` applies to precisely the intended full fibre.
3. Canonicality is proved from the actual first pair coefficient 10 and
   bounded ordinary digits: a zero most significant digit would make the
   first pair coefficient at most nine. It is not assumed.
4. `realization_factorization` retains the complete integer
   `(10^(n+5)-1)*(10^(n+5)-val 10 A)`, with no truncated word, chosen incoming
   carry, or omitted centre. The complement identity prevents natural
   subtraction from underflowing.
5. The equality after one ordinary addition is lifted to every positive
   orbit time. The fifth return is an application of the accepted canonical
   bridge, not a second execution of its proof. The initial nonpalindrome
   proof uses the odd pair coefficient nine; the later five states reuse
   the original accepted nonpalindrome theorem.
6. Consequently Source's finite-bridge result is slightly stronger than the
   guarded report formulation: its full signed-word hypotheses already
   establish the initial nonpalindrome, so a charge-two premise is not
   needed for that result. A final predicate representing an X07 entrance
   may still retain `Guarded h q` for the intended application.
7. Residue's theorem uses the actual executable scalar map and actual
   decimal length. At even full width, equality of the first scalar value
   forces equal doubled residues modulo eleven; invertibility of two gives
   residue five. The parity hypothesis is retained throughout. The existing
   odd-width gauge would refute a parity-free extension.
8. `multiple11_scalar_no_even_five_image` is quantified over every scalar
   time and arbitrary positive initial multiples of eleven. Its T11
   specialization uses 17039=11*1549. It does not identify an unguarded
   ordinary trajectory with the scalar trajectory.

## Required final composition

The two files are not yet a complete published T11-to-full-T5 theorem.
The final source must supply the literal source's positive/full quotient
width and equality of its original X07 scalar successor with the canonical
one, then apply the residue obstruction.

Source currently uses `Agent120.Neutral.step 10`, while Guard uses
`Lychrel196.step`. Their equality is already established in
`P196.PaperX07Predecessors.DecimalBridge`:

```lean
PaperX07Predecessors.decimal_step_eq
PaperX07Predecessors.decimal_orbit_eq
```

Recover and import that accepted bridge when joining the ordinary first-sum
result to the Guard scalar identity. Do not silently identify the two
implementations or reprove the existing bridge. The final ordinary T11
application must retain guarded-prefix hypotheses for any identification
with the scalar orbit.

The result closes one universal edge in the five-family compatibility
argument. These two files do not yet prove the entire five-family matrix,
an infinite decimal return, or anything about membership in the 196 orbit.

## Static API checks and verification boundary

The existing definitions of `Canonical`, `digits_val`, `step_eq_val_pairs`,
`orbit`, `comp_value`, `same_differences_pairword`, the canonical T5 sources,
the two scalar maps, their correspondence, and the modulo-eleven invariant
were read directly. The pinned Lean list API confirms `zipWith_append`
uses the displayed equal-prefix-length premise, and the used replication
and head-option lemmas exist. No definite tactic-level error was identified
by static inspection; elaboration remains an actual pending gate.

A text scan found none of the forbidden proof placeholders or bypass
constructs in the two reviewed files. This scan does not replace imported
axiom auditing or official same-object kernel replay.
