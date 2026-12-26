# Actual 196 connection after checkpoint64

## Result

The current eight-bulk cap lane still has no established reduction to the actual decimal orbit of 196. Its accepted results constrain a selected family of complete physical cap returns. They do not assert that a state of the 196 orbit belongs to that family, or that a hypothetical palindrome on the 196 orbit would produce such a return.

The existing direct 196 theorem should remain the mathematical target:

```lean
DecimalDigits.conjecture196_iff_avoids_predecessors :
  Lychrel196.Decimal196Conjecture ↔
    ∀ k, ¬ DecimalDigits.PalindromePredecessor
      (Lychrel196.orbit 196 k)
```

This is an already formalized equivalence. The unresolved part is the right-hand side for every natural time, not another statement of the implication.

No new Lean theorem was justified by the bounded investigation below. In particular, no generic entry wrapper, conjectural cap-extraction theorem, or extra finite-depth example was published. The existing definitions and soundness endpoints are reused, and the exact missing mathematical obligations are recorded.

## Source cuts and what changed

A fresh main ref read returned commit `eb05d8e9a8c829c026de09023bfa7bdd470744d3`, tree `977f15aec9d82a0c88d994153a84319b396ebf2b`. The earlier connection and causal-history audits used `12dc1755e0a2c2ae3a585de7df88a44a18bb52bf`.

The comparison reports 614 later commits. Its returned commit/file lists are capped at 250/300, so they are not used as a complete novelty census. Instead, the current untruncated P196 source-tree read, containing 7,728 entries, binds the exact relevant paths. All eleven prior actual-history source identities and all thirteen prior entry/cap/gluing source identities match their old bytes. Some identities occur in both lists.

The current [CURRENT_STATE](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/docs/CURRENT_STATE.md) still distinguishes P196 from decimal Lychrel existence, retains the unproved complete-seam obligation, and explicitly withholds entry of 196 into an N228 accepted family. [OPEN_PROBLEMS](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/OPEN_PROBLEMS.md) makes the same distinction.

The research checkpoint is now checkpoint64, commit `6d58c5cbfa0938769f9c0f50c2cc77dae7928272`, with 360 cap-input pairs and 49 causal-input pairs in separate ledgers. This is later than the prior 316-pair scope audit. The accepted causal results are real additional history restrictions, but they do not add the missing orbit-entry theorem. C22 results were not used. The final C23 source selection remains its independently bound 360/12/36 cut.

## The objects in the two lanes are different

The actual decimal state is a positive natural number, with a canonical digit function and its complete mirrored column sums. The selected cap state is a list at a specified interface of a prescribed bulk and physical frame. A cap's local coefficient at index zero is not automatically the first mirrored column coefficient of an ordinary integer.

The accepted cap predicate is exactly:

```lean
def ReturningRightCaps (period : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t < period →
    Accept (rightFrameAt t)
      (word t ++ R t)
      (word (next t) ++ R ((t+1)%period))
```

The original bulk clock is 304. The source proves `word 228 ≠ word 0` and `word 304 = word 0`. Thus the phase numbers in a cap proof cannot be read as actual times of the 196 orbit, and the eight-bulk return cannot be silently substituted for the separate First228 premise. See [EightBulkMass](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/NeutralNineCap/EightBulkMass.lean) and [EightBulkRotation](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/NeutralNineCap/EightBulkRotation.lean).

The reviewed global integration source `EightBulkGlobalResidualCondition` makes an exact reduction inside this returning-cap question: positive whole-clock returns reduce to bounded residual returns at periods `2736*m`, still with unbounded positive `m`. It explicitly supplies no implication from the actual196 orbit. That source was read as a scoped integration contract; it is not listed in the fixed360 accepted map and is not promoted by this report.

The distinction also matters for the new causal results. The accepted `CausalPastTwoThirteen` theorem concerns the actual canonical whole-word prefix `[2,13,11]`. In contrast, `Orbit196N228Separation.seed_normalized_prefix` gives the phase-one 39-cell canonical prefix of a bounded N76/N228 seed. The exact fixture begins `[8,13,5,1,...]`. It does not meet the new theorem's hypothesis. No claim that the whole family is disjoint from196 follows from that mismatch alone.

## The constructive bridge already exists conditionally

`N228Construction.First228 Q` requires all 228 original physical edges, including the final edge back to row zero. Its assembly theorem gives the ordinary growing return

```lean
orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18)
```

and a positive Lychrel seed when both counters are at least two. It requires an actual complete seam witness. It does not identify that seed with196 or with an iterate of196. See [Target](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/N228CycleLift/Target.lean) and [Assembly](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/N228CycleLift/Assembly.lean).

The newer general theorem `PeriodicCapReturn.lychrel_of_caps` already permits a positive return period divisible by76, using open456 blocks. It still requires the complete compatible LEFT and RIGHT cap checks, the required periodic reset tiles, and the two counter inequalities. The selected right-cap necessary conditions do not discharge those remaining premises. See [Caps](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/PeriodicCapReturn/Caps.lean).

The generic finite-entry implication already appears as `LychrelCertificates.conjecture196_of_entry`. Its essential data are:

- a valid state of a complete sound certificate;
- safety of every earlier actual196 iterate;
- equality of the entire actual iterate with the certificate's numeric value.

An equality of residues, widths, selected exterior coefficients, or local carries is not the required numeric equality. The existing definition-only `Actual196AcceptedFirst228Entry` records this positive target; it remains open. Rewriting the existing entry theorem would provide no witness.

A known warning is stronger than a missing proof: `N152SeedReachability.accepted_seed_orbits_disjoint196` already proves that the complete accepted N152 family is disjoint from the entire196 orbit at independent times. A decimal construction family need not be a196 construction family. The N228 modular-compatible branch avoids that particular obstruction but has no positive entry result. See [AcceptedSeparation](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/N152SeedReachability/AcceptedSeparation.lean).

## The negative cap route needs a different theorem

Suppose the cap lane eventually proves:

```lean
∀ (k : Nat) (R : Nat → List Nat), 0 < k →
  ¬ NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R
```

That would exclude the selected returned-right-cap construction. To turn it into a proof about a palindrome on the196 orbit, a sufficient additional reduction would be:

```lean
∀ t, Lychrel196.Palindrome (Lychrel196.orbit 196 t) →
  ∃ (k : Nat) (R : Nat → List Nat),
    0 < k ∧
    NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R
```

This is an unproved implication shape, not an asserted theorem or assumed axiom. It is not the converse of the existing gluing theorem. A finite bad orbit history supplies neither the prescribed bulk nor the complete periodic rows and closing edge by definition.

The old open specification already names this missing direction as `A196PalindromeProducesAnEightRightReturn`. There is no reason to publish a second definition under a different name. No inspected current source establishes it.

Consequently, further cap-family exclusions may finish an important construction-family classification while leaving the actual196 implication unchanged. They must not be counted as successive stages of a196 proof unless a separate exact orbit-reduction theorem is supplied.

## The directly relevant history route and its present obstruction

The foundation gives the complete actual next-palindrome criterion. A positive canonical state is a palindrome predecessor exactly when either:

1. every mirrored column coefficient is at most9; or
2. the outer coefficient is11 and every mirrored coefficient is0 or11.

The actual196 problem is avoidance of both classes for every time. This is already the stated theorem `conjecture196_iff_avoids_predecessors` in [LychrelDigitSums](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/Foundations/LychrelDigitSums.lean).

The newly accepted two-step result is stronger than a free local carry assertion: after two genuine canonical steps, prefix `[2,13,11]` forces the fourth coefficient to zero. Its actual accepted source is Git `0b18c2d3e7d1bfdb69161cb68a5833785b721592`, SHA256 `3ef5d68b9afe78fc0687e890bf9a487a4f0aa1c10ddada15b3404246bbd6df1b`, 8,741 bytes, bound to causal49.

However, at the current state this hypothesis is disjoint from both forbidden classes: coefficient13 violates the all-at-most9 class, and outer2 differs from outer11. The theorem therefore needs a further backward-history connection before it can exclude an actual bad state. It does not cover the bad-state set directly.

The residual-five predecessor and PastPrefix results are useful family-specific constraints, but the residual-five family is not proved to contain every possible first palindrome target of196. The earlier actual-history audit already records that narrower scope. No such complete target-classification result was found in this reassessment.

A second possible shortcut also fails at the level of the existing inequalities. The accepted actual-width theorem supplies, at time `t` and canonical width `W`,

```text
t + 11 ≤ 4*W
2*W ≤ t + 7.
```

The existing generic finite-ancestry theorem supplies only `r ≤ 4*W` for the depth of a positive ancestor of a fixed target of width `W`. Taking `r=t` is compatible with the actual196 bounds. The fixed target in an ancestry theorem cannot be held constant while the actual orbit's target grows with time. Thus empty infinite ancestry for each fixed finite integer is not an all-time forward-safety argument. See [FiniteAncestry](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/Drafts/ResearchMainExistenceAttempt/FiniteAncestry.lean).

A meaningful continuation would have to prove a seed-specific invariant that excludes the two complete bad classes, or establish a genuinely stronger family-wide ancestry bound together with a proved exhaustive classification of the actual first bad state. Neither is supplied by the existing four-past restrictions or the cap classifier. A hypothetical improved ancestry inequality is not proposed here as a conjectural theorem.

## Existing routes that should not be repeated

The accepted Boolean DFA soundness interface already uses the exact full folded seed `⟨[7], some18⟩`, full admissible-word closure and original bad-word safety. It reaches the original `Decimal196Conjecture` if the finite Boolean certificate passes. It supplies no passing certificate. This lane did not duplicate DFA queries, sample generation, state-bound work or the other owner's construction task. See [Actual196Certificate](https://github.com/taco-jpg/p196-algorithm/blob/eb05d8e9a8c829c026de09023bfa7bdd470744d3/lean/P196/FoldedDFAMonitor/Actual196Certificate.lean).

The old current-carry saturation result rules out a globally closed safe predicate saturated by width plus the current full carry word. It does not rule out causally consistent past histories. The existing clocked observation counterexamples similarly do not supply a matched past history. Conversely, retaining a full width-dependent history is not automatically a finite state representation. These exact boundaries remain unchanged in the inspected sources.

The generic entry principle, a finite-state auxiliary projection, a new name for the same residual-family predicate, or another fixed-depth witness would not close the identified gap. No such replacement result was added.

## Recommended next mathematical target

Use the existing actual-orbit predecessor equivalence as the active endpoint. Any proposed lemma should state which of the two original bad classes it excludes, what exact actual196 history establishes its hypotheses, and how its conclusion covers an unbounded time range.

For the cap lane, record its objective as the selected all-period physical-return classification until an explicit extraction or entry theorem is proved. For the history lane, seek an invariant on the full compatible predecessor history rooted at196, not arbitrary locally compatible rows. The missing seed condition must remain visible even if a stronger local inverse relation is derived.

At this cut, there is no justified new Lean theorem to add beyond the already accepted machinery and open specifications. That is a bounded research finding, not a claim that a future bridge is impossible or that the196 conjecture is independent of the cap mathematics.

## Evidence and execution scope

The companion audit is Git `2ef8b626ad2ee4c411cae1209741729c1526c243`, SHA256 `3aa5930f927516ec4b3aba45b845805b7374043f244ebfc5bfd10d228adc0888`, 33,559 bytes. It records 65 completed identity/scope checks, 25 fresh exact blob reads, the 24 prior API-path identity comparisons, the fresh main ref/tree reads, and all source pins.

The earlier connection report `958c39454146123770401eb9545aeabb4bd61051`, scope audit `5cf3cd465bd08f1ebc660a3704a0865c15792798`, and causal-history audit `f195df14ebbee24de468a5e39a765e2ef3622628` remain preserved. This report updates their source-cut and accepted-causal context; it does not retrospectively change their historical status.

Operations were Git source/metadata reads, own V8 text/hash checks, and mathematical contract inspection. There was no native process, AST evaluation, compiler, kernel replay, project helper, hydrator, solver, orbit simulation, workflow activation or admission. No original run was repeated. No new mathematical endpoint or accepted object is claimed.
