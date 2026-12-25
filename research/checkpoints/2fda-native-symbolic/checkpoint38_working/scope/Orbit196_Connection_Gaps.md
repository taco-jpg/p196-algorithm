# 196 entry, cap returns, 和 the missing reduction

## Result

The current cap restrictions classify a selected family of complete physical RIGHT-cap returns. They do not yet connect that family to the actual orbit starting at 196. Even a complete exclusion of this family would leave a separate orbit-reduction obligation.

The exact positive route is already formalized conditionally: an actual accepted seam gives a Lychrel seed; a safe finite prefix plus exact entry of the 196 orbit into that certified family gives the 196 conclusion. The missing mathematical content is the witness 和 the exact entry equality. A negative cap-exclusion route would require a different, currently unestablished extraction theorem from an actual 196 palindrome to one of the excluded cap returns.

This is a source-scope finding. It is not a proof or disproof of 196, a proof of mathematical independence, or an assertion that a future reduction cannot exist. The companion Lean file contains three open proposition definitions 和 zero proved endpoints.

## Exact source cuts

The current main ref was freshly read at commit `12dc1755e0a2c2ae3a585de7df88a44a18bb52bf`, tree `27da79c65d06bcb5d377fe3bb16cf72ab4e144bb`. The current RESEARCH_INDEX, CURRENT_STATE, RESEARCH_GUIDE, CHECKPOINTS, README, 和 relevant sources were inspected at that immutable cut. The historical RESULTS narrative was not treated as the current endpoint ledger.

The working research cut remains the root-admitted 316 pairs. Gate05 和 Gate06 outcomes do not change those counts in this review. The root-reported checkpoint37 draft is pending research, not another accepted result. The new data-only original05 observer has acceptance delta 0. No frozen gate, accepted input, or original receipt was changed.

Current main explicitly records that entry of the actual 196 orbit into the bounded N228 seed family remains unproved. It also records newer arbitrary-period cap assembly 和 actual-orbit observation obstructions, so the analysis does not rely solely on older 228-step summaries. [Current result index](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/docs/RESEARCH_INDEX.md)

## 1. What First228 requires

`N228Construction.First228 Q` is the complete original checker obligation:

```lean
def First228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → mwedgeOK 10 (edge228 Q t) = true
```

Source 和 successor seam rows are indexed modulo 228. The original transitions 75→76,151→152, 和227→0 remain present. The three 76-phase laps are independently indexed; neither equality of their seam rows nor minimal temporal period 228 is asserted.

`N228Construction.all456_from_first228` supplies the exact 456-edge fixture checks. The ordinary return is a growing family identity:

```lean
orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18)
```

For `2 ≤ a` 和 `2 ≤ k`, `lychrel_from_first228` gives a positive seed 和 its all-time Lychrel property. This requires an actual seam witness as a premise. It is not a numerical assertion that196, or the seed itself, repeats after 228 steps. No actual seam witness is furnished by these interface theorems. [Target source](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/N228CycleLift/Target.lean) · [Assembly source](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/N228CycleLift/Assembly.lean)

## 2. The current EightBulk clock differs

The selected concrete bulk uses `phase t=t%304` 和 `next t=(t+1)%304`. Its existing `whole_lap_returns` theorem includes:

```lean
word 228 ≠ word 0
word 304 = word 0
```

The actual returning RIGHT-cap predicate is:

```lean
def ReturningRightCaps (period : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t < period → Accept (rightFrameAt t)
    (word t ++ R t) (word (next t) ++ R ((t+1)%period))
```

The current suffix restrictions assume this predicate at `304*k`, with `0<k`. They retain the actual physical frame, full bulk collar, prefix carries, target crops, 和 last modular edge. These are complete original-family constraints, but their domain is not automatically First228.

The existing mass module already excludes periods 304 和 912 at every cap width. Its source explicitly leaves longer multiples outside that conclusion; passing a mass test is not a cap witness. Later constraints may strengthen the selected family, but none of these clock identities supplies a map from every possible196 orbit to these cap rows. [Rotation source](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/NeutralNineCap/EightBulkRotation.lean) · [Mass 和 predicate source](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/NeutralNineCap/EightBulkMass.lean)

## 3. Current main already removes an older period limitation

The newer `N76PeriodicReturn.literal_period_lychrel` theorem accepts any positive literal return period divisible by 76. Its proof uses open 456-step blocks; the seam need not close at every 456-step block boundary. Consequently, a proposed period `304*k` does not fail merely because it need not divide 456.

That general theorem still requires every literal edge of the supplied return. The corresponding `PeriodicCapReturn.lychrel_of_caps` theorem requires:

- a positive period divisible by 76;
- the required periodic reset-tile words;
- complete compatible LEFT caps;
- complete compatible RIGHT caps;
- both ordinary seed counters at least 2.

The selected RIGHT-cap restriction is one part of that sufficient construction. Neither this gluing theorem nor the EightBulk collar factorization supplies a cap pair or identifies its seed with an actual 196 iterate. These newer main modules were source-read here; they were not silently added to the separate 316-pair frozen dependency base. [Open-block source](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/PeriodicCapReturn/OpenBlock.lean) · [General cap assembly](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/PeriodicCapReturn/Caps.lean)

## 4. The exact positive 196 target

The companion specification names this unresolved proposition:

```lean
def Actual196AcceptedFirst228Entry : Prop :=
  ∃ (Q : Nat → List Nat) (t a k : Nat),
    N228Construction.First228 Q ∧
    2 ≤ a ∧ 2 ≤ k ∧
    (∀ j, j < t →
      ¬ Agent120.Neutral.IsPal 10 (Agent120.Neutral.orbit 10 196 j)) ∧
    Agent120.Neutral.orbit 10 196 t = N76CycleLift.seed Q a k
```

Each conjunct has a separate role. The complete seam proves the later certified family is safe. The inequalities discharge the existing assembly domain. The finite prefix excludes an earlier palindrome. The final equation identifies the entire actual natural number; a residue, width, exterior word, or selected carry profile cannot replace it.

The general finite-entry proof already exists as `LychrelCertificates.conjecture196_of_entry`. Its hypotheses are a valid state of a complete BlockCertificate, safety of every earlier iterate, 和 `orbit 196 t = C.value s`. Rewriting that conditional theorem would add no witness. The new research objective is to instantiate the exact orbit entry 和 the certified state, or to establish a justified alternative orbit reduction. [Existing finite-entry principle](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Foundations/LychrelDigitSums.lean)

## 5. The extra direction needed by cap exclusion

The selected exclusion objective can be stated exactly as:

```lean
∀ (k : Nat) (R : Nat → List Nat), 0 < k →
  ¬ NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R
```

To use that objective to rule out a palindrome in the 196 orbit, a sufficient missing direction would be:

```lean
∀ t, Agent120.Neutral.IsPal 10 (Agent120.Neutral.orbit 10 196 t) →
  ∃ (k : Nat) (R : Nat → List Nat),
    0 < k ∧
    NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R
```

The specification names this `A196PalindromeProducesAnEightRightReturn`. It is an explicit **unestablished reduction shape**, not a theorem, an assumption inserted into an existing proof, or a claim that the implication is true.

Such a reduction would need an actual mathematical argument turning the full relevant 196 history into the selected returned cap. A finite palindrome hit does not by definition provide the `304*k` return clock, the fixed eight-cell bulk, the full guarded cap edges, or the final modular closure. The inspected gluing results begin with caps 和 produce certified ordinary seed behavior; they do not establish this converse.

A full exclusion of these caps would eliminate this particular certificate family. It would not, by itself, exclude other bulks or all accepted seams, prove decimal Lychrel existence, or prove the 196 conjecture. The present review does not claim formal logical independence; it identifies the missing premise in the actual available theorem chain.

## 6. Existing checks prevent false shortcuts

### Modular compatibility does not establish entry

The existing N152 accepted-family result proves that every accepted seed orbit is disjoint from every 196 iterate at independent natural times, using divisibility by 3. That is an obstruction to using that accepted 152-family as an orbit-merging route.

The separate N228 root-mass2 branch gives seeds matching 196 modulo 9 when the selected counter is 4. Its own theorem 和 current ledger explicitly withhold a reachability claim. Satisfying that necessary modular condition removes only that particular obstruction. [Accepted N152 separation](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/N152SeedReachability/AcceptedSeparation.lean) · [N228 modular compatibility](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/N228CycleLift/SeedCompatibility.lean)

### Normalize the seed before comparing digit observations

`Orbit196N228Separation.seed_normalized_prefix` proves that every bounded-seam seed has the exact phase-one 39-cell prefix in its canonical mirror-digit sums. Its proof normalizes the complete coefficient word. The raw phase-zero exterior must not be substituted for this canonical prefix.

Current main also includes exact actual 105 和 actual 602 observation collisions. The former shares the stated outer-digit, width, residue, 和 digit-sum observation with a different palindrome; the latter shares it with a different nonpalindrome whose next step is palindromic. The clocked extensions retain the obstruction even when a candidate classifier is indexed by time.

Their quantifiers matter: these results exclude the stated classifiers whose safety must hold for every integer carrying an accepted observation. They do not exclude all conceivable invariants or proofs retaining full histories. They do rule out treating those coarse observations as a completed exact 196 safety argument. [Canonical seed normalization](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Orbit196N228Separation/SeedPrefix.lean) · [Clocked observation obstruction](https://github.com/taco-jpg/p196-algorithm/blob/12dc1755e0a2c2ae3a585de7df88a44a18bb52bf/lean/P196/Orbit196N228Separation/ClockedObservationObstruction.lean)

## 7. Research consequence

The next 196-facing milestone should be a genuine exact orbit-reduction target. For the constructive route, that is an actual accepted family together with the exact safe entry statement above. For the selected cap-exclusion route, the missing work is a justified extraction or converse from an actual 196 counterexample; no inspected source supplies it.

Necessary suffix bounds, stronger cap profiles, or a successful strict compilation can advance the selected cap classification while leaving this connection unchanged. Their scope should be recorded accordingly. The available generic entry 和 gluing theorems should be reused as existing machinery, without counting another conditional wrapper as an independent restriction or a solved 196 connection.

The definition-only file keeps these distinctions visible in Lean notation. It has no theorem endpoint, no `#print axioms` target, no assumed axiom, no `sorry`, no asserted witness, 和 no proof execution. It is not proposed for a strict gate as a mathematical result.

## Deliverables 和 verification scope

| Artifact | Exact pin | Scope |
|---|---|---|
| `Orbit196ConnectionGaps.lean` | Git `1310b23c12321cc37d1bdd2eb58b04649967fc2b`; SHA256 `ab223b0dadab8c1d250d0703525647d5406d5c583fadc3983af840e2b7ee27a0`; 2464 bytes | Three OPEN proposition definitions; zero theorem endpoints |
| `ORBIT196_CONNECTION_SCOPE_AUDIT.json` | Git `5cf3cd465bd08f1ebc660a3704a0865c15792798`; SHA256 `c801a69f2b5a5fa43d447c17d21780cb5c7dca9e61535a213c7a1dda5373a332`; 9807 bytes | Full source pins, exact cuts, findings, execution limitations |

All conclusions here come from exact Git source reads 和 text/hash inspection. No new orbit computation, finite search, certificate evaluation, Lean invocation, checker replay, imported endpoint audit, controller, helper, hydration, or workflow activation was performed for this report. Original05/06 outcomes 和 their admissions remain separate.
