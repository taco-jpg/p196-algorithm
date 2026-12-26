# Depth-eleven finite bridge: measured SOURCE02 repair

## Status

This is a source-only repair of the failed first target in original run 52013844249, attempt 1, job 160822198519. The failed receipt is `6370806decb5096481dd2298afbb342b88d75711`. The original run accepted zero new targets; the finite restriction and linear equivalence targets did not start. The actual input context remains 353 modules. The original log/carrier/decode custody is closed in Frontier's lane.

The complete immutable strict log was read from Git blob `f71d69f97bcc1dbd651bf84ae2f4274b0df52321`, SHA256 `edbdb803c378c9ba50596bc8f3fefe96017897f64fa67bca96ee3a489534c104`, 32,715 bytes. It contains eight diagnostics: line 61 and lines 214 through 220. This repair does not rely on the earlier incomplete provider excerpt.

## First repair: terminal conditional

The failed `terminal_assignment_coordinates` branch used `simp only` on a terminal condition containing `35 = 35`. Simplification normalized that equality to `True` before the supplied compound conditional fact discharged the test. The saved goal retained an `if True ∧ 1 ≤ d ∧ d ≤ 11` expression.

The replacement uses ordered rewriting of `A`, `if_neg hc`, and `if_pos ht`, then applies `dif_pos hi` to the private bounded `raw` lookup. The existing `hc`, `ht`, and `hi` facts are unchanged. The terminal index, conclusion, and both terminal zero-field branches are byte-identical. Equality of the two `Fin` values uses the same value and proof irrelevance; no new hypothesis is introduced.

## Second repair: symbolic finite completeness

The old private `record_complete` proof explicitly unfolded `List.finRange` inside unrestricted `simp`. In Lean 4.19 this exposes `List.ofFn`, whose successor simplification expands numeric ranges into literal lists. The actual diagnostics therefore left large finite disjunctions in the symbolic row/depth variables instead of proving membership uniformly.

The replacement introduces one local fact:

```lean
have fin_mem {n : Nat} (j : Fin n) : j ∈ List.finRange n := by
  exact List.mem_ofFn.mpr ⟨j, rfl⟩
```

The inspected Lean 4.19 source defines `List.finRange n` as `List.ofFn (fun i => i)` and states `List.mem_ofFn` as membership equivalent to an index witness. Thus the displayed witness is exactly the original index, with reflexive equality. Each of the seven existing constructor cases now simplifies with `records` and this symbolic fact, without explicitly unfolding the finite ranges. Standard membership lemmas for append, map, and flatMap expose the existing constructor witnesses. The three bound-field cases still split on the same `Field` constructor.

The 2,709-record list, its order, all coordinate arithmetic, 213 observation cells, finite assignment domain, checks predicate, and conversion algorithms are unchanged. In particular, the repair neither weakens `Checks` nor changes which records `Satisfies` quantifies over.

## Preservation and validation

There are exactly two reversible text regions. Applying both forward edits yields SOURCE02; applying them backwards yields the complete failed SOURCE01 bytes. All 11 public theorem statements, their order, imports, options, and the full suffix beginning at `checks_iff_satisfies` are unchanged. The existing 924-byte plain-name audit and its matching inline `#print axioms` selectors are unchanged.

The author check performs 46 static identity, preservation, diagnostic-binding, and read-only API checks. It does not invoke Lean, a parser, a compiler, a solver, or any source/proof body. The standard-library API reading is tied to local toolchain version 4.19.0 and exact file hashes. A fresh independent source review and subsequent native gate remain necessary; no successful repaired build is claimed.

No original provider log, carrier, or object was reacquired. No decoder, native job, query, guard, or ref action occurred. Root retains control preparation and activation ownership.
