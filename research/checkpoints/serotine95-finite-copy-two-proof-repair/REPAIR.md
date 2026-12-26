# Two measured FiniteSeparatedCopy proof repairs

**Status: SOURCE_ONLY_NATIVE_PENDING.** The source/full imported audit pair is cad713745c725bdb7f5cc025505ba4210a4bb8bf. The original family attempt 51884843362/160412497804 failed at the first FiniteSeparatedCopy compilation. It produced no object; SevenAncestorUnboundedCentralFamily was not attempted.

## Exact repair

The failed positivity call in `copied_palindrome` asked omega to prove `0 < 10 ^ M + 1`. The recorded diagnostic allowed a spurious negative reified power. The repaired call supplies the kernel theorem `Nat.succ_pos (10 ^ M)` directly to `Nat.eq_of_mul_eq_mul_left`. Its type is definitionally the required strict positivity. No arithmetic condition or resource bound changes.

In `copied_column_high`, the recorded residual conditional uses the normalized index `L - 1 - (i - M)`, while h₂ originally states the bound on `M + L - 1 - i`. The existing h₃ proves equality of those indices under the original L≤M, M≤i, i<M+L hypotheses. The only added line is `rw [h₃] at h₂`; the original `simp only` call then receives the exact normalized strict bound. No hypothesis is weakened or discarded.

## Preservation

The complete public theorem type 和 proof body are byte-identical. The `copiedDigits` definition, every other declaration, all declaration signatures, direct import, namespace/openings, options 和 full imported audit are unchanged. The family source/audit is untouched. DELTA.json gives the two complete old/new substitutions; forward 和 inverse application recover the exact complete source bytes.

The public statement remains:

```lean
theorem finite_history_copy
(n M T : Nat) (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hcan : ∀ t : Nat, t ≤ T → Canonical (orbit n t) (d t) (W t))
    (hwidth : ∀ t : Nat, t ≤ T → W t ≤ M) :
    (∀ t : Nat, t ≤ T →
      orbit ((10 ^ M + 1) * n) t = (10 ^ M + 1) * orbit n t) ∧
    (∀ t : Nat, t ≤ T →
      Canonical (orbit ((10 ^ M + 1) * n) t)
        (copiedDigits (d t) (W t) M) (M + W t)) ∧
    (∀ t : Nat, t ≤ T → ∀ i : Nat, i < W t →
      columnSum (copiedDigits (d t) (W t) M) (M + W t) i =
        columnSum (d t) (W t) i) ∧
    (∀ t : Nat, t < T →
      carry (columnSum (copiedDigits (d t) (W t) M) (M + W t)) (M + W t) =
        carry (columnSum (d t) (W t)) (W t)) ∧
    (∀ t : Nat, t ≤ T →
      (Palindrome (orbit ((10 ^ M + 1) * n) t) ↔ Palindrome (orbit n t))) ∧
    (∀ t : Nat, t ≤ T →
      (∀ i : Nat, i < W t → columnSum (d t) (W t) i ≤ 9) →
      ∀ i : Nat, i < M + W t →
        columnSum (copiedDigits (d t) (W t) M) (M + W t) i ≤ 9)
```

## Verification 和 custody

AUTHOR_CHECKS.json records 53 actual source/delta/API/failure-binding checks, all passing. Both paired files were read back completely, with UTF-8 length, SHA256 和 Git-blob identities matching. These checks do not elaborate Lean. The replacement proof terms still require root-owned compilation, same-object official replay 和 full imported audit before acceptance.

FAILURE_BINDINGS.json identifies the root-published original failure 和 compiler diagnostic. This repair task made no original terminal request, original artifact request, proof replay or native call. The failed original print containing sorryAx does not establish a theorem. Root owns independent source/API review of this narrow change; R126's competing priority is the measured Incoming20 repair review.

## Relevance 和 remaining obligations

This repairs the exact dependency that blocked the unbounded central-family module before its compiler stage. It also preserves the public horizon-zero copy API used by the separate concrete-seed image-obstruction source. No P196 resolution, performance improvement, family acceptance or successful compilation is claimed. P196 remains unresolved.
