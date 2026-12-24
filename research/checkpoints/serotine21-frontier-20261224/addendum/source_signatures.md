# Native22 exact source signatures — reconstructed metadata

**Recovery status:** the temporary executor reset removed the former metadata document. This replacement extracts the same declarations directly from the retained original source bytes; it does not claim the former document SHA256. The original hash 和 recovery classifications are preserved in [RECOVERY.json](RECOVERY.json) 和 [ORIGINAL_MANIFEST.json](ORIGINAL_MANIFEST.json).

Existing theorem statements below retain their original source scope. This document performs no new compilation, replay, proof construction, or acceptance audit. The exact prior reviewed narrative remains in [ADDENDUM.md](ADDENDUM.md).

## theorem twenty_three_of_no_dfa22

Namespace: `Agent104.DFASafety.DFAStatePadding`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/DFAStatePadding.lean). Source SHA256: `b99bbcfaab0515b600f3dbd0dbac3ba2015810e9af94f920212672b2b5842753`.

```lean
theorem twenty_three_of_no_dfa22
    (href : ∀ R : DFA 22, Closed R → Safe R → R.accepts ⟨[7], some 18⟩ → False)
    {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 23 ≤ N
```

## def Closed

Namespace: `Agent104.DFASafety.FinitePrefixCertificate`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean). Source SHA256: `b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150`.

```lean
def Closed {N : Nat} (M : DFA N) : Prop :=
  ∀ L q, Admissible L q → M.accepts (foldPrefix L q) →
    M.accepts (foldPrefix (nextWidth q L) (nextColumns q L))
```

## def Safe

Namespace: `Agent104.DFASafety.FinitePrefixCertificate`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean). Source SHA256: `b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150`.

```lean
def Safe {N : Nat} (M : DFA N) : Prop :=
  ∀ L q, Admissible L q → M.accepts (foldPrefix L q) → ¬ BadWord L q
```

## structure FactsSound

Namespace: `Agent104.DFASafety.NativeCNF`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseRules.lean). Source SHA256: `6f44b2758bf4327c47a3905a84ea984732d97b53ff251bfa93819be3fb62baad`.

```lean
structure FactsSound {N : Nat} (M : DFA N) (f : Facts) : Prop where
  positive : ∀ w ∈ f.positive, M.accepts w
  negative : ∀ w ∈ f.negative, ¬ M.accepts w
  implications : ∀ e ∈ f.implications, M.accepts e.1 → M.accepts e.2
  required : ∀ p ∈ f.required, (M.run M.start p.1).val = p.2
  forbidden : ∀ p ∈ f.forbidden, (M.run M.start p.1).val ≠ p.2
```

## theorem numeric_cnf_sat_of_checked_rules

Namespace: `Agent104.DFASafety.NativeCNF`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseRules.lean). Source SHA256: `6f44b2758bf4327c47a3905a84ea984732d97b53ff251bfa93819be3fb62baad`.

```lean
theorem numeric_cnf_sat_of_checked_rules {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (f : Facts) (hf : FactsSound M f)
    (rs : List (Rule N)) (hcheck : rs.all (Rule.check f) = true)
    (cnf : Std.Sat.CNF Nat) (label : Nat → Atom N)
    (heq : cnf.relabel label = rs.map Rule.clause) :
    ∃ assignment : Nat → Bool, Std.Sat.CNF.Sat assignment cnf
```

## theorem exists_boolean_certificate_iff

Namespace: `Agent104.DFASafety.NativeEncodingCompleteness`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean). Source SHA256: `de3cce8944029db18f232ffbde2651f3fdddf19e18dc3e7d0dfaadeddde8adbf`.

```lean
theorem exists_boolean_certificate_iff {N : Nat} :
    (∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩) ↔
      ∃ B : Encoding.BooleanDFA N, ∃ raw : Fin N → MonitorState → Bool,
        ∃ rb : State → Fin N → Fin N → Bool,
          checkBooleanCertificate196 B raw rb = true
```

## theorem checkBooleanCertificate196_sound

Namespace: `Agent104.DFASafety`. [Immutable source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/Actual196Certificate.lean). Source SHA256: `f0c93ce68b677345495c2f287c9c6a7a17734b665d1e88314362377d58b0b645`.

```lean
theorem checkBooleanCertificate196_sound {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) :
    Lychrel196.Decimal196Conjecture
```

## Scope

Complete finite UNSAT requires the concrete compact-to-original transfer 和 original-model-to-exact-CNF soundness premises before excluding every original 22-state invariant. The accepted padding consumer then gives `23 ≤ N`. The positive P196 consumer requires a passing Boolean certificate. The archived `Checked_FAILED.lean.txt` remains unaccepted; its failed packet supplies no theorem acceptance.
