import CompactActualTemplatePrefix

open Agent120.Neutral LatticeBand P8UniversalPump SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (s : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (n W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d W)
    (hvalue : n = val 10 (template s (r + 1) C)) :
    List.ofFn (fun i : Fin W => DecimalDigits.columnSum d W i.val) =
      template (nextPhase s) r (nextCore s C) := by
  exact Rec0Rotation.CompactActualTemplatePrefix.canonical_columns_template s r C hC n W d hc hvalue

example
    (s : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (n W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d W)
    (hvalue : n = val 10 (template s (r + 1) C))
    (k : Nat) (hk : k ≤ 39) :
    39 ≤ W ∧
      wordPrefix (DecimalDigits.columnSum d W) k =
        (cap (nextPhase s)).take k := by
  exact Rec0Rotation.CompactActualTemplatePrefix.canonical_template_prefix s r C hC n W d hc hvalue k hk

example
    (t : Nat) (s : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hentry : Lychrel196.orbit 196 t = val 10 (template s q C))
    (j : Nat) (hj : j < q)
    (W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical (Lychrel196.orbit 196 (t + j)) d W)
    (k : Nat) (hk : k ≤ 39) :
    39 ≤ W ∧
      wordPrefix (DecimalDigits.columnSum d W) k =
        (cap (phaseIter s (j + 1))).take k := by
  exact Rec0Rotation.CompactActualTemplatePrefix.actual_entry_prefix_history t s q C hC hentry j hj W d hc k hk

example
    (t : Nat) (s : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hq : 8 ≤ q)
    (hentry : Lychrel196.orbit 196 t = val 10 (template s q C)) :
    ∀ (j : Fin 8) (W : Nat) (d : Nat → Nat),
      DecimalDigits.Canonical (Lychrel196.orbit 196 (t + j.val)) d W →
      39 ≤ W ∧
        wordPrefix (DecimalDigits.columnSum d W) 39 =
          cap (phaseIter s (j.val + 1)) := by
  exact Rec0Rotation.CompactActualTemplatePrefix.actual_entry_eight_prefixes t s q C hC hq hentry

example
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hT : 8 ≤ T) (hq : T ≤ q0)
    (hphase : phaseIter (0 : Fin 8) T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (val 10 (template 0 q0 C)) n =
      Lychrel196.orbit 196 t) :
    ∃ t' r, t ≤ t' ∧ 8 ≤ r ∧
      Lychrel196.orbit 196 t' = val 10 (template 0 r C) ∧
      ∀ (j : Fin 8) (W : Nat) (d : Nat → Nat),
        DecimalDigits.Canonical (Lychrel196.orbit 196 (t' + j.val)) d W →
        39 ≤ W ∧
          wordPrefix (DecimalDigits.columnSum d W) 39 =
            cap (phaseIter (0 : Fin 8) (j.val + 1)) := by
  exact Rec0Rotation.CompactActualTemplatePrefix.intersection_requires_eight_prefix_history T q0 e C hC hT hq hphase hret n t hjoin

#check @Rec0Rotation.CompactActualTemplatePrefix.canonical_columns_template
#check @Rec0Rotation.CompactActualTemplatePrefix.canonical_template_prefix
#check @Rec0Rotation.CompactActualTemplatePrefix.actual_entry_prefix_history
#check @Rec0Rotation.CompactActualTemplatePrefix.actual_entry_eight_prefixes
#check @Rec0Rotation.CompactActualTemplatePrefix.intersection_requires_eight_prefix_history
#print axioms Rec0Rotation.CompactActualTemplatePrefix.canonical_columns_template
#print axioms Rec0Rotation.CompactActualTemplatePrefix.canonical_template_prefix
#print axioms Rec0Rotation.CompactActualTemplatePrefix.actual_entry_prefix_history
#print axioms Rec0Rotation.CompactActualTemplatePrefix.actual_entry_eight_prefixes
#print axioms Rec0Rotation.CompactActualTemplatePrefix.intersection_requires_eight_prefix_history
