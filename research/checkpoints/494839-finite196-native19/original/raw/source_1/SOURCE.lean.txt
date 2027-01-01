import P196.OriginalMotifZeroRightCanonical
import P196.OriginalMotifZeroRightEdge
import P196.OriginalMotifBaseSafety

/-!
Canonical right-cap reduction for complete original finite certificates.
The short-cap edge theorem retains the original port, finish, overflow,
left layout and exponent balance. Canonical residual uniqueness joins
the independently obtained source and target normalizations.
Qualified BaseSafety transfers safety to the shortened exponent-zero row.
No certificate or actual196 return is supplied. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifZeroRightCertificate

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.CurrentBadComplement
  (noBadDFA noBadDFA_accepts)
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifBaseSafety
open P196.OriginalMotifZeroRightCanonical
open P196.OriginalMotifZeroRightEdge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Canonical shortening preserves the complete original edge and its
exact exponent balance, together with both full-word identities. -/
theorem canonical_zero_right_edge {a b c : Frame}
    (e : MotifEdge a b) (d : MotifEdge b c)
    (hne : a.motif ≠ []) (hz : centralDefect a = 0) :
    ∃ e0 : MotifEdge (rightNormalFrame a) (rightNormalFrame b),
      e0.port = e.port ∧ e0.finish = e.finish ∧
      e0.overflow = e.overflow ∧ e0.leftAdded = e.leftAdded ∧
      e0.bridge = e.bridge ∧
      rightCapQuotient a + e0.added = e.added + rightCapQuotient b ∧
      (rightNormalFrame a).right.length < a.motif.length ∧
      (rightNormalFrame b).right.length < b.motif.length ∧
      (∀ k : Nat, a.word k =
        (rightNormalFrame a).word (k + rightCapQuotient a)) ∧
      (∀ k : Nat, b.word k =
        (rightNormalFrame b).word (k + rightCapQuotient b)) := by
  obtain ⟨qa, qb, Ra, Rb, e0, ha, hb, hRa, hRb,
    hp, hf, ho, hl, hbridge, hgain, hwa, hwb⟩ :=
    zero_edge_right_normalization e d hne hz
  have hbne : b.motif ≠ [] := by
    apply List.length_pos_iff.mp
    rw [edge_motif_length e]
    exact List.length_pos_iff.mpr hne
  obtain ⟨hqa, hRaEq⟩ :=
    right_cap_decomposition_canonical a qa Ra hne ha hRa
  obtain ⟨hqb, hRbEq⟩ :=
    right_cap_decomposition_canonical b qb Rb hbne hb hRb
  subst qa
  subst qb
  subst Ra
  subst Rb
  exact ⟨e0, hp, hf, ho, hl, hbridge, hgain, hRa, hRb, hwa, hwb⟩

/-- Every supplied zero-sector finite certificate has a canonical version
whose right caps are shorter than the motifs. All original complete rows
remain represented, including an actual entry at its shifted exponent. -/
theorem zero_right_certificate_normalization
    {p : Nat} (C : BaseSafeMotifCertificate p)
    (hne : ∀ i, (C.frame i).motif ≠ [])
    (hz : ∀ i, centralDefect (C.frame i) = 0) :
    ∃ N : BaseSafeMotifCertificate p,
      (∀ i, N.frame i = rightNormalFrame (C.frame i)) ∧
      (∀ i, N.next i = C.next i) ∧
      (∀ i, (N.frame i).right.length < (N.frame i).motif.length) ∧
      (∀ (i : Fin p) (k : Nat), (C.frame i).word k =
        (N.frame i).word (k + rightCapQuotient (C.frame i))) ∧
      (∀ i, (N.edge i).port = (C.edge i).port ∧
        (N.edge i).finish = (C.edge i).finish ∧
        (N.edge i).overflow = (C.edge i).overflow ∧
        (N.edge i).leftAdded = (C.edge i).leftAdded ∧
        (N.edge i).bridge = (C.edge i).bridge ∧
        rightCapQuotient (C.frame i) + (N.edge i).added =
          (C.edge i).added + rightCapQuotient (C.frame (C.next i))) := by
  classical
  have he (i : Fin p) :=
    canonical_zero_right_edge (C.edge i) (C.edge (C.next i)) (hne i) (hz i)
  let en : ∀ i : Fin p, MotifEdge
      (rightNormalFrame (C.frame i))
      (rightNormalFrame (C.frame (C.next i))) :=
    fun i => Classical.choose (he i)
  have hsafe (i : Fin p) :
      noBadDFA.accepts ((rightNormalFrame (C.frame i)).word 0) := by
    obtain ⟨_, _, _, _, _, _, _, _, hw, _⟩ :=
      Classical.choose_spec (he i)
    have hword : (C.frame i).word 0 =
        (rightNormalFrame (C.frame i)).word
          (rightCapQuotient (C.frame i)) := by
      simpa only [Nat.zero_add] using hw 0
    apply (noBadDFA_accepts _).mpr
    intro hb
    have hbq := (frame_finiteBad_iff_base
      (rightNormalFrame (C.frame i))
      (rightCapQuotient (C.frame i))).mpr hb
    apply (base_safe_motif_family_safe C i 0).2
    rw [hword]
    exact hbq
  let N : BaseSafeMotifCertificate p := {
    frame := fun i => rightNormalFrame (C.frame i)
    next := C.next
    edge := en
    safe_base := hsafe }
  refine ⟨N, (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, _, _, _, _, hs, _, _, _⟩ :=
      Classical.choose_spec (he i)
    exact hs
  · intro i k
    obtain ⟨_, _, _, _, _, _, _, _, hw, _⟩ :=
      Classical.choose_spec (he i)
    exact hw k
  · intro i
    obtain ⟨hp, hf, ho, hl, hb, hg, _, _, _, _⟩ :=
      Classical.choose_spec (he i)
    exact ⟨hp, hf, ho, hl, hb, hg⟩

/-- Canonical exponent offsets telescope on every literal full return.
The exact supplied edge balances preserve the total cycle gain. -/
theorem normalized_return_preserves_gain
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (e0 : ∀ j, j < p → MotifEdge
      (rightNormalFrame (f j)) (rightNormalFrame (f (j + 1))))
    (hreturn : f p = f 0)
    (hbalance : ∀ j (hj : j < p),
      rightCapQuotient (f j) + (e0 j hj).added =
        (e j hj).added + rightCapQuotient (f (j + 1)))
    (g g0 : Nat → Nat)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hg0 : ∀ j (hj : j < p), g0 j = (e0 j hj).added) :
    budgetSum g0 p = budgetSum g p := by
  have hs : ∀ n, n ≤ p →
      rightCapQuotient (f 0) + budgetSum g0 n =
        budgetSum g n + rightCapQuotient (f n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [budgetSum, Nat.add_zero, Nat.zero_add]
    | succ n ih =>
      intro hn
      have hj : n < p := by omega
      have hi := ih (by omega)
      have hb := hbalance n hj
      rw [← hg n hj, ← hg0 n hj] at hb
      simp only [budgetSum]
      omega
  have h := hs p (Nat.le_refl _)
  rw [hreturn] at h
  omega

#print axioms P196.OriginalMotifZeroRightCertificate.canonical_zero_right_edge
#print axioms P196.OriginalMotifZeroRightCertificate.zero_right_certificate_normalization
#print axioms P196.OriginalMotifZeroRightCertificate.normalized_return_preserves_gain

end P196.OriginalMotifZeroRightCertificate
