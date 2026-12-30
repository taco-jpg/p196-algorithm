import P196.Boundaries.UniformCaps.NeutralNineCap.CompatibleRightRootThird
import Lean

/-!
The accepted third-last options and the existing neutral charge law jointly
force a fourth non-nine coefficient. This applies at all three independent
roots and gives an automatic free RIGHT width bound at every original row.
The actual LEFT carry is retained throughout; no cap witness is constructed.
-/
namespace NeutralNineCompatiblePair
open NeutralNineLeftCharge Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false

private theorem existing_nines_charge :
    ∀ (n : Nat), alternatingSum (List.replicate n 9)=if n%2=0 then 0 else 9 := by
  run_tac
    let name := Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.Charge
      `NeutralNineCap.alternating_nines
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent name)))

/-- Reuse the original charge table at each independent root. -/
private theorem right_root_charge (C : Nat → Nat) (R : Nat → List Nat)
    (hR : NeutralNineCap.ReturningNeutralRightCap C R) (k : Fin 3) :
    alternatingSum (R (76*k.val))%11 =
      if (R (76*k.val)).length%2=0 then 8 else 1 := by
  have hW := NeutralNineCap.returning_neutral_constant_width C R hR
  have hp := NeutralNineCap.returning_neutral_positive_width C R hR
  have ht : 76*k.val<228 := by omega
  have hr := NeutralNineCap.returning_neutral_charge_table C R hW hp hR
    ⟨76*k.val,ht⟩
  have hm : (76*k.val)%76=0 := by omega
  have hw := hW (76*k.val) ht
  rw [←hw] at hr
  by_cases he : (R (76*k.val)).length%2=0
  · simpa [hm,he,NeutralNineCap.neutralEvenResidues,
      NeutralNineCap.neutralOddResidues] using hr
  · simpa [hm,he,NeutralNineCap.neutralEvenResidues,
      NeutralNineCap.neutralOddResidues] using hr

/-- Neither width parity admits a purely neutral prefix before any of the
twelve already-proved terminal triples. This is scalar charge arithmetic. -/
private theorem three_suffix_charge_impossible (n d u : Nat)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hr : alternatingSum (List.replicate n 9++[d,u,4])%11 =
      if (List.replicate n 9++[d,u,4]).length%2=0 then 8 else 1) : False := by
  rw [alternatingSum_append,existing_nines_charge] at hr
  simp only [List.length_append,List.length_replicate,
    List.length_cons,List.length_nil] at hr
  by_cases he : n%2=0
  · have hn : (n+3)%2≠0 := by omega
    rcases hu with rfl|rfl <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [he,hn,paritySign_mod,alternatingSum] at hr <;> omega
  · have hn : (n+3)%2=0 := by omega
    rcases hu with rfl|rfl <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [he,hn,paritySign_mod,alternatingSum] at hr <;> omega

/-- Every compatible RIGHT root has at least four non-nine coefficients.
Both full neutral collars, the actual LEFT carries and all228 indexed edges
are inherited from the accepted compatible third-last theorem. -/
theorem compatible_right_root_four_defects (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (k : Fin 3) :
    4≤((R (76*k.val)).filter (fun x => decide (x≠9))).length := by
  obtain ⟨A,d,u,hu,hd,hroot⟩ := compatible_right_root_third_last P R hL hR k
  have hAn : A≠List.replicate A.length 9 := by
    intro hA
    have hr := right_root_charge (fun t => leftCarry (P t) t) R hR k
    rw [hroot,hA] at hr
    exact three_suffix_charge_impossible A.length d u hu hd hr
  have hcount : 0<(A.filter (fun x => decide (x≠9))).length := by
    apply Classical.byContradiction
    intro hn
    have hz : A.filter (fun x => decide (x≠9))=[] :=
      List.length_eq_zero_iff.mp (by omega)
    have hall : ∀ x ∈ A, x=9 := by
      intro x hx
      have hh := (List.filter_eq_nil_iff.mp hz) x hx
      simpa using hh
    exact hAn (List.eq_replicate_of_mem hall)
  have hdn : d≠9 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hun : u≠9 := by rcases hu with rfl|rfl <;> decide
  rw [hroot,List.filter_append]
  simp only [List.filter_cons,decide_eq_true hdn,decide_eq_true hun,
    decide_eq_true (show (4:Nat)≠9 by decide),ite_true,List.filter_nil,
    List.length_append,List.length_cons,List.length_nil]
  omega

/-- The actual returning RIGHT cap needs at least four free coefficients
at every row, with no separately assumed width or nonemptiness. -/
theorem compatible_right_width_ge_four (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (t : Nat) (ht : t<228) :
    4≤(R t).length := by
  have hf := compatible_right_root_four_defects P R hL hR ⟨0,by decide⟩
  have hzero : 4≤((R 0).filter (fun x => decide (x≠9))).length := by
    simpa using hf
  have hlen : 4≤(R 0).length :=
    Nat.le_trans hzero (List.length_filter_le _ _)
  rw [NeutralNineCap.returning_neutral_constant_width
    (fun t => leftCarry (P t) t) R hR t ht]
  exact hlen

#print axioms compatible_right_root_four_defects
#print axioms compatible_right_width_ge_four
end NeutralNineCompatiblePair
