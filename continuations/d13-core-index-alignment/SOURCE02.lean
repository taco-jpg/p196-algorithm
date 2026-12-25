import P196.UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry

/-! Exact dense-index alignment for the unchanged saved159 code list.
No graph enumeration or physical entry is asserted. -/
namespace UniformSixRelaxationProbe.FiniteSavedCoreIndexAlignment

open StationaryTripleRankData SavedFiveHistorySeedCoverage
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A total lookup used only to certify a left inverse on the saved list. -/
private def locate (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if n = x then 0 else 1 + locate n xs

private theorem locate_coreId :
    ∀ i : Fin coreCount, locate (coreId i) coreIds = i.val := by
  decide +kernel

theorem coreId_injective :
    ∀ {i j : Fin coreCount}, coreId i = coreId j → i = j := by
  intro i j hij
  apply Fin.ext
  exact (locate_coreId i).symm.trans
    ((congrArg (fun n => locate n coreIds) hij).trans (locate_coreId j))

theorem codeFour_injective :
    ∀ {u v : Four}, codeFour u = codeFour v → u = v := by
  intro u v huv
  cases u with
  | mk ua ub uc ud =>
    cases v with
    | mk va vb vc vd =>
      have ha : ua = va := coreId_injective (congrArg Codes.Four.a huv)
      have hb : ub = vb := coreId_injective (congrArg Codes.Four.b huv)
      have hc : uc = vc := coreId_injective (congrArg Codes.Four.c huv)
      have hd : ud = vd := coreId_injective (congrArg Codes.Four.d huv)
      cases ha
      cases hb
      cases hc
      cases hd
      rfl

theorem codeFive_injective :
    ∀ {u v : Five}, codeFive u = codeFive v → u = v := by
  intro u v huv
  cases u with
  | mk ua ub uc ud ue =>
    cases v with
    | mk va vb vc vd ve =>
      have ha : ua = va := coreId_injective (congrArg Codes.Five.a huv)
      have hb : ub = vb := coreId_injective (congrArg Codes.Five.b huv)
      have hc : uc = vc := coreId_injective (congrArg Codes.Five.c huv)
      have hd : ud = vd := coreId_injective (congrArg Codes.Five.d huv)
      have he : ue = ve := coreId_injective (congrArg Codes.Five.e huv)
      cases ha
      cases hb
      cases hc
      cases hd
      cases he
      rfl

/-- The supplied code equality identifies the SAME five saved indices. -/
theorem five_eq_of_window_codes
    (w : Five) (a : Nat → Base) (t : Nat)
    (h : codeFive w =
      ⟨coreId (a t), coreId (a (t+1)), coreId (a (t+2)),
       coreId (a (t+3)), coreId (a (t+4))⟩) :
    w = ⟨a t, a (t+1), a (t+2), a (t+3), a (t+4)⟩ := by
  exact codeFive_injective h

#print axioms coreId_injective
#print axioms codeFour_injective
#print axioms codeFive_injective
#print axioms five_eq_of_window_codes

end UniformSixRelaxationProbe.FiniteSavedCoreIndexAlignment
