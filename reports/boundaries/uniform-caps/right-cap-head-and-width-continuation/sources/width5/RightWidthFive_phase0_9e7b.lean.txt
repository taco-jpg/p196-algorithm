import P196.UniformCapGluing.RightWidthFiveLiteral
import P196.UniformCapGluing.RightWidthThree
import P196.UniformCapGluing.RightPrefixThreeLocalChecked
import P196.UniformCapGluing.RightPrefixThreeLocalBound000
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000

set_option warningAsError true

/-! Source proposal. The actual phase0 rank is supplied by the retained
local descent, phase-window, checked-edge and phase0-bound theorems,
using the derived minimum-four theorem. Cover000
supplies its existing279-row literal list. Root charge and terminal suffix
restrict that old list to53 words, each rejected by exact full windows.
No new graph, global RankChecked3 premise or third-suffix hypothesis occurs.
Uncompiled until strict compilation, axiom audits and replay are recorded. -/
namespace N76RightWidthFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76RightTerminalSuffix
open N76RightWidthThree N76RightWidthFiveLiteral
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightPrefixThree N76RightPrefixThree.Table
open N76RightPrefixFour.LocalCut
open Agent2Exterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem list_of_length_five (W : List Nat) (hw : W.length=5) :
    ∃ a b c d e, W=[a,b,c,d,e] := by
  cases W with
  | nil => simp at hw
  | cons a A =>
    cases A with
    | nil => simp at hw
    | cons b B =>
      cases B with
      | nil => simp at hw
      | cons c C =>
        cases C with
        | nil => simp at hw
        | cons d D =>
          cases D with
          | nil => simp at hw
          | cons e E =>
            have hElen : E.length=0 := by
              simp only [List.length_cons] at hw
              omega
            have hE : E=[] := List.length_eq_zero_iff.mp hElen
            subst E
            exact ⟨a,b,c,d,e,rfl⟩

private def expandedRoots : List (List Nat) :=
  triples000.flatMap fun (a,b,c) => [[a,b,c,1,4],[a,b,c,10,4]]

private def compatible (W : List Nat) : Bool :=
  decide (((W.getD 0 0 : Int)-(W.getD 1 0 : Int)+
    (W.getD 2 0 : Int)-(W.getD 3 0 : Int)+4)%11=3)

/-- Only arithmetic restriction of the old literal list is evaluated. -/
private theorem filtered_roots :
    expandedRoots.filter compatible=candidateRoots := by
  decide +kernel

private theorem candidates_of_membership (a b c d : Nat)
    (hm : (a,b,c) ∈ triples000) (hd : d=1 ∨ d=10)
    (hq : ((a : Int)-(b : Int)+(c : Int)-(d : Int)+4)%11=3) :
    [a,b,c,d,4] ∈ candidateRoots := by
  rw [←filtered_roots]
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨(a,b,c),hm,?_⟩
    rcases hd with rfl | rfl <;> simp
  · simp [compatible,hq]

/-- Obtain the retained phase0 list membership from actual cap edges. -/
private theorem root_membership (R : Nat → List Nat) (h : Right228 R 0)
    (a b c d : Nat) (hr : R 0=[a,b,c,d,4]) :
    (a,b,c) ∈ triples000 := by
  have ha : a<19 := by
    have hh := (h 0 (by decide)).1 a (by simp [hr])
    omega
  have hb : b<19 := by
    have hh := (h 0 (by decide)).1 b (by simp [hr])
    omega
  have hc : c<19 := by
    have hh := (h 0 (by decide)).1 c (by simp [hr])
    omega
  let af : Fin 19 := ⟨a,ha⟩
  let bf : Fin 19 := ⟨b,hb⟩
  let cf : Fin 19 := ⟨c,hc⟩
  have hbound : rank (0 : Fin 228) (coeff (R 0) 0)
      (coeff (R 0) 1) (coeff (R 0) 2)≤14 := by
    rw [hr]
    change rowCode (rowIndex (0 : Fin 228)) af bf cf/2≤14
    have hs := smallCode_eq_divCode 0 af bf cf (by decide)
      af.isLt bf.isLt cf.isLt
    rw [show rowIndex (0 : Fin 228)=0 by decide +kernel,
      rowCode_eq_divCode,←hs]
    exact localBound000 af bf cf
  have hz := right228_prefix3_local_rank_zero_on R h
    (fun t => right228_phase_width_ge_four R h t) rank incoming
    (0 : Fin 228) 14 SelectedLocalPhase3 hbound
    (local_edge_window_selected (0 : Fin 228) 14
      (Or.inl ⟨rfl,Nat.le_refl 14⟩)) selected_local_phase_checked
  change rank (0 : Fin 228) (coeff (R 0) 0)
    (coeff (R 0) 1) (coeff (R 0) 2)=0 at hz
  rw [hr] at hz
  change rowCode (rowIndex (0 : Fin 228)) af bf cf/2=0 at hz
  have hs := smallCode_eq_divCode 0 af bf cf (by decide)
    af.isLt bf.isLt cf.isLt
  rw [show rowIndex (0 : Fin 228)=0 by decide +kernel,
    rowCode_eq_divCode,←hs] at hz
  exact cover000 af bf cf hz

/-- An original rotation0 Right228 cap cannot have five free root cells.
All finite table premises come from the retained actual-edge theorem. -/
theorem right228_root_width_ne_five (R : Nat → List Nat) (h : Right228 R 0) :
    (R 0).length≠5 := by
  intro hw
  obtain ⟨a,b,c,d,e,hr⟩ := list_of_length_five (R 0) hw
  have he := (right228_root_terminal_four R 0 h [a,b,c,d] e hr).1
  subst e
  have hd := right228_root_penultimate_options R 0 h [a,b,c] d 4 hr
  have hreturn := returning_right R h
  have hwidth := returning_right_constant_width 0 R hreturn
  have hcharge := returning_right_root_charge (0 : Fin 6) R hwidth hreturn
  rw [hr] at hcharge
  simp [alternatingSum,rightRootResidue] at hcharge
  have hq : ((a : Int)-(b : Int)+(c : Int)-(d : Int)+4)%11=3 := by
    omega
  have hm := candidates_of_membership a b c d (root_membership R h a b c d hr) hd hq
  apply right228_fifty_three_width_five_roots_excluded R h
  rw [hr]
  exact hm

theorem right228_phase_width_ne_five (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) : (R t).length≠5 := by
  intro hw
  have hwidth := returning_right_constant_width 0 R (returning_right R h)
  exact right228_root_width_ne_five R h ((hwidth t.val t.isLt).symm.trans hw)

#print axioms right228_root_width_ne_five
#print axioms right228_phase_width_ne_five
end N76RightWidthFive
