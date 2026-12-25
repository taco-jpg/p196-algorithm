import P196.UniformCapGluing.RightPhaseEightFourteenSecond3
import P196.UniformCapGluing.RightPhaseEightPair173To20
import P196.UniformCapGluing.RightPhaseEightFourteenForward

/-!
Composition under the original q14 hypotheses. The second3 and third9
values are derived, not additional premises. Existing structure, fifth,
and forward results are reused without changing their statements.
This source and its pending dependencies require canonical compilation
and official kernel replay. No cap witness or actual196 entry is claimed.
-/
namespace N76RightPhaseEightFourteenDerived
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open N76RightInteriorCoherence
open N76RightPhaseEightFourteenSecond3 N76RightPhaseEightPair173To20
open N76RightPhaseEightFourteenStructure N76RightPhaseEightFourteenFifth
open N76RightPhaseEightFourteenForward

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false

/-- Both formerly additional phase8 coefficients follow from the
original root22/head17/phase6-third14 assumptions. -/
theorem right228_root22_head17_fourteen_derived_phase8_prefix
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14) :
    coeff (R 8) 1=3 ∧ coeff (R 8) 2=9 := by
  have second := right228_root22_head17_fourteen_forces_second_three
    R h hw W hroot head8 fourteen
  have upper := right228_root22_head17_fourteen_phase8_third_le_ten
    R h hw W hroot head8 fourteen
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide : 3≤4) (hw p)
  have third := right228_phase8_17_3_third_eq_nine_of_le_ten
    R h hw3 head8 second.2.1 upper
  exact ⟨second.2.1,third⟩

/-- Existing root and fifth conclusions now have only the original
q14 premises. This composition does not count their earlier proofs
as new mathematical results. -/
theorem right228_root22_head17_fourteen_derived_root_constraints
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14) :
    (∃ T : List Nat,R 0=[2,2,7,16]++T ∧ 2≤T.length) ∧
    8≤(R 0).length ∧
    (coeff (R 0) 4=2 ∨ coeff (R 0) 4=4 ∨ coeff (R 0) 4=5 ∨
      coeff (R 0) 4=6 ∨ coeff (R 0) 4=11 ∨ coeff (R 0) 4=13 ∨
      coeff (R 0) 4=14 ∨ coeff (R 0) 4=15) := by
  have derived := right228_root22_head17_fourteen_derived_phase8_prefix
    R h hw W hroot head8 fourteen
  have root := right228_root22_head17_fourteen_root_prefix
    R h hw W hroot head8 fourteen derived.1 derived.2
  have width := right228_root22_head17_fourteen_root_width_ge_eight
    R h hw W hroot head8 fourteen derived.1 derived.2
  have fifth := right228_root22_head17_fourteen_fifth_options
    R h hw W hroot head8 fourteen derived.1 derived.2
  exact ⟨root.1,width,fifth⟩

/-- The actual phase12 prefix is constrained under the original q14
premises; its positive third bound comes from the existing shared-tail
forward theorem. -/
theorem right228_root22_head17_fourteen_derived_phase12_prefix
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
      1≤coeff (R 12) 2 ∧ coeff (R 12) 2≤6 := by
  have derived := right228_root22_head17_fourteen_derived_phase8_prefix
    R h hw W hroot head8 fourteen
  exact right228_root22_head17_fourteen_phase12_prefix20
    R h hw W hroot head8 fourteen derived.1 derived.2

end N76RightPhaseEightFourteenDerived
#print axioms N76RightPhaseEightFourteenDerived.right228_root22_head17_fourteen_derived_phase8_prefix
#print axioms N76RightPhaseEightFourteenDerived.right228_root22_head17_fourteen_derived_root_constraints
#print axioms N76RightPhaseEightFourteenDerived.right228_root22_head17_fourteen_derived_phase12_prefix
