import P196.UniformCapGluing.RightPhaseSixtySixPrefix227Zero67Fourth
import P196.UniformCapGluing.RightPhaseSixtyNinePrefix161714Cut
import P196.UniformCapGluing.RightPhaseSixtyNinePrefix161715Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original66[2,2,7], actualK67=0 branch reaches actual69[16,17,C69].
The direct third14/15 exclusions leave only16/17/18 and sharpen the
original fourth-column correlation. No new physical projection is introduced.
-/
namespace N76RightPhaseSixtySixPrefix227Zero67Refined
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

theorem right228_phase66_prefix227_zero67_fourth_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=2)
    (c66 : coeff (R 66) 2=7)
    (k67zero : exitCarry ((R 67).drop 3).reverse (tableFrame 67).highIn=0) :
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (coeff (R 69) 2=16 ∨ coeff (R 69) 2=17 ∨ coeff (R 69) 2=18) ∧
    ((D 67=8 ∧ D 66=1+9*K 66 ∧ coeff (R 69) 2=16+E 67) ∨
     (D 67=9 ∧ D 66=2+9*K 66 ∧ E 67=0 ∧ coeff (R 69) 2=18)) := by
  let D := fun t : Nat => coeff (R t) 3
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  change (coeff (R 69) 2=16 ∨ coeff (R 69) 2=17 ∨ coeff (R 69) 2=18) ∧
    ((D 67=8 ∧ D 66=1+9*K 66 ∧ coeff (R 69) 2=16+E 67) ∨
     (D 67=9 ∧ D 66=2+9*K 66 ∧ E 67=0 ∧ coeff (R 69) 2=18))
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    have hp := hw p
    omega
  have base := N76RightPhaseSixtySixPrefix227Zero67Fourth.right228_phase66_prefix227_zero67_fourth_refinement
    R h hw a66 b66 c66 k67zero
  change D 67+9*K 66=D 66+7 ∧ 7≤D 67 ∧ D 67≤9 ∧
    D 68=2*D 67+E 67 ∧ K 68=1 ∧
    coeff (R 69) 0=16 ∧ coeff (R 69) 1=17 ∧
    coeff (R 69) 2=D 68 ∧ 14≤coeff (R 69) 2 ∧ coeff (R 69) 2≤18 ∧
    (D 66=0 ∨ D 66=1 ∨ D 66=2 ∨ D 66=10 ∨ D 66=11) at base
  rcases base with ⟨corr,d67lo,d67hi,d68eq,_k68one,a69,b69,c69eq,c69lo,c69hi,_d66cases⟩
  have not14 : coeff (R 69) 2≠14 := by
    intro hc
    exact N76RightPhaseSixtyNinePrefix161714Cut.right228_phase69_prefix161714_impossible
      R h hw3 a69 b69 hc
  have not15 : coeff (R 69) 2≠15 := by
    intro hc
    exact N76RightPhaseSixtyNinePrefix161715Cut.right228_phase69_prefix161715_impossible
      R h hw3 a69 b69 hc
  have lower : 16≤coeff (R 69) 2 := by omega
  have e67b : E 67≤1 := actual_suffix_bound R h (67 : Fin 228) 4
  have d67eight : 8≤D 67 := by omega
  refine ⟨by omega,?_⟩
  by_cases eight : D 67=8
  · exact Or.inl ⟨eight,by omega,by omega⟩
  · have nine : D 67=9 := by omega
    exact Or.inr ⟨nine,by omega,by omega,by omega⟩

end N76RightPhaseSixtySixPrefix227Zero67Refined
#print axioms N76RightPhaseSixtySixPrefix227Zero67Refined.right228_phase66_prefix227_zero67_fourth_cases
