import P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217FourthOneOptions
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147UpperThirdCarries

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
This thin consequence retains the original71 fourth-one family with
actual drop4 exit E71=1. It transfers the correlated original76--79
upper-third restrictions without choosing independent suffix carries.
The original71 options and the actual77/78 projection proof are reused.
-/
namespace N76RightPhaseSeventyOnePrefix101217FourthOneOneRefinement
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem right228_phase71_prefix101217_fourth_one_one71_late_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 :
      exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1) :
    let C := fun t : Nat => coeff (R t) 2
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    coeff (R 76) 0=14 ∧ coeff (R 76) 1=7 ∧
      C 76=13+2*E 73+E 75 ∧ K 73=1 ∧ K 74=0 ∧ K 75=0 ∧
      Q 76=1 ∧ Q 77=1 ∧ Q 79=1 ∧
      C 77+2=C 76 ∧ C 78+23=2*C 76+K 77 ∧
      C 79=C 78%10+6+Q 78 ∧
      (E 73=0 → E 75=0 → K 77=0 → K 79=1 ∧ C 78=3 ∧ C 79=9) ∧
      (E 73=1 → E 75=1 →
        K 77=0 ∧ C 78=9 ∧ Q 78=K 78 ∧ C 79=15+K 78) := by
  let D := fun t : Nat => coeff (R t) 3
  let C := fun t : Nat => coeff (R t) 2
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let Q := fun t : Nat =>
    exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
  change E 71=1 at oneE71
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have eb (t : Fin 228) : E t≤1 := by
    have hb : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.bounded ((R t).drop 4).reverse := by
      intro x hx
      have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
      exact (h t t.isLt).1 x (by simp [hm])
    exact exit_bound _ _
      (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb
  have e73b : E 73≤1 := eb (73 : Fin 228)
  have e75b : E 75≤1 := eb (75 : Fin 228)
  have prior :=
    N76RightPhaseSeventyOnePrefix101217FourthOneOptions.right228_phase71_prefix101217_fourth_one_options
      R h hw a71 b71 c71 d71
  change coeff (R 76) 0=14 ∧ coeff (R 76) 1=6+E 71 ∧
    K 73=E 71 ∧ K 73+K 75=1 ∧
    ((E 71=0 ∧ E 73=0 ∧ D 72=3 ∧ D 73=9 ∧ D 74=9 ∧
        D 75=13+E 74 ∧ K 74=E 74 ∧
        C 76=7+2*E 74+E 75 ∧ E 74+E 75≤1) ∨
     (E 71=1 ∧ D 72=4 ∧ D 73=10 ∧ D 74=1+E 73 ∧
        D 75=6+E 73 ∧ K 74=0 ∧ C 76=13+2*E 73+E 75)) at prior
  rcases prior with ⟨a76,b76,k73,total,cases⟩
  have b76seven : coeff (R 76) 1=7 := by omega
  rcases cases with zero_family|one_family
  · have zero : E 71=0 := zero_family.1
    omega
  · rcases one_family with ⟨_,_,_,_,_,k74,c76⟩
    have k73one : K 73=1 := by omega
    have k75zero : K 75=0 := by omega
    have c76lo : 13≤C 76 := by omega
    have c76hi : C 76≤16 := by omega
    have late :=
      N76RightPhaseSeventySixPrefix147UpperThirdCarries.right228_phase76_prefix147_upper_third_carry_refinement
        R h hw3 a76 b76seven c76lo c76hi
    change Q 76=1 ∧ Q 77=1 ∧ Q 79=1 ∧
      C 77+2=C 76 ∧ C 78+23=2*C 76+K 77 ∧
      C 79=C 78%10+6+Q 78 ∧
      (C 76=13 → K 77=0 → K 79=1 ∧ C 78=3 ∧ C 79=9) ∧
      (C 76=16 → K 77=0 ∧ C 78=9 ∧ Q 78=K 78 ∧ C 79=15+K 78) at late
    rcases late with ⟨q76,q77,q79,c77,c78,c79,thirteen,sixteen⟩
    have endpoint13 :
        E 73=0 → E 75=0 → K 77=0 → K 79=1 ∧ C 78=3 ∧ C 79=9 := by
      intro e73 e75 k77
      have hc : C 76=13 := by omega
      exact thirteen hc k77
    have endpoint16 : E 73=1 → E 75=1 →
        K 77=0 ∧ C 78=9 ∧ Q 78=K 78 ∧ C 79=15+K 78 := by
      intro e73 e75
      have hc : C 76=16 := by omega
      exact sixteen hc
    exact ⟨a76,b76seven,c76,k73one,k74,k75zero,
      q76,q77,q79,c77,c78,c79,endpoint13,endpoint16⟩

#print axioms right228_phase71_prefix101217_fourth_one_one71_late_carries
end N76RightPhaseSeventyOnePrefix101217FourthOneOneRefinement
