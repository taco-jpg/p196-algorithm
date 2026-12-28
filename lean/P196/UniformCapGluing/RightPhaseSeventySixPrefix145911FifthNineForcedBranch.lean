import P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineRefinement
import P196.UniformCapGluing.RightPhaseEightyFourPrefix224SmallFourthCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Thin composition of the exact original84 third3 and third4/small-fourth cuts.
The retained original76 strip supplies every actual carry and independent width.
This exposes the forced original84 fourth5/6 branch and its earlier fifth stream;
it does not claim that the remaining branch is impossible.
Copied support, previous cuts and existing rank classification receive zero credit.
-/
namespace N76RightPhaseSeventySixPrefix145911FifthNineForcedBranch
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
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

theorem right228_phase76_prefix145911_fifth77_nine_forced_branch
    (R : Nat → List Nat) (h : Right228 R 0)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11)
    (f77 : coeff (R 77) 4=9)
    (g77 : exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=1) :
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,5≤(R p).length) ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    F 78=9 ∧ F 79=14 ∧ F 80=8 ∧ F 81=12 ∧ F 82=6 ∧ F 83=12 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (coeff (R 84) 3=5 ∨ coeff (R 84) 3=6) := by
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,5≤(R p).length) ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    F 78=9 ∧ F 79=14 ∧ F 80=8 ∧ F 81=12 ∧ F 82=6 ∧ F 83=12 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (coeff (R 84) 3=5 ∨ coeff (R 84) 3=6)
  have strip :=
    N76RightPhaseSeventySixPrefix145911FifthNineStrip.right228_phase76_prefix145911_fifth77_nine_strip
      R h a76 b76 c76 d76 f77 g77
  rcases strip with ⟨hw5,_gsum,f78,f79,_d80,_d81,_e81,_d82,_d83,
    f80,f81,f82,f83,_a84,_b84,_c84,_c84cases,fourth84⟩
  change F 78=9 at f78
  change F 79=13+G 78 at f79
  change F 80=6+2*G 78+G 79 at f80
  change F 81=10+2*G 78+G 79 at f81
  change F 82=1+4*G 78+2*G 79+G 81 at f82
  change F 83=7+4*G 78+2*G 79+G 81 at f83
  change coeff (R 84) 3=(F 83+1)%10+(F 83+G 83)%10 at fourth84
  have refined :=
    N76RightPhaseSeventySixPrefix145911FifthNineRefinement.right228_phase76_prefix145911_fifth77_nine_refinement
      R h a76 b76 c76 d76 f77 g77
  rcases refined with ⟨e83one,gsumone,flo,fhi,a84,b84,c84,d84hi⟩
  change E 83=1 at e83one
  change G 78+G 79=1 at gsumone
  change 9≤F 83 at flo
  change F 83≤12 at fhi
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have notSmall : ¬ coeff (R 84) 3≤4 := by
    intro hd
    exact N76RightPhaseEightyFourPrefix224SmallFourthCut.right228_phase84_prefix224_small_fourth_impossible
      R h hw4 a84 b84 c84 hd
  have d84lo : 5≤coeff (R 84) 3 := by omega
  have g81b : G 81≤1 := actual_suffix_bound R h (81 : Fin 228) 5
  have g83b : G 83≤1 := actual_suffix_bound R h (83 : Fin 228) 5
  have f83twelve : F 83=12 := by
    have fc : F 83=9 ∨ F 83=10 ∨ F 83=11 ∨ F 83=12 := by omega
    have gc : G 83=0 ∨ G 83=1 := by omega
    rcases fc with hf|hf|hf|hf <;> rcases gc with hg|hg <;>
      rw [hf,hg] at fourth84 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at fourth84 <;> omega
  have g78one : G 78=1 := by omega
  have g79zero : G 79=0 := by omega
  have g81one : G 81=1 := by omega
  have f79fourteen : F 79=14 := by omega
  have f80eight : F 80=8 := by omega
  have f81twelve : F 81=12 := by omega
  have f82six : F 82=6 := by omega
  have remainder83 : (12+G 83)%10=2+G 83 := by omega
  rw [f83twelve,remainder83] at fourth84
  have d84eq : coeff (R 84) 3=5+G 83 := by
    simp only [Nat.reduceAdd,Nat.reduceMod] at fourth84
    omega
  have d84cases : coeff (R 84) 3=5 ∨ coeff (R 84) 3=6 := by omega
  exact ⟨hw5,g78one,g79zero,g81one,e83one,f78,f79fourteen,f80eight,
    f81twelve,f82six,f83twelve,a84,b84,c84,d84eq,d84cases⟩

#print axioms right228_phase76_prefix145911_fifth77_nine_forced_branch
end N76RightPhaseSeventySixPrefix145911FifthNineForcedBranch
