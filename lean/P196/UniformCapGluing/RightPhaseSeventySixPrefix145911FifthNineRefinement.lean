import P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineStrip
import P196.UniformCapGluing.RightPhaseEightyFourPrefix223Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Thin actual76 application of the retained complete same-row strip and the
new original84 third3 exclusion. It retains independent width derivation
and forces the surviving original84 third4 branch; no complete D4 cut.
All copied support and earlier physical stream receive zero repeated credit.
-/
namespace N76RightPhaseSeventySixPrefix145911FifthNineRefinement
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

theorem right228_phase76_prefix145911_fifth77_nine_refinement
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
  E 83=1 ∧ G 78+G 79=1 ∧ 9≤F 83 ∧ F 83≤12 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3≤6 := by
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  change E 83=1 ∧ G 78+G 79=1 ∧ 9≤F 83 ∧ F 83≤12 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3≤6
  have strip :=
    N76RightPhaseSeventySixPrefix145911FifthNineStrip.right228_phase76_prefix145911_fifth77_nine_strip
      R h a76 b76 c76 d76 f77 g77
  rcases strip with ⟨hw5,gsum,_f78,_f79,_d80,_d81,_e81,_d82,_d83,
    _f80,_f81,_f82,f83eq,a84,b84,c84,_c84cases,fourth84⟩
  change G 78+G 79≤1 at gsum
  change F 83=7+4*G 78+2*G 79+G 81 at f83eq
  change coeff (R 84) 2=3+E 83 at c84
  change coeff (R 84) 3=(F 83+1)%10+(F 83+G 83)%10 at fourth84
  have e83b : E 83≤1 := actual_suffix_bound R h (83 : Fin 228) 4
  have g81b : G 81≤1 := actual_suffix_bound R h (81 : Fin 228) 5
  have g83b : G 83≤1 := actual_suffix_bound R h (83 : Fin 228) 5
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have e83one : E 83=1 := by
    have cases83 : E 83=0 ∨ E 83=1 := by omega
    rcases cases83 with he|he
    · have third3 : coeff (R 84) 2=3 := by omega
      exact False.elim
        (N76RightPhaseEightyFourPrefix223Cut.right228_phase84_prefix223_impossible
          R h hw4 a84 b84 third3)
    · exact he
  have exit83 : E 83=(F 83+G 83)/10 :=
    fifth_exit (R 83) (hw5 (83 : Fin 228)) (tableFrame 7).highIn
  have tailLower : 10≤F 83+G 83 := by omega
  have sumone : G 78+G 79=1 := by omega
  have flo : 9≤F 83 := by omega
  have fhi : F 83≤12 := by omega
  have third4 : coeff (R 84) 2=4 := by omega
  have fourthSmall : coeff (R 84) 3≤6 := by
    have fc : F 83=9 ∨ F 83=10 ∨ F 83=11 ∨ F 83=12 := by omega
    have gc : G 83=0 ∨ G 83=1 := by omega
    rcases fc with hf|hf|hf|hf <;> rcases gc with hg|hg <;>
      rw [hf,hg] at fourth84 tailLower <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at fourth84 tailLower <;> omega
  exact ⟨e83one,sumone,flo,fhi,a84,b84,third4,fourthSmall⟩

#print axioms right228_phase76_prefix145911_fifth77_nine_refinement
end N76RightPhaseSeventySixPrefix145911FifthNineRefinement
