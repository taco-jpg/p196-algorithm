import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
At the original78 row, prefix[2,6,9,18,9] and both actual drop-five
reverse exits at78 and79 equal to one force sixth78=18, sixth79=9
and the actual drop-six exit at79 equal to one. Width six is derived
from the high-zero target exit and exact width conservation.
The physical clock is78/79, tableFrame2/3; the source high inlet is1
and the target high inlet is0. No independent-tail carry is substituted.
The existing phase72 descent is a proof pattern, not a phase reindexing
of a physical cap. Copied supports and width transport earn zero new credit.
-/
namespace N76RightPhaseSeventyEightPrefix269189SixthDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have tail : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [tail,reverse_exit]

theorem right228_phase78_prefix269189_double_one_sixth
    (R : Nat → List Nat) (h : Right228 R 0)
    (a78 : coeff (R 78) 0=2) (b78 : coeff (R 78) 1=6)
    (c78 : coeff (R 78) 2=9) (d78 : coeff (R 78) 3=18)
    (f78 : coeff (R 78) 4=9)
    (e78 : exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=1)
    (e79 : exitCarry ((R 79).drop 5).reverse (tableFrame 3).highIn=1) :
    (∀ p : Fin 228,6≤(R p).length) ∧
    coeff (R 78) 5=18 ∧ coeff (R 79) 5=9 ∧
    exitCarry ((R 79).drop 6).reverse (tableFrame 3).highIn=1 := by
  let A := fun t : Nat => coeff (R t) 5
  let F := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  have width79 : 6≤(R 79).length := by
    cases ht : (R 79).drop 5 with
    | nil =>
        have impossible := e79
        change exitCarry ((R 79).drop 5).reverse 0=1 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (79 : Fin 228) 6 width79
  have q78 : (A 78+F 78)/10=1 := by
    have rel := sixth_exit (R 78) (hw6 (78 : Fin 228)) (tableFrame 2).highIn
    change exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=
      (A 78+F 78)/10 at rel
    exact rel.symm.trans e78
  have q79 : (A 79+F 79)/10=1 := by
    have rel := sixth_exit (R 79) (hw6 (79 : Fin 228)) (tableFrame 3).highIn
    change exitCarry ((R 79).drop 5).reverse (tableFrame 3).highIn=
      (A 79+F 79)/10 at rel
    exact rel.symm.trans e79
  have f78b : F 78≤1 := actual_suffix_bound R h (78 : Fin 228) 6
  have f79b : F 79≤1 := actual_suffix_bound R h (79 : Fin 228) 6
  have row78 := split_six (R 78) (hw6 (78 : Fin 228))
  rw [a78,b78,c78,d78,f78] at row78
  change R 78=2::6::9::18::9::A 78::(R 78).drop 6 at row78
  have mem78 : A 78∈R 78 := by rw [row78]; simp
  have a78b : A 78≤18 := (h 78 (by decide)).1 (A 78) (by simp [mem78])
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have target79 : 7<([4,4]++R (79 : Nat)).length := by
    have width : 6≤(R (79 : Nat)).length := hw6 (79 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have sixth79 := actual_high_value (tableFrame 2) [2,2,2,6,9,18]
    ((R 78).drop 6) ([4,4]++R 79) 9 (A 78) 0 2 4 7
    rfl rfl target79 edge78
  change highPairValue 9 (A 78) 1 (F 78)=A 79 at sixth79
  change (A 78+1)%10+(9+(A 78+F 78)/10)%10=A 79 at sixth79
  rw [q78] at sixth79
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at sixth79
  have residueBound : (A 78+1)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have selected79 : A 79=9 := by omega
  have carry79 : F 79=1 := by omega
  have selected78 : A 78=18 := by omega
  exact ⟨hw6,selected78,selected79,carry79⟩

#print axioms right228_phase78_prefix269189_double_one_sixth
end N76RightPhaseSeventyEightPrefix269189SixthDescent
