import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original72 prefix[2,6,15,9], with both actual drop-four
reverse exits at72 and73 equal to one, forces fifth72=18, fifth73=9
and the actual drop-five exit at73 equal to one. Width five is derived
from the high-zero target exit and existing exact width conservation;
no width or independent-tail carry premise is added.
Five copied routine supports and existing width transport receive
zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyTwoPrefix26159FifthDescent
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

theorem right228_phase72_prefix26159_double_one_fifth
    (R : Nat → List Nat) (h : Right228 R 0)
    (a72 : coeff (R 72) 0=2) (b72 : coeff (R 72) 1=6)
    (c72 : coeff (R 72) 2=15) (d72 : coeff (R 72) 3=9)
    (e72 : exitCarry ((R 72).drop 4).reverse (tableFrame 72).highIn=1)
    (e73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1) :
    (∀ p : Fin 228,5≤(R p).length) ∧
    coeff (R 72) 4=18 ∧ coeff (R 73) 4=9 ∧
    exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1 := by
  let A := fun t : Nat => coeff (R t) 4
  let F := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have width73 : 5≤(R 73).length := by
    cases ht : (R 73).drop 4 with
    | nil =>
        have impossible := e73
        change exitCarry ((R 73).drop 4).reverse 0=1 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (73 : Fin 228) 5 width73
  have q72 : (A 72+F 72)/10=1 := by
    have rel := fifth_exit (R 72) (hw5 (72 : Fin 228)) (tableFrame 72).highIn
    change exitCarry ((R 72).drop 4).reverse (tableFrame 72).highIn=
      (A 72+F 72)/10 at rel
    exact rel.symm.trans e72
  have q73 : (A 73+F 73)/10=1 := by
    have rel := fifth_exit (R 73) (hw5 (73 : Fin 228)) (tableFrame 73).highIn
    change exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=
      (A 73+F 73)/10 at rel
    exact rel.symm.trans e73
  have f72b : F 72≤1 := actual_suffix_bound R h (72 : Fin 228) 5
  have f73b : F 73≤1 := actual_suffix_bound R h (73 : Fin 228) 5
  have row72 := split_five (R 72) (hw5 (72 : Fin 228))
  rw [a72,b72,c72,d72] at row72
  change R 72=2::6::15::9::A 72::(R 72).drop 5 at row72
  have mem72 : A 72∈R 72 := by rw [row72]; simp
  have a72b : A 72≤18 := (h 72 (by decide)).1 (A 72) (by simp [mem72])
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have target73 : 6<([4,4]++R (73 : Nat)).length := by
    have width : 5≤(R (73 : Nat)).length := hw5 (73 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fifth73 := actual_high_value (tableFrame 72) [2,2,2,6,15]
    ((R 72).drop 5) ([4,4]++R 73) 9 (A 72) 0 2 4 6
    rfl rfl target73 edge72
  change highPairValue 9 (A 72) 1 (F 72)=A 73 at fifth73
  change (A 72+1)%10+(9+(A 72+F 72)/10)%10=A 73 at fifth73
  rw [q72] at fifth73
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at fifth73
  have residueBound : (A 72+1)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have selected73 : A 73=9 := by omega
  have carry73 : F 73=1 := by omega
  have selected72 : A 72=18 := by omega
  exact ⟨hw5,selected72,selected73,carry73⟩

#print axioms right228_phase72_prefix26159_double_one_fifth
end N76RightPhaseSeventyTwoPrefix26159FifthDescent
