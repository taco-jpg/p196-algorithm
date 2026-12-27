import P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOnePredecessor
import P196.UniformCapGluing.RightPhaseSeventyTwoPrefix261549ZeroChainCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
In the original71 fourth-one branch with actual drop4 exits1 at71/73/75,
the actual drop5 exit at73 must be1. The complete predecessor API forces
fifth72=9 and drop5 exit72=0; its original high inlet1 forces width6.
The actual71 projection supplies the unchanged original72 prefix[2,6,15,4,9].
The new72 conditional strip then excludes the zero73 branch.
Eight exact routine support copies receive zero repeated credit.
-/
namespace N76RightPhaseSeventyOneFourthOneTripleOneZero73Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem low_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+k)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue b c (exitCarry [u,u,a] l) k=
      (coeff Z 1,coeff Z 2) := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=0+3 from rfl))
    bound he
  rw [reverse_exit] at h0
  exact ⟨h0,h1⟩

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

theorem right228_phase71_fourth_one_triple_one_no_zero73
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1)
    (zeroG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=0) :
    False := by
  have prior :=
    N76RightPhaseSeventyOneFourthOneTripleOnePredecessor.right228_phase71_fourth_one_triple_one_complete_predecessor
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75
  rcases prior with ⟨_hw5,_,_,f72,g72,_⟩
  have width72 : 6≤(R 72).length := by
    cases ht : (R 72).drop 5 with
    | nil =>
        have impossible := g72
        change exitCarry ((R 72).drop 5).reverse 1=0 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (72 : Fin 228) 6 width72
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have zero71 :
      exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn=0 := by
    simpa only [d71,oneE71,Nat.reduceAdd,Nat.reduceDiv]
      using fourth_exit (R 71) (hw (71 : Fin 228)) (tableFrame 71).highIn
  have row71three := split_three (R 71) (hw3 (71 : Fin 228))
  rw [a71,b71,c71] at row71three
  have edge71three := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71three
  rw [row71three] at edge71three
  have out72 := low_three (tableFrame 71) 10 10 12 17 1 1 2
    ((R 71).drop 3) (R 72) rfl rfl (hw3 (72 : Fin 228)) edge71three
  change lowJointValue 10 12 1
      ((17+exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 12 17 1
      (exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn)=
      (coeff (R 72) 1,coeff (R 72) 2) at out72
  rw [zero71] at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have b72 : coeff (R 72) 1=6 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out72.1).symm
  have c72 : coeff (R 72) 2=15 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out72.2).symm
  clear row71three edge71three out72
  have row71four := split_four (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71,d71] at row71four
  have edge71four := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71four
  rw [row71four] at edge71four
  have fourth72 := congrArg Prod.snd
    (actual_low_value (tableFrame 71) [10,10,10,12]
      ((R 71).drop 4) ([2,2]++R 72) 17 1 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 72) (hw (72 : Fin 228))) edge71four)
  change lowPairValue 17 1 1
    (exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn)=
      coeff (R 72) 3 at fourth72
  have d72 : coeff (R 72) 3=4 := by
    simpa only [lowPairValue,oneE71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth72.symm
  exact N76RightPhaseSeventyTwoPrefix261549ZeroChainCut.right228_phase72_prefix261549_zero_chain_impossible
    R h hw6 a72 b72 c72 d72 f72 g72 zeroG73 oneE75

theorem right228_phase71_fourth_one_triple_one_drop5_seventythree_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1 := by
  have bound :
      exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn≤1 :=
    actual_suffix_bound R h (73 : Fin 228) 5
  have cases73 :
      exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=0 ∨
      exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1 := by omega
  rcases cases73 with zero|one
  · exact False.elim (right228_phase71_fourth_one_triple_one_no_zero73
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75 zero)
  · exact one

#print axioms right228_phase71_fourth_one_triple_one_no_zero73
#print axioms right228_phase71_fourth_one_triple_one_drop5_seventythree_one
end N76RightPhaseSeventyOneFourthOneTripleOneZero73Cut
