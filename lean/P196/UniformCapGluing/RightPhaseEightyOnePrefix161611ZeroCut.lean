import P196.UniformCapGluing.RightPhaseEightyFourPrefix117Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original81[16,16,11] cannot have zero reverse exit after its third
coefficient. Exact original81--83 projections give82[14,14,3],83[10,10,8],
and84[1,17+K83]; both binary K83 cases are excluded by the pending
original84 prefix117/118 cut. Empty drop3 tails remain allowed.
Seven exact routine support copies receive zero repeated credit.
-/
namespace N76RightPhaseEightyOnePrefix161611ZeroCut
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

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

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

theorem right228_phase81_prefix161611_zero_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a81 : coeff (R 81) 0=16) (b81 : coeff (R 81) 1=16)
    (c81 : coeff (R 81) 2=11)
    (zero81 : exitCarry ((R 81).drop 3).reverse (tableFrame 5).highIn=0) :
    False := by
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  change K 81=0 at zero81
  have k82b : K 82≤1 := actual_suffix_bound R h (82 : Fin 228) 3
  have k83b : K 83≤1 := actual_suffix_bound R h (83 : Fin 228) 3

  have row81 := split_three (R 81) (hw (81 : Fin 228))
  rw [a81,b81,c81] at row81
  change R 81=16::16::11::S 81 at row81
  have edge81 := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81
  rw [row81] at edge81
  have out82 := low_three (tableFrame 5) 16 16 16 11 1 7 14
    (S 81) (R 82) rfl rfl (hw (82 : Fin 228)) edge81
  change lowJointValue 16 16 1 ((11+K 81)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 16 11 1 (K 81)=
      (coeff (R 82) 1,coeff (R 82) 2) at out82
  rw [zero81] at out82
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=14 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.1).symm
  have c82 : coeff (R 82) 2=3 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.2).symm
  clear row81 edge81 out82

  have row82 := split_three (R 82) (hw (82 : Fin 228))
  rw [a82,b82,c82] at row82
  change R 82=14::14::3::S 82 at row82
  have edge82 := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82
  rw [row82] at edge82
  have out83 := high_three (tableFrame 6) 14 14 14 3 1 5 10
    (S 82) (R 83) rfl rfl (hw (83 : Fin 228)) edge82
  change highPairValue 14 14 1 ((14+(3+K 82)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((3+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue 14 3 1 (K 82)=coeff (R 83) 2 at out83
  have q82zero : (3+K 82)/10=0 := by omega
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,q82zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=10 := by
    simpa only [highPairValue,q82zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.1.symm
  have c83 : coeff (R 83) 2=8 := by
    simpa only [highPairValue,q82zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.2.symm
  clear row82 edge82 out83

  have row83 := split_three (R 83) (hw (83 : Fin 228))
  rw [a83,b83,c83] at row83
  change R 83=10::10::8::S 83 at row83
  have edge83 := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83
  rw [row83] at edge83
  have target84 : 3<([2,2]++R (84 : Nat)).length := by
    have width : 3≤(R (84 : Nat)).length := hw (84 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    (S 83) ([2,2]++R 84) 10 8 1 1 2 2
    rfl rfl target84 edge83
  change lowJointValue 10 8 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  have q83zero : (8+K 83)/10=0 := by omega
  have a84 : coeff (R 84) 0=1 := by
    simpa only [lowJointValue,q83zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair84).symm
  have b84 : coeff (R 84) 1=17 ∨ coeff (R 84) 1=18 := by
    have cases83 : K 83=0 ∨ K 83=1 := by omega
    have second84 := congrArg Prod.snd pair84
    rcases cases83 with hk|hk <;> rw [hk] at second84 <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        at second84 <;> omega
  exact N76RightPhaseEightyFourPrefix117Cut.right228_phase84_prefix117_118_impossible
    R h hw a84 b84

#print axioms right228_phase81_prefix161611_zero_impossible
end N76RightPhaseEightyOnePrefix161611ZeroCut
