import P196.UniformCapGluing.RightPhaseSixtySixSecondOneThreeCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
An original phase66 first coefficient2 and odd third coefficient force
the actual same-row phase65 drop3 reverse exit to be zero.
The low65 collar is retained when recovering its physical predecessor.
Generic prefix witness k and actual suffix carry K are not identified.
Ten exact routine support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtySixHeadTwoOddThirdCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem low_head_two_predecessor (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hhead : (a+1)%10+(a+(b+k)/10)%10=2)
    (hcollar : (10+(a+(b+k)/10)/10)%10=1) :
    a=10 ∧ 9≤b := by
  have qcases : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  rcases qcases with q|q
  · rw [q] at hhead hcollar
    simp only [Nat.add_zero] at hhead hcollar
    omega
  · rw [q] at hhead hcollar
    constructor <;> omega

private theorem doubled_remainder_not_odd (c v : Nat)
    (hv : (c+1)%10+(c+1)%10=v) (ho : v%2=1) : False := by
  omega

theorem right228_phase66_head2_odd_third_zero65
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2)
    (odd66 : coeff (R 66) 2%2=1) :
    exitCarry ((R 65).drop 3).reverse (tableFrame 65).highIn=0 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have capA66 : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
    change (R 66).headD 0=2
    simpa only [coeff_zero] using a66
  have e65 := orbit (65 : Fin 228)
  change LocalEdge false false 10
    (capA 0 R ret 65) (capB 0 R ret 65)
    (capA 0 R ret 66) (capB 0 R ret 66) at e65
  obtain ⟨k,hk,first65,_second65,collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  have ca65b : (capA 0 R ret (65 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (capA 0 R ret 65).isLt
  have cb65b : (capB 0 R ret (65 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (capB 0 R ret 65).isLt
  have predecessor := low_head_two_predecessor
    (capA 0 R ret 65) (capB 0 R ret 65) k ca65b cb65b hk
    (by simpa only [capA66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first65.symm)
    (by simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using collar65)
  have a65 : coeff (R 65) 0=10 := by
    have ha := predecessor.1
    change (R 65).headD 0=10 at ha
    simpa only [coeff_zero] using ha
  have b65lo : 9≤coeff (R 65) 1 := by
    have hb := predecessor.2
    change 9≤(R 65).tail.headD 0 at hb
    simpa only [coeff_one] using hb
  have b65hi : coeff (R 65) 1≤18 := by
    change (R 65).tail.headD 0≤18 at cb65b
    simpa only [coeff_one] using cb65b
  let B := coeff (R 65) 1
  let C := coeff (R 65) 2
  let S := (R 65).drop 3
  let K := exitCarry S.reverse (tableFrame 65).highIn
  have k65bound : K≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have row65 := split_three (R 65) (hw (65 : Fin 228))
  rw [a65] at row65
  change R 65=10::B::C::S at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 B C 1 1 2
    S (R 66) rfl rfl (hw (66 : Fin 228)) edge65
  have third66 := congrArg Prod.snd out66.2
  change (C+(B+1)/10)%10+(C+K)%10=coeff (R 66) 2 at third66
  have left65 : (B+1)/10=1 := by
    change 9≤B at b65lo
    change B≤18 at b65hi
    omega
  rw [left65] at third66
  change K=0
  have kcases : K=0 ∨ K=1 := by omega
  rcases kcases with zero|one
  · exact zero
  · rw [one] at third66
    exact False.elim (doubled_remainder_not_odd C (coeff (R 66) 2) third66 odd66)

end N76RightPhaseSixtySixHeadTwoOddThirdCarry
#print axioms N76RightPhaseSixtySixHeadTwoOddThirdCarry.right228_phase66_head2_odd_third_zero65
