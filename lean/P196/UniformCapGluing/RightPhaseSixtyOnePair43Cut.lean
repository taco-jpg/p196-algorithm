import P196.UniformCapGluing.RightPhaseSixtyOnePair46ThirdCut

/-!
Source-only and uncompiled. Original generic61[4,3] forces head66=1,
which contradicts the already reviewed moving68-collar theorem.
An original actual60[2,2,1] adapter supplies this forbidden pair.
This is used on the actual57 third12 zero-carry branch; no K57 value
is inferred without its explicit physical hypotheses.
Nine copied supports receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyOnePair43Cut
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

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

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

private theorem first_two_steps43
    (a62 b62 a63 b63 k61 k62 : Nat)
    (hk61 : k61≤1) (hk62 : k62≤1)
    (first61 : a62=(4+0)%10+(4+(3+k61)/10)%10)
    (second61 : b62=(3+(4+0)/10)%10+(3+k61)%10)
    (first62 : a63=(a62+0)%10+(8+(a62+(b62+k62)/10)/10)%10)
    (second62 : b63=(b62+(a62+0)/10)%10+(a62+(b62+k62)/10)%10) :
    a63=16 ∧ (b63=14 ∨ b63=15) := by
  have c61 : k61=0 ∨ k61=1 := by omega
  have c62 : k62=0 ∨ k62=1 := by omega
  rcases c61 with rfl|rfl <;> rcases c62 with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first61 second61
    subst a62
    subst b62
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first62 second62
    constructor <;> omega

private theorem third_step43
    (b63 a64 b64 k63 : Nat) (hk63 : k63≤1)
    (hb63 : b63=14 ∨ b63=15)
    (first63 : a64=(16+1)%10+(16+(b63+k63)/10)%10)
    (second63 : b64=(b63+(16+1)/10)%10+(b63+k63)%10) :
    a64=14 ∧ 9≤b64 ∧ b64≤12 := by
  have ck : k63=0 ∨ k63=1 := by omega
  rcases hb63 with rfl|rfl <;> rcases ck with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first63 second63
    omega

theorem prefix_orbit_phase61_pair43_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a61 : (A (61 : Fin 228) : Nat)=4)
    (b61 : (B (61 : Fin 228) : Nat)=3) : False := by
  have e61 := h (61 : Fin 228)
  change LocalEdge false false 4 (A 61) (B 61) (A 62) (B 62) at e61
  obtain ⟨k61,hk61,first61,second61,_collar61⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e61
  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,second62⟩ := high_arithmetic 8 _ _ _ _ e62
  simp only [a61,b61,Nat.reduceDiv] at first61 second61
  simp only [Nat.reduceDiv] at first62 second62
  obtain ⟨a63,b63⟩ := first_two_steps43 (A 62) (B 62) (A 63) (B 63)
    k61 k62 hk61 hk62 first61 second61 first62 second62
  clear e61 e62 first61 second61 first62 second62 _collar61

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  simp only [a63,Nat.reduceDiv] at first63 second63
  obtain ⟨a64,b64lower,b64upper⟩ := third_step43 (B 63) (A 64) (B 64)
    k63 hk63 b63 first63 second63
  clear e63 first63 second63 _collar63 a63 b63

  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,second64⟩ := high_arithmetic 14 _ _ _ _ e64
  simp only [a64,Nat.reduceDiv] at first64 second64
  have a65 : (A 65 : Nat)=10 := by omega
  have b65 : 4≤(B 65 : Nat) ∧ (B 65 : Nat)≤8 := by omega

  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,first65,_second65,_collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  have q65 : ((B 65 : Nat)+k65)/10=0 := by omega
  have a66 : (A 66 : Nat)=1 := by
    simpa only [a65,q65,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first65
  exact N76RightPhaseSixtyOnePair46ThirdCut.prefix_orbit_phase66_head_one_impossible
    A B h a66

theorem right228_phase60_prefix221_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=2)
    (c60 : coeff (R 60) 2=1) : False := by
  let T : List Nat := (R 60).drop 3
  let K : Nat := exitCarry T.reverse (tableFrame 60).highIn
  have hk : K≤1 := actual_suffix_bound R h (60 : Fin 228) 3
  have q : (1+K)/10=0 := by omega
  have row60 := split_three (R 60) (hw (60 : Fin 228))
  rw [a60,b60,c60] at row60
  change R 60=2::2::1::T at row60
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 3<([4,4]++R (61 : Nat)).length := by
    have width : 3≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first61 := actual_high_value (tableFrame 60) [2,2] (1::T)
    ([4,4]++R 61) 2 2 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit] at first61
  change highPairValue 2 2 0 ((1+K)/10)=coeff (R 61) 0 at first61
  have head61 : coeff (R 61) 0=4 := by
    simpa only [q,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] T
    ([4,4]++R 61) 2 1 0 2 4 3 rfl rfl target61 edge60
  change highPairValue 2 1 0 K=coeff (R 61) 1 at second61
  have next61 : coeff (R 61) 1=3 := by
    simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap61 : (capA 0 R ret (61 : Fin 228) : Nat)=4 := by
    change (R 61).headD 0=4
    simpa only [coeff_zero] using head61
  have secondCap61 : (capB 0 R ret (61 : Fin 228) : Nat)=3 := by
    change (R 61).tail.headD 0=3
    simpa only [coeff_one] using next61
  exact prefix_orbit_phase61_pair43_impossible
    (capA 0 R ret) (capB 0 R ret) orbit cap61 secondCap61


end N76RightPhaseSixtyOnePair43Cut

#print axioms N76RightPhaseSixtyOnePair43Cut.prefix_orbit_phase61_pair43_impossible
#print axioms N76RightPhaseSixtyOnePair43Cut.right228_phase60_prefix221_impossible
