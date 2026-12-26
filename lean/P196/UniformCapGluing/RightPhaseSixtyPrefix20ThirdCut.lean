import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection

/-!
Source-only continuation at the original stationary61--67 and moving68 clock.
The generic phase61 pairs [2,3], [2,4], [2,8] and [2,9] are incompatible
with the original moving68 collar. A physical moving60 adapter excludes
seven third coefficients when its actual first pair is [2,0].
Only independent width-three hypotheses are used. Physical suffix exits
retain their original inlet; no generic witness is identified with them.
Copied support declarations receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyPrefix20ThirdCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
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

private theorem first_two_steps
    (b a62 b62 a63 b63 k61 k62 : Nat)
    (hk61 : k61≤1) (hk62 : k62≤1)
    (hb : b=3 ∨ b=4 ∨ b=8 ∨ b=9)
    (first61 : a62=(2+0)%10+(2+(b+k61)/10)%10)
    (second61 : b62=(b+(2+0)/10)%10+(b+k61)%10)
    (first62 : a63=(a62+0)%10+(8+(a62+(b62+k62)/10)/10)%10)
    (second62 : b63=(b62+(a62+0)/10)%10+(a62+(b62+k62)/10)%10) :
    (a63=12 ∨ a63=13) ∧ 10≤b63 := by
  have c61 : k61=0 ∨ k61=1 := by omega
  have c62 : k62=0 ∨ k62=1 := by omega
  rcases hb with rfl|rfl|rfl|rfl <;>
    rcases c61 with rfl|rfl <;> rcases c62 with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first61 second61
    subst a62
    subst b62
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first62 second62
    constructor <;> omega

/-- Four phase61 second values force a violation of the original moving68 collar. -/
theorem prefix_orbit_phase61_two_second_four_values_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a61 : (A (61 : Fin 228) : Nat)=2)
    (b61 : (B (61 : Fin 228) : Nat)=3 ∨ (B 61 : Nat)=4 ∨
      (B 61 : Nat)=8 ∨ (B 61 : Nat)=9) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e61 := h (61 : Fin 228)
  change LocalEdge false false 4 (A 61) (B 61) (A 62) (B 62) at e61
  obtain ⟨k61,hk61,first61,second61,_collar61⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e61
  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,second62⟩ := high_arithmetic 8 _ _ _ _ e62
  simp only [a61,Nat.reduceDiv] at first61 second61
  simp only [Nat.reduceDiv] at first62 second62
  obtain ⟨a63,b63⟩ := first_two_steps (B 61) (A 62) (B 62) (A 63) (B 63)
    k61 k62 hk61 hk62 b61 first61 second61 first62 second62
  clear e61 e62 first61 second61 first62 second62 _collar61

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,_second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  have q63 : ((B 63 : Nat)+k63)/10=1 := by
    have bb := boundB 63
    omega
  have a64 : (A 64 : Nat)=6 ∨ (A 64 : Nat)=8 := by
    rcases a63 with a|a <;>
      simp only [a,q63,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first63 <;> omega
  clear e63 first63 _second63 _collar63 a63 b63

  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,_second64⟩ := high_arithmetic 14 _ _ _ _ e64
  have q64 : ((B 64 : Nat)+k64)/10=0 ∨ ((B 64 : Nat)+k64)/10=1 := by
    have bb := boundB 64
    omega
  have a65 : (A 65 : Nat)=11 ∨ (A 65 : Nat)=13 := by
    rcases a64 with a|a <;> rcases q64 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first64 <;> omega
  clear e64 first64 _second64 a64

  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,first65,_second65,_collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  have q65 : ((B 65 : Nat)+k65)/10=0 ∨ ((B 65 : Nat)+k65)/10=1 := by
    have bb := boundB 65
    omega
  have a66 : (A 66 : Nat)=3 ∨ (A 66 : Nat)=4 ∨
      (A 66 : Nat)=7 ∨ (A 66 : Nat)=8 := by
    rcases a65 with a|a <;> rcases q65 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first65 <;> omega
  clear e65 first65 _second65 _collar65 a65

  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,_second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : ((B 66 : Nat)+k66)/10=0 ∨ ((B 66 : Nat)+k66)/10=1 := by
    have bb := boundB 66
    omega
  have a67 : (A 67 : Nat)=5 ∨ (A 67 : Nat)=6 ∨
      (A 67 : Nat)=9 ∨ (A 67 : Nat)=10 := by
    rcases a66 with a|a|a|a <;> rcases q66 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at first66 <;> omega
  clear e66 first66 _second66 a66

  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,_second67,collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=0 ∨ ((B 67 : Nat)+k67)/10=1 := by
    have bb := boundB 67
    omega
  have a68 : (A 68 : Nat)=10 ∨ (A 68 : Nat)=11 ∨
      (A 68 : Nat)=12 ∨ (A 68 : Nat)=13 ∨ (A 68 : Nat)=18 := by
    rcases a67 with a|a|a|a <;> rcases q67 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at first67 collar67 <;> omega
  clear e67 first67 _second67 collar67 a67

  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
      ((B 68 : Nat)+(e+k)/10)/10=1 := by
    have bb := boundB 68
    omega
  rcases a68 with a|a|a|a|a <;> rcases q68 with q|q <;>
    simp [localStep,a,q] at hs

private theorem bad_third_next_second
    (c k b : Nat) (hk : k≤1)
    (hc : c=3 ∨ c=4 ∨ c=8 ∨ c=12 ∨ c=13 ∨ c=17 ∨ c=18)
    (hb : b=c%10+(c+k)/10) :
    b=3 ∨ b=4 ∨ b=8 ∨ b=9 := by
  have casesK : k=0 ∨ k=1 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesK with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb
    omega

/-- Seven original phase60 third values cannot extend the actual pair [2,0]. -/
theorem right228_phase60_prefix20_third_seven_values_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=0)
    (c60 : coeff (R 60) 2=3 ∨ coeff (R 60) 2=4 ∨
      coeff (R 60) 2=8 ∨ coeff (R 60) 2=12 ∨
      coeff (R 60) 2=13 ∨ coeff (R 60) 2=17 ∨ coeff (R 60) 2=18) :
    False := by
  let C : Nat := coeff (R 60) 2
  let T : List Nat := (R 60).drop 3
  let K : Nat := exitCarry T.reverse (tableFrame 60).highIn
  have hk : K≤1 := actual_suffix_bound R h (60 : Fin 228) 3
  have row60 := split_three (R 60) (hw (60 : Fin 228))
  rw [a60,b60] at row60
  change R 60=2::0::C::T at row60
  have hc : C≤18 := (h 60 (by decide)).1 C (by rw [row60]; simp)
  have qbound : (C+K)/10≤1 := by omega
  have innerzero : (0+(C+K)/10)/10=0 := by omega
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 3<([4,4]++R (61 : Nat)).length := by
    have width : 3 ≤ (R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first61 := actual_high_value (tableFrame 60) [2,2] (C::T)
    ([4,4]++R 61) 2 0 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit] at first61
  change (0+(2+0)/10)%10+(2+(0+(C+K)/10)/10)%10=
    coeff (R 61) 0 at first61
  have head61 : coeff (R 61) 0=2 := by
    simpa only [innerzero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] T
    ([4,4]++R 61) 0 C 0 2 4 3 rfl rfl target61 edge60
  change (C+(0+0)/10)%10+(0+(C+K)/10)%10=
    coeff (R 61) 1 at second61
  have small : ((C+K)/10)%10=(C+K)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have secondEq : coeff (R 61) 1=C%10+(C+K)/10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,small]
      using second61.symm
  have bad61 := bad_third_next_second C K (coeff (R 61) 1) hk c60 secondEq
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap61 : (capA 0 R ret (61 : Fin 228) : Nat)=2 := by
    change (R 61).headD 0=2
    simpa only [coeff_zero] using head61
  have secondCap61 : (capB 0 R ret (61 : Fin 228) : Nat)=3 ∨
      (capB 0 R ret (61 : Fin 228) : Nat)=4 ∨
      (capB 0 R ret (61 : Fin 228) : Nat)=8 ∨
      (capB 0 R ret (61 : Fin 228) : Nat)=9 := by
    change (R 61).tail.headD 0=3 ∨ (R 61).tail.headD 0=4 ∨
      (R 61).tail.headD 0=8 ∨ (R 61).tail.headD 0=9
    simpa only [coeff_one] using bad61
  exact prefix_orbit_phase61_two_second_four_values_impossible
    (capA 0 R ret) (capB 0 R ret) orbit cap61 secondCap61

end N76RightPhaseSixtyPrefix20ThirdCut

#print axioms N76RightPhaseSixtyPrefix20ThirdCut.prefix_orbit_phase61_two_second_four_values_impossible
#print axioms N76RightPhaseSixtyPrefix20ThirdCut.right228_phase60_prefix20_third_seven_values_impossible
