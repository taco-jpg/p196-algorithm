import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original phase62 pair [4,15] cannot satisfy the true moving68 collar.
A physical moving60/low61 adapter excludes original phase60 [2,0,7]
when its actual fourth coefficient is 9, 17, or 18. The argument uses
the original suffix exits and independent width-four hypotheses.
Copied support declarations receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyPrefix207FourthCut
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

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

/-- The original stationary62--67 chain excludes the pair [4,15] at62. -/
theorem prefix_orbit_phase62_prefix415_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a62 : (A (62 : Fin 228) : Nat)=4)
    (b62 : (B (62 : Fin 228) : Nat)=15) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,second62⟩ := high_arithmetic 8 _ _ _ _ e62
  have q62 : (15+k62)/10=1 := by omega
  have a63 : (A 63 : Nat)=12 := by
    simpa only [a62,b62,q62,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first62
  have b63 : (B 63 : Nat)=10 := by
    simpa only [a62,b62,q62,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using second62
  clear e62 first62 second62

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  have q63 : (10+k63)/10=1 := by omega
  have a64 : (A 64 : Nat)=6 := by
    simpa only [a63,b63,q63,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first63
  have k63small : k63%10=k63 := Nat.mod_eq_of_lt (by omega)
  have b64eq : (B 64 : Nat)=1+k63 := by
    simpa only [a63,b63,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_mod,Nat.mod_self,Nat.zero_add,k63small] using second63
  have b64bounds : 1≤(B 64 : Nat) ∧ (B 64 : Nat)≤2 := by omega
  clear e63 first63 second63 _collar63

  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,second64⟩ := high_arithmetic 14 _ _ _ _ e64
  have q64 : ((B 64 : Nat)+k64)/10=0 := by omega
  have small64 : (B 64 : Nat)%10=(B 64 : Nat) := Nat.mod_eq_of_lt (by omega)
  have a65 : (A 65 : Nat)=11 := by
    simpa only [a64,q64,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first64
  have b65eq : (B 65 : Nat)=(B 64 : Nat)+6 := by
    simpa only [a64,q64,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero,small64] using second64
  have b65bounds : 7≤(B 65 : Nat) ∧ (B 65 : Nat)≤8 := by omega
  clear e64 first64 second64

  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,first65,_second65,_collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  have q65 : ((B 65 : Nat)+k65)/10=0 := by omega
  have a66 : (A 66 : Nat)=3 := by
    simpa only [a65,q65,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first65
  clear e65 first65 _second65 _collar65

  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,_second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : ((B 66 : Nat)+k66)/10=0 ∨ ((B 66 : Nat)+k66)/10=1 := by
    have bound : (B (66 : Fin 228) : Nat)≤18 := boundB 66
    omega
  have a67 : (A 67 : Nat)=5 := by
    rcases q66 with q|q <;>
      simp only [a66,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first66 <;>
      exact first66
  clear e66 first66 _second66

  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,_second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=0 ∨ ((B 67 : Nat)+k67)/10=1 := by
    have bound : (B (67 : Fin 228) : Nat)≤18 := boundB 67
    omega
  have a68 : (A 68 : Nat)=10 ∨ (A 68 : Nat)=11 := by
    rcases q67 with q|q <;>
      simp only [a67,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first67 <;>
      omega
  clear e67 first67 _second67 _collar67

  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
      ((B 68 : Nat)+(e+k)/10)/10=1 := by
    have bound : (B (68 : Fin 228) : Nat)≤18 := boundB 68
    omega
  rcases a68 with a|a <;> rcases q68 with q|q <;>
    simp [localStep,a,q] at hs

private theorem fourth60_third61_lower
    (d e c : Nat) (he : e≤1)
    (choices : d=9 ∨ d=17 ∨ d=18)
    (step : highPairValue 7 d 0 e=c) : 15≤c := by
  have casesE : e=0 ∨ e=1 := by omega
  rcases choices with rfl|rfl|rfl <;> rcases casesE with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step <;>
    omega

/-- The actual moving60 strip [2,0,7] excludes three fourth coefficients. -/
theorem right228_phase60_prefix207_fourth_nine_seventeen_eighteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=0)
    (c60 : coeff (R 60) 2=7)
    (d60 : coeff (R 60) 3=9 ∨ coeff (R 60) 3=17 ∨
      coeff (R 60) 3=18) : False := by
  let D : Nat := coeff (R 60) 3
  let T : List Nat := (R 60).drop 4
  let E : Nat := exitCarry T.reverse (tableFrame 60).highIn
  let C61 : Nat := coeff (R 61) 2
  let S61 : List Nat := (R 61).drop 3
  let K61 : Nat := exitCarry S61.reverse (tableFrame 61).highIn
  change D=9 ∨ D=17 ∨ D=18 at d60
  have he : E≤1 := actual_suffix_bound R h (60 : Fin 228) 4
  have hk61 : K61≤1 := actual_suffix_bound R h (61 : Fin 228) 3
  have row60 := split_four (R 60) (hw 60)
  rw [a60,b60,c60] at row60
  change R 60=2::0::7::D::T at row60
  have hd : D≤18 := by omega
  have middle : (D+E)/10≤1 := by omega
  have outer : (7+(D+E)/10)/10=0 := by omega
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 4<([4,4]++R (61 : Nat)).length := by
    have width : 4≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have first61 := actual_high_value (tableFrame 60) [2,2] (7::D::T)
    ([4,4]++R 61) 2 0 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit,reverse_exit] at first61
  change highPairValue 2 0 0 ((7+(D+E)/10)/10)=coeff (R 61) 0 at first61
  have a61 : coeff (R 61) 0=2 := by
    simpa only [outer,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm

  have second61 := actual_high_value (tableFrame 60) [2,2,2] (D::T)
    ([4,4]++R 61) 0 7 0 2 4 3 rfl rfl (by omega) edge60
  rw [reverse_exit] at second61
  change highPairValue 0 7 0 ((D+E)/10)=coeff (R 61) 1 at second61
  have b61 : coeff (R 61) 1=7 := by
    simpa only [highPairValue,outer,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm

  have third61 := actual_high_value (tableFrame 60) [2,2,2,0] T
    ([4,4]++R 61) 7 D 0 2 4 4 rfl rfl target61 edge60
  change highPairValue 7 D 0 E=C61 at third61
  have lower61 : 15≤C61 := fourth60_third61_lower D E C61 he d60 third61
  have width61 : 3≤(R (61 : Nat)).length :=
    Nat.le_trans (by decide : 3≤4) (hw (61 : Fin 228))
  have row61 := split_three (R 61) width61
  rw [a61,b61] at row61
  change R 61=2::7::C61::S61 at row61
  have upper61 : C61≤18 := (h 61 (by decide)).1 C61 (by rw [row61]; simp)
  have carry61 : (C61+K61)/10=1 := by omega
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have target62 : 3<([8,8]++R (62 : Nat)).length := by
    have width : 4≤(R (62 : Nat)).length := hw (62 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair62 := actual_low_value (tableFrame 61) [4,4] (C61::S61)
    ([8,8]++R 62) 2 7 0 4 8 2 rfl rfl target62 edge61
  rw [reverse_exit] at pair62
  change lowJointValue 2 7 0 ((C61+K61)/10)=
    (coeff (R 62) 0,coeff (R 62) 1) at pair62
  have a62 : coeff (R 62) 0=4 := by
    simpa only [carry61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair62).symm
  have b62 : coeff (R 62) 1=15 := by
    simpa only [carry61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair62).symm

  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have cap62 : (capA 0 R ret (62 : Fin 228) : Nat)=4 := by
    change (R 62).headD 0=4
    simpa only [coeff_zero] using a62
  have secondCap62 : (capB 0 R ret (62 : Fin 228) : Nat)=15 := by
    change (R 62).tail.headD 0=15
    simpa only [coeff_one] using b62
  exact prefix_orbit_phase62_prefix415_impossible
    (capA 0 R ret) (capB 0 R ret) orbit cap62 secondCap62

end N76RightPhaseSixtyPrefix207FourthCut

#print axioms N76RightPhaseSixtyPrefix207FourthCut.prefix_orbit_phase62_prefix415_impossible
#print axioms N76RightPhaseSixtyPrefix207FourthCut.right228_phase60_prefix207_fourth_nine_seventeen_eighteen_impossible
