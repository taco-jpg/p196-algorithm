import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original70 pairs [5,18] and [6,0] are excluded by the true moving75 collar.
Consequently actual69 [12,8 or9] has actual third-plus-suffix carry at most9.
The accepted original40--47 local proof is reused at the identical70--77
H/m/u clock by explicit index substitutions, with zero repeated credit.
This does not rotate a global trajectory or replace actual suffix carries.
-/
namespace N76RightPhaseSixtyNinePrefix1289Carry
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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem moving45_head (a b y z : Nat)
    (au : a≤18) (bu : b≤18)
    (h : LocalEdge false true 16 a b y z) : a=16 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have collar : (16+(a+(b+(e+k)/10)/10)/10)%10=7 := by
    by_cases hc : (16+(a+(b+(e+k)/10)/10)/10)%10=7
    · exact hc
    · simp [localStep,hc] at hs
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,collar,hf] at hs
  omega

/- Exact retained support copy; zero new mathematical credit. -/

private theorem moving45_next_head_range
    (b y z : Nat) (blo : 14≤b) (bhi : b≤15)
    (h : LocalEdge false true 16 16 b y z) : 9≤y ∧ y≤12 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10=1 := by omega
  have pair :
      (b+1)%10+(b+(e+k)/10)%10=y ∧
      (e+(b+1)/10)%10+(e+k)%10=z := by
    simpa [localStep,middle] using hs
  omega

private theorem phase76_middle_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76range : 9≤(A (76 : Fin 228) : Nat) ∧ (A 76 : Nat)≤12) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e76 := h (76 : Fin 228)
  change LocalEdge true false 14 (A 76) (B 76) (A 77) (B 77) at e76
  obtain ⟨k76,hk76,first76,_second76⟩ := high_arithmetic 14 _ _ _ _ e76
  have q76 : ((B 76 : Nat)+k76)/10≤1 := by
    have hb := boundB 76
    omega
  have middle76 : ((A 76 : Nat)+((B 76 : Nat)+k76)/10)/10≤1 := by omega
  have upper77 : (A 77 : Nat)≤8 := by
    simp only [Nat.reduceDiv] at first76
    have middle_cases :
        ((A 76 : Nat)+((B 76 : Nat)+k76)/10)/10=0 ∨
        ((A 76 : Nat)+((B 76 : Nat)+k76)/10)/10=1 := by omega
    rcases middle_cases with hm | hm
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first76
      omega
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first76
      omega
  clear e76 first76 _second76

  have e77 := h (77 : Fin 228)
  change LocalEdge false false 10 (A 77) (B 77) (A 78) (B 78) at e77
  obtain ⟨k77,hk77,_first77,_second77,collar77⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e77
  clear _first77 _second77
  have q77 : ((B 77 : Nat)+k77)/10≤1 := by
    have hb := boundB 77
    omega
  have outer77 : ((A 77 : Nat)+((B 77 : Nat)+k77)/10)/10=0 := by omega
  change (10+((A 77 : Nat)+((B 77 : Nat)+k77)/10)/10)%10=1 at collar77
  simp only [outer77,Nat.reduceAdd,Nat.reduceMod] at collar77
  omega

theorem prefix_orbit_phase70_ne_5_18
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a70 : (A (70 : Fin 228) : Nat)=5)
    (b70 : (B (70 : Fin 228) : Nat)=18) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt

  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  rw [a70,b70] at e70
  obtain ⟨k70,hk70,first70,second70⟩ := high_arithmetic 14 5 18 _ _ e70
  have q70 : (18+k70)/10=1 := by omega
  simp only [q70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first70 second70
  have a71 : (A 71 : Nat)=10 := by omega
  have b71 : (B 71 : Nat)=14 := by omega
  clear e70 first70 second70

  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  rw [a71,b71] at e71
  obtain ⟨k71,hk71,first71,second71,_collar71⟩ :=
    low_arithmetic_with_collar 10 10 14 _ _ e71
  have q71 : (14+k71)/10=1 := by omega
  simp only [q71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first71 second71
  have a72 : (A 72 : Nat)=2 := by omega
  have b72 : (B 72 : Nat)=9 ∨ (B 72 : Nat)=10 := by omega
  clear e71 first71 second71 _collar71

  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  rw [a72] at e72
  obtain ⟨k72,hk72,first72,second72⟩ := high_arithmetic 2 2 _ _ _ e72
  have q72 : ((B 72 : Nat)+k72)/10≤1 := by omega
  have middle72 : (2+((B 72 : Nat)+k72)/10)/10=0 := by omega
  simp only [middle72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first72 second72
  have a73 : (A 73 : Nat)=4 := by omega
  have b73 : (B 73 : Nat)=3 ∨ (B 73 : Nat)=11 ∨ (B 73 : Nat)=12 := by
    rcases b72 with nine|ten <;> omega
  clear e72 first72 second72

  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  rw [a73] at e73
  obtain ⟨k73,hk73,first73,second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 4 _ _ _ e73
  have q73bound : ((B 73 : Nat)+k73)/10≤1 := by
    have hb := boundB 73
    omega
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first73 second73
  have a74options : (A 74 : Nat)=8 ∨ (A 74 : Nat)=9 := by omega
  clear e73 _collar73

  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  have a75 : (A 75 : Nat)=16 :=
    moving45_head _ _ _ _ (boundA 75) (boundB 75) e75

  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have q74bound : ((B 74 : Nat)+k74)/10≤1 := by
    have hb := boundB 74
    omega
  have a74 : (A 74 : Nat)=8 := by
    rcases a74options with eight|nine
    · exact eight
    · rw [nine,a75] at first74
      have middle : (9+((B 74 : Nat)+k74)/10)/10≤1 := by omega
      simp only [Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at first74
      omega
  have q73 : ((B 73 : Nat)+k73)/10=0 := by omega
  have b73three : (B 73 : Nat)=3 := by
    rcases b73 with three|eleven|twelve <;> omega
  rw [b73three] at second73
  have b74range : 6≤(B 74 : Nat) ∧ (B 74 : Nat)≤7 := by omega
  rw [a74] at second74
  have q74 : ((B 74 : Nat)+k74)/10=0 := by omega
  simp only [q74,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at second74
  have b75range : 14≤(B 75 : Nat) ∧ (B 75 : Nat)≤15 := by omega
  rw [a75] at e75
  have a76range : 9≤(A 76 : Nat) ∧ (A 76 : Nat)≤12 :=
    moving45_next_head_range _ _ _ b75range.1 b75range.2 e75
  clear e74 e75 first74 second74 first73 second73

  exact phase76_middle_head_impossible A B h a76range

theorem prefix_orbit_phase70_ne_6_0
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a70 : (A (70 : Fin 228) : Nat)=6)
    (b70 : (B (70 : Fin 228) : Nat)=0) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  rw [a70,b70] at e70
  obtain ⟨k70,hk70,first70,second70⟩ := high_arithmetic 14 6 0 _ _ e70
  have q70 : (0+k70)/10=0 := by omega
  simp only [q70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first70 second70
  have a71 : (A 71 : Nat)=11 := by omega
  have b71 : (B 71 : Nat)=6 := by omega
  clear e70 first70 second70

  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  rw [a71,b71] at e71
  obtain ⟨k71,hk71,first71,second71,_collar71⟩ :=
    low_arithmetic_with_collar 10 11 6 _ _ e71
  have q71 : (6+k71)/10=0 := by omega
  simp only [q71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first71 second71
  have a72 : (A 72 : Nat)=3 := by omega
  have rem71 : (6+k71)%10=6+k71 := Nat.mod_eq_of_lt (by omega)
  rw [rem71] at second71
  have b72range : 13≤(B 72 : Nat) ∧ (B 72 : Nat)≤14 := by omega
  clear e71 first71 second71 _collar71

  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  rw [a72] at e72
  obtain ⟨k72,hk72,first72,second72⟩ := high_arithmetic 2 3 _ _ _ e72
  have q72 : ((B 72 : Nat)+k72)/10=1 := by omega
  simp only [q72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first72 second72
  have a73 : (A 73 : Nat)=5 := by omega
  have b73range : 7≤(B 73 : Nat) ∧ (B 73 : Nat)≤8 := by omega
  clear e72 first72 second72

  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  rw [a73] at e73
  obtain ⟨k73,hk73,first73,second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 5 _ _ _ e73
  have q73 : ((B 73 : Nat)+k73)/10=0 := by omega
  simp only [q73,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first73 second73
  have a74 : (A 74 : Nat)=10 := by omega
  have rem73a : (B 73 : Nat)%10=(B 73 : Nat) := Nat.mod_eq_of_lt (by omega)
  have rem73b : ((B 73 : Nat)+k73)%10=(B 73 : Nat)+k73 :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem73a,rem73b] at second73
  have b74range : 14≤(B 74 : Nat) ∧ (B 74 : Nat)≤17 := by omega
  clear e73 first73 second73 _collar73

  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  rw [a74] at e74
  obtain ⟨k74,hk74,first74,_second74⟩ := high_arithmetic 8 10 _ _ _ e74
  have q74 : ((B 74 : Nat)+k74)/10=1 := by omega
  simp only [q74,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first74
  have a75nine : (A 75 : Nat)=9 := by omega
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  have a75sixteen : (A 75 : Nat)=16 :=
    moving45_head _ _ _ _ (boundA 75) (boundB 75) e75
  omega

theorem right228_phase69_prefix1289_third_carry_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=12)
    (b69 : coeff (R 69) 1=8 ∨ coeff (R 69) 1=9) :
    coeff (R 69) 2+
      exitCarry ((R 69).drop 3).reverse (tableFrame 69).highIn≤9 := by
  let b := coeff (R 69) 1
  let c := coeff (R 69) 2
  let S := (R 69).drop 3
  let k := exitCarry S.reverse (tableFrame 69).highIn
  have kb : k≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have casesB : b=8 ∨ b=9 := b69
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69] at row69
  change R 69=12::b::c::S at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have cb : c≤18 := edge69.1 c (by simp)
  have out70 := low_three (tableFrame 69) 16 12 b c 1 7 14
    S (R 70) rfl rfl (hw (70 : Fin 228)) edge69
  have pair70 := out70.1
  change lowJointValue 12 b 1 ((c+k)/10)=
    (coeff (R 70) 0,coeff (R 70) 1) at pair70
  have qbound : (c+k)/10≤1 := by omega
  change c+k≤9
  by_cases qzero : (c+k)/10=0
  · omega
  · have qone : (c+k)/10=1 := by omega
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    rcases casesB with eight|nine
    · have a70 : coeff (R 70) 0=5 := by
        simpa only [lowJointValue,eight,qone,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using (congrArg Prod.fst pair70).symm
      have b70 : coeff (R 70) 1=18 := by
        simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          eight,qone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using (congrArg Prod.snd pair70).symm
      have ca70 : (capA 0 R ret (70 : Fin 228) : Nat)=5 := by
        change (R 70).headD 0=5
        simpa only [coeff_zero] using a70
      have cb70 : (capB 0 R ret (70 : Fin 228) : Nat)=18 := by
        change (R 70).tail.headD 0=18
        simpa only [coeff_one] using b70
      exact False.elim (prefix_orbit_phase70_ne_5_18
        (capA 0 R ret) (capB 0 R ret) orbit ca70 cb70)
    · have a70 : coeff (R 70) 0=6 := by
        simpa only [lowJointValue,nine,qone,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using (congrArg Prod.fst pair70).symm
      have b70 : coeff (R 70) 1=0 := by
        simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          nine,qone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using (congrArg Prod.snd pair70).symm
      have ca70 : (capA 0 R ret (70 : Fin 228) : Nat)=6 := by
        change (R 70).headD 0=6
        simpa only [coeff_zero] using a70
      have cb70 : (capB 0 R ret (70 : Fin 228) : Nat)=0 := by
        change (R 70).tail.headD 0=0
        simpa only [coeff_one] using b70
      exact False.elim (prefix_orbit_phase70_ne_6_0
        (capA 0 R ret) (capB 0 R ret) orbit ca70 cb70)

theorem right228_phase66_prefix248_phase69_carry_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=4)
    (c66 : coeff (R 66) 2=8) :
    coeff (R 69) 0=12 ∧
    coeff (R 69) 1=8+
      exitCarry ((R 67).drop 3).reverse (tableFrame 67).highIn ∧
    coeff (R 69) 2+
      exitCarry ((R 69).drop 3).reverse (tableFrame 69).highIn≤9 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame t).highIn
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3

  have row66 := split_three (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::4::8::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 4 8 0 2 4
    (S 66) (R 67) rfl rfl (hw (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((4+(8+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 4 0 ((8+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 4 8 0 (K 66)=C 67 at out67
  have q66 : (8+K 66)/10=0 := by omega
  have a67 : coeff (R 67) 0=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=6 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : coeff (R 67) 2=12 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using out67.2.2.symm
  clear edge66 row66 out67

  have row67 := split_three (R 67) (hw (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::6::12::S 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 6 12 0 4 8
    (S 67) (R 68) rfl rfl (hw (68 : Fin 228)) edge67
  change lowJointValue 4 6 0 ((12+K 67)/10)=
      (coeff (R 68) 0,coeff (R 68) 1) ∧
    lowJointValue 6 12 0 (K 67)=(coeff (R 68) 1,C 68) at out68
  have q67 : (12+K 67)/10=1 := by omega
  have a68 : coeff (R 68) 0=8 := by
    simpa only [lowJointValue,q67,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out68.1).symm
  have b68 : coeff (R 68) 1=13 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q67,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.1).symm
  have third68 := congrArg Prod.snd out68.2
  change 2+(12+K 67)%10=C 68 at third68
  have rem67 : (12+K 67)%10=2+K 67 := by omega
  rw [rem67] at third68
  have c68eq : C 68=4+K 67 := by omega
  clear edge67 row67 out68 third68

  have row68 := split_three (R 68) (hw (68 : Fin 228))
  rw [a68,b68] at row68
  change R 68=8::13::C 68::S 68 at row68
  have edge68 := h 68 (by decide)
  change Accept (rightFrame (tableFrame 68) 0 8 16)
    ([8,8]++R 68) ([16,16]++R 69) at edge68
  rw [row68] at edge68
  have target69 : 4<([16,16]++R (69 : Nat)).length :=
    padded_three_bound 16 (R 69) (hw (69 : Fin 228))
  have first69 := actual_high_value (tableFrame 68) [8,8] (C 68::S 68)
    ([16,16]++R 69) 8 13 0 8 16 2 rfl rfl (by omega) edge68
  rw [reverse_exit] at first69
  change highPairValue 8 13 0 ((C 68+K 68)/10)=coeff (R 69) 0 at first69
  have q68 : (C 68+K 68)/10=0 := by omega
  have a69 : coeff (R 69) 0=12 := by
    simpa only [highPairValue,q68,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first69.symm
  have second69 := actual_high_value (tableFrame 68) [8,8,8] (S 68)
    ([16,16]++R 69) 13 (C 68) 0 8 16 3 rfl rfl (by omega) edge68
  change highPairValue 13 (C 68) 0 (K 68)=coeff (R 69) 1 at second69
  unfold highPairValue at second69
  simp only [Nat.reduceAdd,Nat.reduceDiv,q68,Nat.reduceMod] at second69
  have rem68 : (C 68+1)%10=5+K 67 := by omega
  rw [rem68] at second69
  have b69eq : coeff (R 69) 1=8+K 67 := by omega
  have b69cases : coeff (R 69) 1=8 ∨ coeff (R 69) 1=9 := by omega
  clear edge68 row68 first69 second69
  have lateBound := right228_phase69_prefix1289_third_carry_bound
    R h hw a69 b69cases
  exact ⟨a69,b69eq,lateBound⟩

end N76RightPhaseSixtyNinePrefix1289Carry

#print axioms N76RightPhaseSixtyNinePrefix1289Carry.prefix_orbit_phase70_ne_5_18
#print axioms N76RightPhaseSixtyNinePrefix1289Carry.prefix_orbit_phase70_ne_6_0
#print axioms N76RightPhaseSixtyNinePrefix1289Carry.right228_phase69_prefix1289_third_carry_bound
#print axioms N76RightPhaseSixtyNinePrefix1289Carry.right228_phase66_prefix248_phase69_carry_bound
