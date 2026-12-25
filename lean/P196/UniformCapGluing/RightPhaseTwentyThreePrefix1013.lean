import P196.UniformCapGluing.RightPhaseTwentyThreeToThirty
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED.
An actual phase23 prefix[10,13,c] with c=7 or8 is impossible in a
standalone original Right228 R0. The actual suffix, not an independent
exterior port, gives J23=0 and J25=1. The shared third coefficients force
phase26 pair[9,9], contradicting the phase29 head supplied by the existing
23..30 trace. Every phase23..28 edge used here is stationary.
Widths may vary; the only width premise is at least3 at every actual row.
No generic pair[10,13] exclusion, rank-table premise, cap exhaustion,
common width, solver result or actual196 entry is asserted.
-/
namespace N76RightPhaseTwentyThreePrefix1013
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseTwentyThreeToThirty
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact reused private support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact reused private support: high_arithmetic. -/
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

/- Exact reused private support: low_arithmetic. -/
private theorem low_arithmetic (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs

/- Exact reused private support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused private support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused private support: actual_high_value. -/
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

/- Exact reused private support: actual_low_value. -/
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

/- Exact reused private support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused private support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact reused private support: high24_small. -/
private theorem high24_small (b y z : Nat) (hb : b≤8)
    (h : LocalEdge true false 2 2 b y z) : y=4 ∧ z=b+2 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 b y z h
  have zero : (b+k)/10=0 := by omega
  rw [zero] at hy hz
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  have bm : b%10=b := Nat.mod_eq_of_lt (by omega)
  rw [bm] at hz
  omega

/- Exact reused private support: actual_local_edge. -/
private theorem actual_local_edge
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) (t : Fin 228) :
    LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
      (coeff (R t) 0) (coeff (R t) 1)
      (coeff (R ((t.val+1)%228)) 0) (coeff (R ((t.val+1)%228)) 1) := by
  have ret := returning_right R h
  have edge := returning_right_prefix_orbit (0 : Fin 2) R ret hw t
  change LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
    ((R t).headD 0) ((R t).tail.headD 0)
    ((R ((t.val+1)%228)).headD 0) ((R ((t.val+1)%228)).tail.headD 0) at edge
  simpa only [coeff_zero,coeff_one] using edge

/- Exact reused private support: high26_nine_nine. -/
private theorem high26_nine_nine (y z : Nat)
    (h : LocalEdge true false 8 9 9 y z) :
    (y=17 ∧ z=18) ∨ (y=18 ∧ z=9) := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 9 9 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  all_goals omega

/- Exact reused private support: low27_seventeen_eighteen. -/
private theorem low27_seventeen_eighteen (y z : Nat)
    (h : LocalEdge false false 16 17 18 y z) : y=16 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 17 18 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
  all_goals omega

/- Exact reused private support: low27_eighteen_nine. -/
private theorem low27_eighteen_nine (y z : Nat)
    (h : LocalEdge false false 16 18 9 y z) : y=17 ∨ y=18 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 18 9 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
  all_goals omega

/- Exact reused private support: high28_at_least_sixteen. -/
private theorem high28_at_least_sixteen (a b y z : Nat)
    (al : 16≤a) (au : a≤18) (hb : b<19)
    (h : LocalEdge true false 14 a b y z) : 12≤y := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 14 a b y z h
  have hq : (b+k)/10≤1 := by omega
  have one : (a+(b+k)/10)/10=1 := by omega
  rw [one] at hy
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
  omega

/- Exact reused private support: prefix26_nine_nine_ne_head29_ten. -/
private theorem prefix26_nine_nine_ne_head29_ten
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a26 : (A (26 : Fin 228) : Nat)=9)
    (b26 : (B (26 : Fin 228) : Nat)=9)
    (a29 : (A (29 : Fin 228) : Nat)=10) : False := by
  have e26 := h (26 : Fin 228)
  change LocalEdge true false 8 (A 26) (B 26) (A 27) (B 27) at e26
  rw [a26,b26] at e26
  have cases27 := high26_nine_nine _ _ e26
  have e27 := h (27 : Fin 228)
  change LocalEdge false false 16 (A 27) (B 27) (A 28) (B 28) at e27
  have bound28 : 16≤(A (28 : Fin 228) : Nat) := by
    rcases cases27 with ⟨a27,b27⟩|⟨a27,b27⟩
    · rw [a27,b27] at e27
      have val := low27_seventeen_eighteen _ _ e27
      omega
    · rw [a27,b27] at e27
      have val := low27_eighteen_nine _ _ e27
      omega
  have e28 := h (28 : Fin 228)
  change LocalEdge true false 14 (A 28) (B 28) (A 29) (B 29) at e28
  have large := high28_at_least_sixteen _ _ _ _ bound28
    (by have ha := (A (28 : Fin 228)).isLt; omega) (B 28).isLt e28
  omega

private theorem low23_small_third (c k d : Nat)
    (hc : c=7 ∨ c=8) (hk : k≤1)
    (he : N76RightLowPairProjection.lowPairValue 13 c 1 k=d) :
    15≤d ∧ d≤18 := by
  rcases hc with rfl|rfl <;>
    rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [N76RightLowPairProjection.lowPairValue,Nat.reduceDiv,
      Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
  all_goals omega

private theorem high24_third_range (c k d : Nat)
    (cl : 15≤c) (cu : c≤18) (hk : k≤1)
    (he : highPairValue 7 c 0 k=d) :
    13≤d ∧ d≤16 := by
  have one : (c+k)/10=1 := by omega
  simp only [highPairValue,Nat.add_zero,Nat.reduceDiv,one,
    Nat.reduceAdd,Nat.reduceMod] at he
  omega

/-- This excludes only the two actual third-coefficient cases7 and8.
The second13 pair alone and other third coefficients remain outside
the conclusion. The actual original return and variable widths are retained. -/
theorem right228_phase23_prefix1013_third_seven_eight_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2=7 ∨ coeff (R 23) 2=8) : False := by
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_choices,_a24eq,_a25eq,a29,_a30,_b23bound⟩ :=
    right228_phase23_small_to_phase30 R h hw (by omega)
  let C23 := coeff (R 23) 2
  let T23 := (R 23).drop 3
  let S23 := (R 23).drop 2
  let k23 := exitCarry T23.reverse (tableFrame 23).highIn
  let j23 := exitCarry S23.reverse (tableFrame 23).highIn
  have hk23 : k23≤1 := actual_suffix_bound R h (23 : Fin 228) 3
  have hc23 : C23=7 ∨ C23=8 := c23
  have row23 := split_three (R 23) (hw (23 : Fin 228))
  rw [a23,b23] at row23
  change R 23=10::13::C23::T23 at row23
  have tail23 : S23=C23::T23 :=
    congrArg (fun W : List Nat => W.drop 2) row23
  have div23 : j23=(C23+k23)/10 := by
    change exitCarry S23.reverse (tableFrame 23).highIn=
      (C23+exitCarry T23.reverse (tableFrame 23).highIn)/10
    rw [tail23,reverse_exit]
  have j23zero : j23=0 := by
    rcases hc23 with hc|hc <;> omega
  have row23two : R 23=10::13::S23 := by
    simpa only [tail23] using row23
  have edge23 := h 23 (by decide)
  change Accept (rightFrame (tableFrame 23) 1 1 2)
    ([10,10]++R 23) ([2,2]++R 24) at edge23
  have edge23two := edge23
  rw [row23two] at edge23two
  have e23ab := actual_low_value (tableFrame 23) [10,10] S23
    ([2,2]++R 24) 10 13 1 1 2 2
    (by rfl) (by rfl)
    (by have hz : 4<([2,2]++R (24 : Nat)).length := zlen (24 : Fin 228) 2; omega)
    edge23two
  change lowJointValue 10 13 1 j23=
    (coeff (R 24) 0,coeff (R 24) 1) at e23ab
  rw [j23zero] at e23ab
  have pair24 : (2,7)=(coeff (R 24) 0,coeff (R 24) 1) := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e23ab
  have a24 : coeff (R 24) 0=2 := (congrArg Prod.fst pair24).symm
  have b24 : coeff (R 24) 1=7 := (congrArg Prod.snd pair24).symm
  rw [row23] at edge23
  have e23c := actual_low_value (tableFrame 23) [10,10,10] T23
    ([2,2]++R 24) 13 C23 1 1 2 3
    (by rfl) (by rfl) (zlen (24 : Fin 228) 2) edge23
  change lowJointValue 13 C23 1 k23=
    (coeff (R 24) 1,coeff (R 24) 2) at e23c
  have ec23 := congrArg Prod.snd e23c
  change N76RightLowPairProjection.lowPairValue 13 C23 1 k23=
    coeff (R 24) 2 at ec23
  obtain ⟨c24lo,c24hi⟩ := low23_small_third C23 k23
    (coeff (R 24) 2) hc23 hk23 ec23

  have local24 := actual_local_edge R h hw (24 : Fin 228)
  change LocalEdge true false 2 (coeff (R 24) 0) (coeff (R 24) 1)
    (coeff (R 25) 0) (coeff (R 25) 1) at local24
  rw [a24,b24] at local24
  obtain ⟨a25,b25eq⟩ := high24_small _ _ _ (by decide) local24
  have b25 : coeff (R 25) 1=9 := by omega
  let C24 := coeff (R 24) 2
  let T24 := (R 24).drop 3
  let k24 := exitCarry T24.reverse (tableFrame 24).highIn
  have hk24 : k24≤1 := actual_suffix_bound R h (24 : Fin 228) 3
  have row24 := split_three (R 24) (hw (24 : Fin 228))
  rw [a24,b24] at row24
  change R 24=2::7::C24::T24 at row24
  have edge24 := h 24 (by decide)
  change Accept (rightFrame (tableFrame 24) 0 2 4)
    ([2,2]++R 24) ([4,4]++R 25) at edge24
  rw [row24] at edge24
  have e24c := actual_high_value (tableFrame 24) [2,2,2] T24
    ([4,4]++R 25) 7 C24 0 2 4 4
    (by rfl) (by rfl) (zlen (25 : Fin 228) 4) edge24
  change highPairValue 7 C24 0 k24=coeff (R 25) 2 at e24c
  obtain ⟨c25lo,c25hi⟩ := high24_third_range C24 k24
    (coeff (R 25) 2) c24lo c24hi hk24 e24c

  let C25 := coeff (R 25) 2
  let T25 := (R 25).drop 3
  let S25 := (R 25).drop 2
  let k25 := exitCarry T25.reverse (tableFrame 25).highIn
  let j25 := exitCarry S25.reverse (tableFrame 25).highIn
  have hk25 : k25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have row25 := split_three (R 25) (hw (25 : Fin 228))
  rw [a25,b25] at row25
  change R 25=4::9::C25::T25 at row25
  have tail25 : S25=C25::T25 :=
    congrArg (fun W : List Nat => W.drop 2) row25
  have div25 : j25=(C25+k25)/10 := by
    change exitCarry S25.reverse (tableFrame 25).highIn=
      (C25+exitCarry T25.reverse (tableFrame 25).highIn)/10
    rw [tail25,reverse_exit]
  have j25one : j25=1 := by
    change 13≤C25 at c25lo
    change C25≤16 at c25hi
    omega
  have row25two : R 25=4::9::S25 := by
    simpa only [tail25] using row25
  have edge25 := h 25 (by decide)
  change Accept (rightFrame (tableFrame 25) 0 4 8)
    ([4,4]++R 25) ([8,8]++R 26) at edge25
  rw [row25two] at edge25
  have e25ab := actual_low_value (tableFrame 25) [4,4] S25
    ([8,8]++R 26) 4 9 0 4 8 2
    (by rfl) (by rfl)
    (by have hz : 4<([8,8]++R (26 : Nat)).length := zlen (26 : Fin 228) 8; omega)
    edge25
  change lowJointValue 4 9 0 j25=
    (coeff (R 26) 0,coeff (R 26) 1) at e25ab
  rw [j25one] at e25ab
  have pair26 : (9,9)=(coeff (R 26) 0,coeff (R 26) 1) := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e25ab
  have a26 : coeff (R 26) 0=9 := (congrArg Prod.fst pair26).symm
  have b26 : coeff (R 26) 1=9 := (congrArg Prod.snd pair26).symm

  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first26 : (capA 0 R ret (26 : Fin 228) : Nat)=9 := by
    change (R 26).headD 0=9
    simpa only [coeff_zero] using a26
  have second26 : (capB 0 R ret (26 : Fin 228) : Nat)=9 := by
    change (R 26).tail.headD 0=9
    simpa only [coeff_one] using b26
  have first29 : (capA 0 R ret (29 : Fin 228) : Nat)=10 := by
    change (R 29).headD 0=10
    simpa only [coeff_zero] using a29
  exact prefix26_nine_nine_ne_head29_ten
    (capA 0 R ret) (capB 0 R ret) orbit first26 second26 first29

end N76RightPhaseTwentyThreePrefix1013
#print axioms N76RightPhaseTwentyThreePrefix1013.right228_phase23_prefix1013_third_seven_eight_impossible
