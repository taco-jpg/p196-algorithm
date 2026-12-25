import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, NOT SELECTED FOR A NATIVE GATE.

Original stationary edges38..44 followed by the actual moving45 collar
exclude phase38 first coefficient4 and second coefficient6 through9.
Actual phase36 prefixes[2,0,3] and[2,0,4] produce those impossible pairs
through the high36 and moving-low37 windows.
All source and target widths are independently at least three. The
rotation is zero, every original228 edge remains a premise, and each
physical suffix carry uses its original table inlet.

This is a concrete prefix exclusion. It does not by itself exclude
the full phase30-third14 branch or claim any196 entry.
-/
namespace N76RightPhaseThirtySixPrefix204
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

 /- Exact existing private support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

 /- Exact existing private support: high_arithmetic. -/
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

 /- Exact existing private support: low_arithmetic. -/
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

 /- Exact existing private support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

 /- Exact existing private support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

 /- Exact existing private support: actual_high_value. -/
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

 /- Exact existing private support: actual_low_value. -/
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

 /- Exact existing private support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

 /- Exact existing private support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

 /- Exact existing private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

 /- Exact existing private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem moving45_middle_impossible (a b y z : Nat)
    (al : 9≤a) (au : a≤12) (bu : b≤18)
    (h : LocalEdge false true 16 a b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have collar : (16+(a+(b+(e+k)/10)/10)/10)%10=7 := by
    by_cases hc : (16+(a+(b+(e+k)/10)/10)/10)%10=7
    · exact hc
    · simp [localStep,hc] at hs
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,collar,hf] at hs
  omega

private theorem prefix_orbit_phase38_four_middle_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=4)
    (b38lo : 6≤(B (38 : Fin 228) : Nat))
    (b38hi : (B (38 : Fin 228) : Nat)≤9) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e38 := h (38 : Fin 228)
  change LocalEdge true false 8 (A 38) (B 38) (A 39) (B 39) at e38
  rw [a38] at e38
  obtain ⟨k38,hk38,h38a,h38b⟩ := high_arithmetic 8 4 _ _ _ e38
  have q38 : ((B 38 : Nat)+k38)/10≤1 := by omega
  have middle38 : (4+((B 38 : Nat)+k38)/10)/10=0 := by omega
  rw [middle38] at h38a
  have a39 : (A 39 : Nat)=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h38a
  change (B 39 : Nat)=(B 38 : Nat)%10+
    (4+((B 38 : Nat)+k38)/10)%10 at h38b
  have step38 : (A 39 : Nat)=12 ∧ 10≤(B 39 : Nat) ∧ (B 39 : Nat)≤14 := by
    exact ⟨a39,by omega,by omega⟩
  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  rw [step38.1] at e39
  obtain ⟨k39,hk39,h39a,_h39b⟩ := low_arithmetic 16 12 _ _ _ e39
  clear _h39b
  have q39 : ((B 39 : Nat)+k39)/10=1 := by omega
  rw [q39] at h39a
  have a40 : (A 40 : Nat)=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h39a
  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40] at e40
  obtain ⟨k40,hk40,h40a,_h40b⟩ := high_arithmetic 14 6 _ _ _ e40
  clear _h40b
  have q40 : ((B 40 : Nat)+k40)/10≤1 := by have hb := boundB 40; omega
  have middle40 : (6+((B 40 : Nat)+k40)/10)/10=0 := by omega
  rw [middle40] at h40a
  have a41 : (A 41 : Nat)=11 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h40a
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41] at e41
  obtain ⟨k41,hk41,h41a,_h41b⟩ := low_arithmetic 10 11 _ _ _ e41
  clear _h41b
  have q41 : ((B 41 : Nat)+k41)/10≤1 := by have hb := boundB 41; omega
  change (A 42 : Nat)=2+(11+((B 41 : Nat)+k41)/10)%10 at h41a
  have a42 : 3≤(A 42 : Nat) ∧ (A 42 : Nat)≤4 := by omega
  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  obtain ⟨k42,hk42,h42a,_h42b⟩ := high_arithmetic 2 _ _ _ _ e42
  clear _h42b
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by have hb := boundB 42; omega
  have middle42 : ((A 42 : Nat)+((B 42 : Nat)+k42)/10)/10=0 := by omega
  rw [middle42] at h42a
  change (A 43 : Nat)=(A 42 : Nat)%10+2 at h42a
  have a43 : 5≤(A 43 : Nat) ∧ (A 43 : Nat)≤6 := by omega
  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  obtain ⟨k43,hk43,h43a,_h43b⟩ := low_arithmetic 4 _ _ _ _ e43
  clear _h43b
  have q43 : ((B 43 : Nat)+k43)/10≤1 := by have hb := boundB 43; omega
  change (A 44 : Nat)=(A 43 : Nat)%10+
    ((A 43 : Nat)+((B 43 : Nat)+k43)/10)%10 at h43a
  have a44 : 10≤(A 44 : Nat) ∧ (A 44 : Nat)≤13 := by omega
  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,h44a,_h44b⟩ := high_arithmetic 8 _ _ _ _ e44
  clear _h44b
  have q44 : ((B 44 : Nat)+k44)/10≤1 := by have hb := boundB 44; omega
  have middle44 : ((A 44 : Nat)+((B 44 : Nat)+k44)/10)/10=1 := by omega
  rw [middle44] at h44a
  change (A 45 : Nat)=(A 44 : Nat)%10+9 at h44a
  have a45 : 9≤(A 45 : Nat) ∧ (A 45 : Nat)≤12 := by omega
  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  exact moving45_middle_impossible _ _ _ _ a45.1 a45.2 (boundB 45) e45

/-- The original phase38 pair exclusion is retained as a corollary. -/
theorem prefix_orbit_phase38_ne_four_eight_nine
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=4)
    (b38 : (B (38 : Fin 228) : Nat)=8 ∨
      (B (38 : Fin 228) : Nat)=9) : False := by
  exact prefix_orbit_phase38_four_middle_impossible A B h a38 (by omega) (by omega)

private theorem actual_phase36_middle_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c : Nat) (cl : 3≤c) (cu : c≤4)
    (c36 : coeff (R 36) 2=c) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first36 : (capA 0 R ret (36 : Fin 228) : Nat)=2 := by
    change (R 36).headD 0=2
    simpa only [coeff_zero] using a36
  have second36 : (capB 0 R ret (36 : Fin 228) : Nat)=0 := by
    change (R 36).tail.headD 0=0
    simpa only [coeff_one] using b36
  have local36 := orbit (36 : Fin 228)
  change LocalEdge true false 2 (capA 0 R ret 36) (capB 0 R ret 36)
    (capA 0 R ret 37) (capB 0 R ret 37) at local36
  rw [first36,second36] at local36
  obtain ⟨j36,hj36,h37a,h37b⟩ := high_arithmetic 2 2 0 _ _ local36
  have zero36 : (0+j36)/10=0 := by omega
  rw [zero36] at h37a h37b
  have a37 : coeff (R 37) 0=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h37a
  have b37 : coeff (R 37) 1=2 := by
    simpa only [coeff_one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h37b
  let T36 := (R 36).drop 3
  let k36 := exitCarry T36.reverse (tableFrame 36).highIn
  have hk36 : k36≤1 := actual_suffix_bound R h (36 : Fin 228) 3
  have length36 : 3≤(R (36 : Nat)).length := hw (36 : Fin 228)
  have length37 : 3≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have length38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have row36 := split_three (R 36) length36
  rw [a36,b36,c36] at row36
  change R 36=2::0::c::T36 at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have long37 : 4<([4,4]++R (37 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third37 := actual_high_value (tableFrame 36) [2,2,2] T36
    ([4,4]++R 37) 0 c 0 2 4 4 (by rfl) (by rfl) long37 edge36
  change highPairValue 0 c 0 k36=coeff (R 37) 2 at third37
  have quotient36 : (c+k36)/10=0 := by omega
  have remc : c%10=c := Nat.mod_eq_of_lt (by omega)
  have c37 : coeff (R 37) 2=c := by
    simpa only [highPairValue,quotient36,remc,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using third37.symm
  let T37 := (R 37).drop 3
  let k37 := exitCarry T37.reverse (tableFrame 37).highIn
  have hk37 : k37≤1 := actual_suffix_bound R h (37 : Fin 228) 3
  have row37 := split_three (R 37) length37
  rw [a37,b37,c37] at row37
  change R 37=4::2::c::T37 at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have long38 : 2+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair38 := actual_low_value (tableFrame 37) [4,4,4] T37
    ([8,8]++R 38) 2 c 0 4 8 2 (by rfl) (by rfl) long38 edge37
  change lowJointValue 2 c 0 k37=(coeff (R 38) 0,coeff (R 38) 1) at pair38
  have first38 := congrArg Prod.fst pair38
  have second38 := congrArg Prod.snd pair38
  change 2+(2+(c+k37)/10)%10=coeff (R 38) 0 at first38
  change c%10+(c+k37)%10=coeff (R 38) 1 at second38
  have a38 : coeff (R 38) 0=4 := by omega
  have b38 : 6≤coeff (R 38) 1 ∧ coeff (R 38) 1≤9 := by omega
  have first38' : (capA 0 R ret (38 : Fin 228) : Nat)=4 := by
    change (R 38).headD 0=4
    simpa only [coeff_zero] using a38
  have second38' : 6≤(capB 0 R ret (38 : Fin 228) : Nat) ∧
      (capB 0 R ret (38 : Fin 228) : Nat)≤9 := by
    change 6≤(R 38).tail.headD 0 ∧ (R 38).tail.headD 0≤9
    simpa only [coeff_one] using b38
  exact prefix_orbit_phase38_four_middle_impossible
    (capA 0 R ret) (capB 0 R ret) orbit first38' second38'.1 second38'.2

/-- The original phase36 prefix204 statement is retained unchanged. -/
theorem right228_phase36_prefix204_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c36 : coeff (R 36) 2=4) : False := by
  exact actual_phase36_middle_impossible R h hw a36 b36 4 (by decide) (by decide) c36

/-- The same physical argument also excludes phase36 prefix[2,0,3]. -/
theorem right228_phase36_prefix203_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c36 : coeff (R 36) 2=3) : False := by
  exact actual_phase36_middle_impossible R h hw a36 b36 3 (by decide) (by decide) c36

end N76RightPhaseThirtySixPrefix204
#print axioms N76RightPhaseThirtySixPrefix204.prefix_orbit_phase38_ne_four_eight_nine
#print axioms N76RightPhaseThirtySixPrefix204.right228_phase36_prefix204_impossible
#print axioms N76RightPhaseThirtySixPrefix204.right228_phase36_prefix203_impossible
