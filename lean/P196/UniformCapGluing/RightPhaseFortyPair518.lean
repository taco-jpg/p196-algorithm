import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

The actual moving45 edge and the stationary47 uniform collar exclude
the original phase40 first pair [5,18]. A separate actual-row adapter
uses the shared third-column carries at38 and39 to exclude phase38
prefixes [4,4,6] and [4,4,8]. No global rank, equal-width assumption or
independently assigned physical suffix carry is introduced.

The retained projection and local-equation support below is copied
exactly from source e8a495 and receives zero new mathematical credit.
No complete C14 or C5 exclusion is asserted by this module alone.
-/
namespace N76RightPhaseFortyPair518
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

/- Exact retained support copy; zero new mathematical credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact retained support copy; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact retained support copy; zero new mathematical credit. -/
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

/- Exact retained support copy; zero new mathematical credit. -/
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

/- Exact retained support copy; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact retained support copy; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact retained support copy; zero new mathematical credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact retained support copy; zero new mathematical credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact retained support copy; zero new mathematical credit. -/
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

/- Exact retained support copy; zero new mathematical credit. -/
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

/- Exact retained support copy; zero new mathematical credit. -/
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

/- Exact retained support copy; zero new mathematical credit. -/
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

/-- The next head is the second source output at the true moving45
edge. Its omitted third coefficient is bounded by the local contract. -/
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

/-- The original high46 edge and stationary47 uniform collar exclude
every middle head from nine through twelve. This support is independent
of the earlier phase40 pair and may be reused at its exact clocks. -/
private theorem phase46_middle_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a46range : 9≤(A (46 : Fin 228) : Nat) ∧ (A 46 : Nat)≤12) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e46 := h (46 : Fin 228)
  change LocalEdge true false 14 (A 46) (B 46) (A 47) (B 47) at e46
  obtain ⟨k46,hk46,first46,_second46⟩ := high_arithmetic 14 _ _ _ _ e46
  have q46 : ((B 46 : Nat)+k46)/10≤1 := by
    have hb := boundB 46
    omega
  have middle46 : ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10≤1 := by omega
  have upper47 : (A 47 : Nat)≤8 := by
    simp only [Nat.reduceDiv] at first46
    have middle_cases :
        ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10=0 ∨
        ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10=1 := by omega
    rcases middle_cases with hm | hm
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first46
      omega
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first46
      omega
  clear e46 first46 _second46

  have e47 := h (47 : Fin 228)
  change LocalEdge false false 10 (A 47) (B 47) (A 48) (B 48) at e47
  obtain ⟨k47,hk47,_first47,_second47,collar47⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e47
  clear _first47 _second47
  have q47 : ((B 47 : Nat)+k47)/10≤1 := by
    have hb := boundB 47
    omega
  have outer47 : ((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10=0 := by omega
  change (10+((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10)%10=1 at collar47
  simp only [outer47,Nat.reduceAdd,Nat.reduceMod] at collar47
  omega

/-- An obstruction at the original clocks40--47. Only phase45 moves. -/
theorem prefix_orbit_phase40_ne_5_18
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a40 : (A (40 : Fin 228) : Nat)=5)
    (b40 : (B (40 : Fin 228) : Nat)=18) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt

  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40,b40] at e40
  obtain ⟨k40,hk40,first40,second40⟩ := high_arithmetic 14 5 18 _ _ e40
  have q40 : (18+k40)/10=1 := by omega
  simp only [q40,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first40 second40
  have a41 : (A 41 : Nat)=10 := by omega
  have b41 : (B 41 : Nat)=14 := by omega
  clear e40 first40 second40

  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41,b41] at e41
  obtain ⟨k41,hk41,first41,second41,_collar41⟩ :=
    low_arithmetic_with_collar 10 10 14 _ _ e41
  have q41 : (14+k41)/10=1 := by omega
  simp only [q41,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first41 second41
  have a42 : (A 42 : Nat)=2 := by omega
  have b42 : (B 42 : Nat)=9 ∨ (B 42 : Nat)=10 := by omega
  clear e41 first41 second41 _collar41

  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42] at e42
  obtain ⟨k42,hk42,first42,second42⟩ := high_arithmetic 2 2 _ _ _ e42
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by omega
  have middle42 : (2+((B 42 : Nat)+k42)/10)/10=0 := by omega
  simp only [middle42,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first42 second42
  have a43 : (A 43 : Nat)=4 := by omega
  have b43 : (B 43 : Nat)=3 ∨ (B 43 : Nat)=11 ∨ (B 43 : Nat)=12 := by
    rcases b42 with nine|ten <;> omega
  clear e42 first42 second42

  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43] at e43
  obtain ⟨k43,hk43,first43,second43,_collar43⟩ :=
    low_arithmetic_with_collar 4 4 _ _ _ e43
  have q43bound : ((B 43 : Nat)+k43)/10≤1 := by
    have hb := boundB 43
    omega
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first43 second43
  have a44options : (A 44 : Nat)=8 ∨ (A 44 : Nat)=9 := by omega
  clear e43 _collar43

  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  have a45 : (A 45 : Nat)=16 :=
    moving45_head _ _ _ _ (boundA 45) (boundB 45) e45

  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,first44,second44⟩ := high_arithmetic 8 _ _ _ _ e44
  have q44bound : ((B 44 : Nat)+k44)/10≤1 := by
    have hb := boundB 44
    omega
  have a44 : (A 44 : Nat)=8 := by
    rcases a44options with eight|nine
    · exact eight
    · rw [nine,a45] at first44
      have middle : (9+((B 44 : Nat)+k44)/10)/10≤1 := by omega
      simp only [Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at first44
      omega
  have q43 : ((B 43 : Nat)+k43)/10=0 := by omega
  have b43three : (B 43 : Nat)=3 := by
    rcases b43 with three|eleven|twelve <;> omega
  rw [b43three] at second43
  have b44range : 6≤(B 44 : Nat) ∧ (B 44 : Nat)≤7 := by omega
  rw [a44] at second44
  have q44 : ((B 44 : Nat)+k44)/10=0 := by omega
  simp only [q44,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at second44
  have b45range : 14≤(B 45 : Nat) ∧ (B 45 : Nat)≤15 := by omega
  rw [a45] at e45
  have a46range : 9≤(A 46 : Nat) ∧ (A 46 : Nat)≤12 :=
    moving45_next_head_range _ _ _ b45range.1 b45range.2 e45
  clear e44 e45 first44 second44 first43 second43

  exact phase46_middle_head_impossible A B h a46range

/-- The two actual source triples share their own deeper carries.
They force phase40 [5,18], excluded by the original local clocks. -/
theorem right228_phase38_prefix44_six_eight_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a38 : coeff (R 38) 0=4) (b38 : coeff (R 38) 1=4)
    (c38 : coeff (R 38) 2=6 ∨ coeff (R 38) 2=8) : False := by
  let C := coeff (R 38) 2
  let K := exitCarry ((R 38).drop 3).reverse (tableFrame 38).highIn
  have kbound : K≤1 := actual_suffix_bound R h (38 : Fin 228) 3
  have len38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have len39 : 3≤(R (39 : Nat)).length := hw (39 : Fin 228)
  have len40 : 3≤(R (40 : Nat)).length := hw (40 : Fin 228)
  have row38 := split_three (R 38) len38
  rw [a38,b38] at row38
  have edge38 := h 38 (by decide)
  change Accept (rightFrame (tableFrame 38) 0 8 16)
    ([8,8]++R 38) ([16,16]++R 39) at edge38
  rw [row38] at edge38
  have actual38 := high_three (tableFrame 38) 8 4 4 C 0 8 16
    ((R 38).drop 3) (R 39) rfl rfl len39 edge38
  change highPairValue 8 4 0 ((4+(C+K)/10)/10)=coeff (R 39) 0 ∧
    highPairValue 4 4 0 ((C+K)/10)=coeff (R 39) 1 ∧
    highPairValue 4 C 0 K=coeff (R 39) 2 at actual38
  have coptions : C=6 ∨ C=8 := c38
  have q : (C+K)/10=0 := by omega
  obtain ⟨first38,second38,third38⟩ := actual38
  simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at first38 second38 third38
  have a39 : coeff (R 39) 0=12 := by omega
  have b39 : coeff (R 39) 1=8 := by omega
  have c39range : 10≤coeff (R 39) 2 ∧ coeff (R 39) 2≤12 := by omega

  let K39 := exitCarry ((R 39).drop 3).reverse (tableFrame 39).highIn
  have kb39 : K39≤1 := actual_suffix_bound R h (39 : Fin 228) 3
  have row39 := split_three (R 39) len39
  rw [a39,b39] at row39
  have edge39 := h 39 (by decide)
  change Accept (rightFrame (tableFrame 39) 1 7 14)
    ([16,16]++R 39) ([14,14]++R 40) at edge39
  rw [row39] at edge39
  have actual39 := low_three (tableFrame 39) 16 12 8 (coeff (R 39) 2) 1 7 14
    ((R 39).drop 3) (R 40) rfl rfl len40 edge39
  change lowJointValue 12 8 1 ((coeff (R 39) 2+K39)/10)=
    (coeff (R 40) 0,coeff (R 40) 1) ∧
    lowJointValue 8 (coeff (R 39) 2) 1 K39=
    (coeff (R 40) 1,coeff (R 40) 2) at actual39
  have q39 : (coeff (R 39) 2+K39)/10=1 := by omega
  have first39 := congrArg Prod.fst actual39.1
  have second39 := congrArg Prod.snd actual39.1
  simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
    Prod.fst,Prod.snd,q39,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at first39 second39
  have a40 : coeff (R 40) 0=5 := by omega
  have b40 : coeff (R 40) 1=18 := by omega

  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have ca40 : (capA 0 R ret (40 : Fin 228) : Nat)=5 := by
    change (R 40).headD 0=5
    simpa only [coeff_zero] using a40
  have cb40 : (capB 0 R ret (40 : Fin 228) : Nat)=18 := by
    change (R 40).tail.headD 0=18
    simpa only [coeff_one] using b40
  exact prefix_orbit_phase40_ne_5_18 (capA 0 R ret) (capB 0 R ret)
    orbit ca40 cb40

end N76RightPhaseFortyPair518
#print axioms N76RightPhaseFortyPair518.prefix_orbit_phase40_ne_5_18
#print axioms N76RightPhaseFortyPair518.right228_phase38_prefix44_six_eight_impossible
