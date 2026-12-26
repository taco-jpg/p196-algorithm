import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, OUTSIDE ALL FROZEN NATIVE INPUTS.

Actual phase38 prefix[4,4,c], c=10 or11, cannot reach the original
moving45 collar. The original stationary38..43 third-coefficient
projections share each real suffix exit. They force phase44 head9,
which the stationary44/moving45 pair excludes.

This is a complete exclusion of the stated physical prefix, with
independently variable original phase widths at least three.
No global rank, independent exterior port, C14 realization, or196
entry assertion is used.
-/
namespace N76RightPhaseThirtyEightPrefix4410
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

/- Exact existing private support; zero new mathematical credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact existing private support; zero new mathematical credit. -/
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

/- Exact existing private support; zero new mathematical credit. -/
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

/- Exact existing private support; zero new mathematical credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact existing private support; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact existing private support; zero new mathematical credit. -/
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

/- Exact existing private support; zero new mathematical credit. -/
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

/- Exact existing private support; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact existing private support; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact existing private support; zero new mathematical credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact existing private support; zero new mathematical credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem actual_high_three
    (f : CapFrame) (u v l d a b c : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=1) (hZ : f.targetLeft.length=0)
    (h0 : exitCarry [u] l=u/10)
    (hL : exitCarry [u,u] l=u/10) (hz : 3≤Z.length)
    (edge : Accept (rightFrame f l d v) ([u,u]++a::b::c::T) ([v,v]++Z)) :
    highPairValue u a (u/10)
        ((b+(c+exitCarry T.reverse f.highIn)/10)/10)=coeff Z 0 ∧
    highPairValue a b (u/10)
        ((c+exitCarry T.reverse f.highIn)/10)=coeff Z 1 ∧
    highPairValue b c ((a+u/10)/10)
        (exitCarry T.reverse f.highIn)=coeff Z 2 := by
  have zlen : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pa := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hH (by simp [hZ]) (by omega) edge
  have pb := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hH (by simp [hZ]) (by omega) edge
  have pc := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hH (by simp [hZ]) zlen edge
  have low3 : exitCarry [u,u,a] l=(a+u/10)/10 := by
    change exitCarry ([u,u]++[a]) l=(a+u/10)/10
    rw [exit_append,hL]
    rfl
  rw [h0,reverse_exit,reverse_exit] at pa
  rw [hL,reverse_exit] at pb
  rw [low3] at pc
  exact ⟨pa,pb,pc⟩

private theorem actual_low_three
    (f : CapFrame) (u v l d a b c : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=0) (hZ : f.targetLeft.length=0)
    (hL : exitCarry [u,u] l=u/10) (hz : 3≤Z.length)
    (edge : Accept (rightFrame f l d v) ([u,u]++a::b::c::T) ([v,v]++Z)) :
    lowJointValue a b (u/10)
        ((c+exitCarry T.reverse f.highIn)/10)=(coeff Z 0,coeff Z 1) ∧
    lowJointValue b c ((a+u/10)/10)
        (exitCarry T.reverse f.highIn)=(coeff Z 1,coeff Z 2) := by
  have zlen : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pab := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hH (by simp [hZ]) (by omega) edge
  have pbc := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hH (by simp [hZ]) zlen edge
  have low3 : exitCarry [u,u,a] l=(a+u/10)/10 := by
    change exitCarry ([u,u]++[a]) l=(a+u/10)/10
    rw [exit_append,hL]
    rfl
  rw [hL,reverse_exit] at pab
  rw [low3] at pbc
  exact ⟨pab,pbc⟩

private theorem moving45_large_impossible (a b y z : Nat)
    (al : 17≤a) (au : a≤18) (bu : b≤18)
    (edge : LocalEdge false true 16 a b y z) : False := by
  rcases edge with ⟨e,k,he,hk,_hm,hs⟩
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

private theorem orbit_phase44_nine_impossible
    (A B : Fin 228 → Fin 19)
    (orbit : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a44 : (A (44 : Fin 228) : Nat)=9) : False := by
  have edge44 := orbit (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at edge44
  rw [a44] at edge44
  obtain ⟨k,hk,ha,_hb⟩ := high_arithmetic 8 9 _ _ _ edge44
  have bb : (B 44 : Nat)≤18 := Nat.le_of_lt_succ (B 44).isLt
  have q : ((B 44 : Nat)+k)/10≤1 := by omega
  change (A 45 : Nat)=9+(8+(9+((B 44 : Nat)+k)/10)/10)%10 at ha
  have alo : 17≤(A 45 : Nat) := by
    rcases carry_cases (((B 44 : Nat)+k)/10) q with hq | hq <;>
      simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ha <;> omega
  have ahi : (A 45 : Nat)≤18 := Nat.le_of_lt_succ (A 45).isLt
  have edge45 := orbit (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at edge45
  exact moving45_large_impossible _ _ _ _ alo ahi
    (Nat.le_of_lt_succ (B 45).isLt) edge45

private theorem orbit_phase42_two_eight_impossible
    (A B : Fin 228 → Fin 19)
    (orbit : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a42 : (A (42 : Fin 228) : Nat)=2)
    (b42 : (B (42 : Fin 228) : Nat)=8) : False := by
  have edge42 := orbit (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at edge42
  rw [a42,b42] at edge42
  obtain ⟨k42,hk42,ha43,hb43⟩ := high_arithmetic 2 2 8 _ _ edge42
  have q42 : (8+k42)/10=0 := by omega
  rw [q42] at ha43 hb43
  have a43 : (A 43 : Nat)=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using ha43
  have b43 : (B 43 : Nat)=10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hb43
  have edge43 := orbit (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at edge43
  rw [a43,b43] at edge43
  obtain ⟨k43,hk43,ha44,_hb44⟩ := low_arithmetic 4 4 10 _ _ edge43
  have q43 : (10+k43)/10=1 := by omega
  rw [q43] at ha44
  have a44 : (A 44 : Nat)=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using ha44
  exact orbit_phase44_nine_impossible A B orbit a44

/-- Original phase38 prefix[4,4,10] or[4,4,11] is impossible.
Every third-coefficient recurrence uses the actual same-word suffix exit. -/
theorem right228_phase38_prefix4410_4411_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a38 : coeff (R 38) 0=4) (b38 : coeff (R 38) 1=4)
    (c38 : coeff (R 38) 2=10 ∨ coeff (R 38) 2=11) : False := by
  let C := fun p : Nat => coeff (R p) 2
  let T := fun p : Nat => (R p).drop 3
  let K := fun p : Nat => exitCarry (T p).reverse (tableFrame (p%76)).highIn
  have kbound (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have hk38 : K 38≤1 := kbound (38 : Fin 228)
  have hk39 : K 39≤1 := kbound (39 : Fin 228)
  have hk40 : K 40≤1 := kbound (40 : Fin 228)
  have hk41 : K 41≤1 := kbound (41 : Fin 228)
  have hk42 : K 42≤1 := kbound (42 : Fin 228)
  have hk43 : K 43≤1 := kbound (43 : Fin 228)
  have c38lo : 10≤C 38 := by dsimp [C]; omega
  have c38hi : C 38≤11 := by dsimp [C]; omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw

  have row38 := split_three (R 38) (hw (38 : Fin 228))
  rw [a38,b38] at row38
  change R 38=4::4::C 38::T 38 at row38
  have edge38 := h 38 (by decide)
  change Accept (rightFrame (tableFrame 38) 0 8 16)
    ([8,8]++R 38) ([16,16]++R 39) at edge38
  rw [row38] at edge38
  obtain ⟨h38a,h38b,h38c⟩ :=
    actual_high_three (tableFrame 38) 8 16 0 8 4 4 (C 38) (T 38) (R 39)
      (by rfl) (by rfl) (by rfl) (by rfl) (hw (39 : Fin 228)) edge38
  change highPairValue 8 4 0 ((4+(C 38+K 38)/10)/10)=coeff (R 39) 0 at h38a
  change highPairValue 4 4 0 ((C 38+K 38)/10)=coeff (R 39) 1 at h38b
  change highPairValue 4 (C 38) 0 (K 38)=C 39 at h38c
  have q38 : (C 38+K 38)/10=1 := by omega
  rw [q38] at h38a h38b
  have a39 : coeff (R 39) 0=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h38a.symm
  have b39 : coeff (R 39) 1=8 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h38b.symm
  simp only [highPairValue,q38,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at h38c
  have c39lo : 5≤C 39 := by omega
  have c39hi : C 39≤6 := by omega

  have row39 := split_three (R 39) (hw (39 : Fin 228))
  rw [a39,b39] at row39
  change R 39=12::8::C 39::T 39 at row39
  have edge39 := h 39 (by decide)
  change Accept (rightFrame (tableFrame 39) 1 7 14)
    ([16,16]++R 39) ([14,14]++R 40) at edge39
  rw [row39] at edge39
  obtain ⟨h39pair,h39third⟩ :=
    actual_low_three (tableFrame 39) 16 14 1 7 12 8 (C 39) (T 39) (R 40)
      (by rfl) (by rfl) (by rfl) (hw (40 : Fin 228)) edge39
  change lowJointValue 12 8 1 ((C 39+K 39)/10)=
    (coeff (R 40) 0,coeff (R 40) 1) at h39pair
  change lowJointValue 8 (C 39) 1 (K 39)=(coeff (R 40) 1,C 40) at h39third
  have q39 : (C 39+K 39)/10=0 := by omega
  rw [q39] at h39pair
  have a40 : coeff (R 40) 0=5 := by
    have ha := congrArg Prod.fst h39pair
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using ha.symm
  have b40 : coeff (R 40) 1=17 := by
    have hb := congrArg Prod.snd h39pair
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hb.symm
  have h39c := congrArg Prod.snd h39third
  change (C 39+(8+1)/10)%10+(C 39+K 39)%10=C 40 at h39c
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h39c
  have c40eq : C 40=2*C 39+K 39 := by omega
  have c40lo : 10≤C 40 := by omega
  have c40hi : C 40≤13 := by omega

  have row40 := split_three (R 40) (hw (40 : Fin 228))
  rw [a40,b40] at row40
  change R 40=5::17::C 40::T 40 at row40
  have edge40 := h 40 (by decide)
  change Accept (rightFrame (tableFrame 40) 1 5 10)
    ([14,14]++R 40) ([10,10]++R 41) at edge40
  rw [row40] at edge40
  obtain ⟨h40a,h40b,h40c⟩ :=
    actual_high_three (tableFrame 40) 14 10 1 5 5 17 (C 40) (T 40) (R 41)
      (by rfl) (by rfl) (by rfl) (by rfl) (hw (41 : Fin 228)) edge40
  change highPairValue 14 5 1 ((17+(C 40+K 40)/10)/10)=coeff (R 41) 0 at h40a
  change highPairValue 5 17 1 ((C 40+K 40)/10)=coeff (R 41) 1 at h40b
  change highPairValue 17 (C 40) 0 (K 40)=C 41 at h40c
  have q40 : (C 40+K 40)/10=1 := by omega
  rw [q40] at h40a h40b
  have a41 : coeff (R 41) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h40a.symm
  have b41 : coeff (R 41) 1=13 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h40b.symm
  simp only [highPairValue,q40,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at h40c
  have c41eq : C 41+1=C 40 := by omega
  have c41lo : 9≤C 41 := by omega
  have c41hi : C 41≤12 := by omega

  have row41 := split_three (R 41) (hw (41 : Fin 228))
  rw [a41,b41] at row41
  change R 41=10::13::C 41::T 41 at row41
  have edge41 := h 41 (by decide)
  change Accept (rightFrame (tableFrame 41) 1 1 2)
    ([10,10]++R 41) ([2,2]++R 42) at edge41
  rw [row41] at edge41
  obtain ⟨h41pair,h41third⟩ :=
    actual_low_three (tableFrame 41) 10 2 1 1 10 13 (C 41) (T 41) (R 42)
      (by rfl) (by rfl) (by rfl) (hw (42 : Fin 228)) edge41
  change lowJointValue 10 13 1 ((C 41+K 41)/10)=
    (coeff (R 42) 0,coeff (R 42) 1) at h41pair
  change lowJointValue 13 (C 41) 1 (K 41)=(coeff (R 42) 1,C 42) at h41third
  have q41bound : (C 41+K 41)/10≤1 := by omega
  have middle41 : (13+(C 41+K 41)/10)/10=1 := by omega
  have a42 : coeff (R 42) 0=2 := by
    have ha := congrArg Prod.fst h41pair
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,middle41,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using ha.symm
  have b42eq : coeff (R 42) 1=7+(C 41+K 41)/10 := by
    have hb := congrArg Prod.snd h41pair
    change (13+(10+1)/10)%10+(13+(C 41+K 41)/10)%10=coeff (R 42) 1 at hb
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb
    omega
  have q41notone : (C 41+K 41)/10≠1 := by
    intro one
    have b42 : coeff (R 42) 1=8 := by omega
    have a42' : (capA 0 R ret (42 : Fin 228) : Nat)=2 := by
      change (R 42).headD 0=2
      simpa only [coeff_zero] using a42
    have b42' : (capB 0 R ret (42 : Fin 228) : Nat)=8 := by
      change (R 42).tail.headD 0=8
      simpa only [coeff_one] using b42
    exact orbit_phase42_two_eight_impossible
      (capA 0 R ret) (capB 0 R ret) orbit a42' b42'
  have q41zero : (C 41+K 41)/10=0 := by omega
  have c41nine : C 41=9 := by omega
  have k41zero : K 41=0 := by omega
  have b42 : coeff (R 42) 1=7 := by omega
  rw [c41nine,k41zero] at h41third
  have c42nine : C 42=9 := by
    have hc := congrArg Prod.snd h41third
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hc.symm

  have row42 := split_three (R 42) (hw (42 : Fin 228))
  rw [a42,b42] at row42
  change R 42=2::7::C 42::T 42 at row42
  rw [c42nine] at row42
  have edge42 := h 42 (by decide)
  change Accept (rightFrame (tableFrame 42) 0 2 4)
    ([2,2]++R 42) ([4,4]++R 43) at edge42
  rw [row42] at edge42
  obtain ⟨h42a,h42b,h42c⟩ :=
    actual_high_three (tableFrame 42) 2 4 0 2 2 7 9 (T 42) (R 43)
      (by rfl) (by rfl) (by rfl) (by rfl) (hw (43 : Fin 228)) edge42
  change highPairValue 2 2 0 ((7+(9+K 42)/10)/10)=coeff (R 43) 0 at h42a
  change highPairValue 2 7 0 ((9+K 42)/10)=coeff (R 43) 1 at h42b
  change highPairValue 7 9 0 (K 42)=C 43 at h42c
  have q42bound : (9+K 42)/10≤1 := by omega
  have middle42 : (7+(9+K 42)/10)/10=0 := by omega
  rw [middle42] at h42a
  have a43 : coeff (R 43) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h42a.symm
  have b43 : coeff (R 43) 1=9 := by
    simpa only [highPairValue,middle42,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using h42b.symm
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at h42c
  have c43lo : 16≤C 43 := by omega
  have c43hi : C 43≤17 := by omega

  have row43 := split_three (R 43) (hw (43 : Fin 228))
  rw [a43,b43] at row43
  change R 43=4::9::C 43::T 43 at row43
  have edge43 := h 43 (by decide)
  change Accept (rightFrame (tableFrame 43) 0 4 8)
    ([4,4]++R 43) ([8,8]++R 44) at edge43
  rw [row43] at edge43
  obtain ⟨h43pair,_h43third⟩ :=
    actual_low_three (tableFrame 43) 4 8 0 4 4 9 (C 43) (T 43) (R 44)
      (by rfl) (by rfl) (by rfl) (hw (44 : Fin 228)) edge43
  change lowJointValue 4 9 0 ((C 43+K 43)/10)=
    (coeff (R 44) 0,coeff (R 44) 1) at h43pair
  have q43 : (C 43+K 43)/10=1 := by omega
  rw [q43] at h43pair
  have a44 : coeff (R 44) 0=9 := by
    have ha := congrArg Prod.fst h43pair
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using ha.symm
  have a44' : (capA 0 R ret (44 : Fin 228) : Nat)=9 := by
    change (R 44).headD 0=9
    simpa only [coeff_zero] using a44
  exact orbit_phase44_nine_impossible (capA 0 R ret) (capB 0 R ret) orbit a44'

end N76RightPhaseThirtyEightPrefix4410
#print axioms N76RightPhaseThirtyEightPrefix4410.right228_phase38_prefix4410_4411_impossible
