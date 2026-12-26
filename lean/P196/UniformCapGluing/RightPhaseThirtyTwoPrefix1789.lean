import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
SOURCE ONLY, UNCOMPILED, NOT SELECTED FOR A NATIVE GATE.

An actual phase32 prefix [17,8,9] has a restricted continuation through
the stationary phase32..36 edges and the genuine moving37 window.
The finite dual-nine latch uses the same physical suffix at phases32
and33, both original reverse inlets zero, and the real terminal border5.
The later stationary phase38..44 edges and moving45 collar exclude
two extreme third-column routes.

Every width premise is independent. No cap existence, full C8 exclusion,
actual196 entry, or acceptance by a compiler is asserted here.
Copied projection and prefix-relaxation support has no new discovery credit.
-/
namespace N76RightPhaseThirtyTwoPrefix1789
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseThirtyTwoZeroLatch
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact existing support copy; zero new mathematical credit. -/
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

/- Exact existing support copy; zero new mathematical credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact existing support copy; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact existing support copy; zero new mathematical credit. -/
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

/- Exact existing support copy; zero new mathematical credit. -/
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

/- Exact existing support copy; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact existing support copy; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact existing support copy; zero new mathematical credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact existing support copy; zero new mathematical credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact existing support copy; zero new mathematical credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact existing support copy; zero new mathematical credit. -/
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

/- Exact existing support copy; zero new mathematical credit. -/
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

private theorem phase39_head_selection
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (al : 16≤(A (39 : Fin 228) : Nat)) :
    ((A 40 : Nat)=14 ∨ (A 40 : Nat)=16) ∧
    ((A 42 : Nat)=2 ∨ (A 42 : Nat)=6) ∧
    ((A 44 : Nat)=8 ∨ (A 44 : Nat)=17) := by
  have ba (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have bb (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  obtain ⟨k39,hk39,h39a,_h39b⟩ := low_arithmetic 16 _ _ _ _ e39
  clear _h39b
  have q39 : ((B 39 : Nat)+k39)/10≤1 := by have hb := bb 39; omega
  change (A 40 : Nat)=((A 39 : Nat)+1)%10+
    ((A 39 : Nat)+((B 39 : Nat)+k39)/10)%10 at h39a
  have r40 : 13≤(A 40 : Nat) ∧ (A 40 : Nat)≤18 := by
    have ha := ba 39
    omega
  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  obtain ⟨k40,hk40,h40a,_h40b⟩ := high_arithmetic 14 _ _ _ _ e40
  clear _h40b
  have q40 : ((B 40 : Nat)+k40)/10≤1 := by have hb := bb 40; omega
  have middle40 : ((A 40 : Nat)+((B 40 : Nat)+k40)/10)/10=1 := by omega
  rw [middle40] at h40a
  change (A 41 : Nat)=((A 40 : Nat)+1)%10+5 at h40a
  have step40 : (A 41 : Nat)+4=(A 40 : Nat) := by omega
  have r41 : 9≤(A 41 : Nat) ∧ (A 41 : Nat)≤14 := by omega
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  obtain ⟨k41,hk41,h41a,_h41b,h41c⟩ := low_arithmetic_with_collar 10 _ _ _ _ e41
  clear _h41b
  have q41 : ((B 41 : Nat)+k41)/10≤1 := by have hb := bb 41; omega
  change (A 42 : Nat)=((A 41 : Nat)+1)%10+
    ((A 41 : Nat)+((B 41 : Nat)+k41)/10)%10 at h41a
  change (10+((A 41 : Nat)+((B 41 : Nat)+k41)/10)/10)%10=1 at h41c
  have middle41 : ((A 41 : Nat)+((B 41 : Nat)+k41)/10)/10=1 := by omega
  have upper42 : (A 42 : Nat)≤10 := by omega
  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  obtain ⟨k42,hk42,h42a,_h42b⟩ := high_arithmetic 2 _ _ _ _ e42
  clear _h42b
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by have hb := bb 42; omega
  change (A 43 : Nat)=(A 42 : Nat)%10+
    (2+((A 42 : Nat)+((B 42 : Nat)+k42)/10)/10)%10 at h42a
  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  obtain ⟨k43,hk43,h43a,_h43b,h43c⟩ := low_arithmetic_with_collar 4 _ _ _ _ e43
  clear _h43b
  have q43 : ((B 43 : Nat)+k43)/10≤1 := by have hb := bb 43; omega
  have outer43 : ((A 43 : Nat)+((B 43 : Nat)+k43)/10)/10≤1 := by
    have ha := ba 43
    omega
  change (4+((A 43 : Nat)+((B 43 : Nat)+k43)/10)/10)%10=4 at h43c
  have middle43 : ((A 43 : Nat)+((B 43 : Nat)+k43)/10)/10=0 := by omega
  change (A 44 : Nat)=(A 43 : Nat)%10+
    ((A 43 : Nat)+((B 43 : Nat)+k43)/10)%10 at h43a
  have step43 : (A 44 : Nat)=2*(A 43 : Nat)+((B 43 : Nat)+k43)/10 := by omega
  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,h44a,_h44b⟩ := high_arithmetic 8 _ _ _ _ e44
  clear _h44b
  have q44 : ((B 44 : Nat)+k44)/10≤1 := by have hb := bb 44; omega
  change (A 45 : Nat)=(A 44 : Nat)%10+
    (8+((A 44 : Nat)+((B 44 : Nat)+k44)/10)/10)%10 at h44a
  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  have a45 := moving45_head _ _ _ _ (ba 45) (bb 45) e45
  have a44 : (A 44 : Nat)=8 ∨ (A 44 : Nat)=17 := by
    have ha := ba 44
    omega
  have a43 : (A 43 : Nat)=4 ∨ (A 43 : Nat)=8 := by omega
  have a42 : (A 42 : Nat)=2 ∨ (A 42 : Nat)=6 := by omega
  have a41 : (A 41 : Nat)=10 ∨ (A 41 : Nat)=12 := by omega
  exact ⟨by omega,a42,a44⟩

private theorem phase38_eight_bad_second
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=8)
    (b38 : (B (38 : Fin 228) : Nat)=10 ∨ (B 38 : Nat)=11 ∨
      (B 38 : Nat)=15 ∨ (B 38 : Nat)=16) : False := by
  have e38 := h (38 : Fin 228)
  change LocalEdge true false 8 (A 38) (B 38) (A 39) (B 39) at e38
  rw [a38] at e38
  obtain ⟨k38,hk38,h38a,h38b⟩ := high_arithmetic 8 8 _ _ _ e38
  have q38 : ((B 38 : Nat)+k38)/10=1 := by omega
  rw [q38] at h38a h38b
  have a39 : (A 39 : Nat)=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h38a
  change (B 39 : Nat)=(B 38 : Nat)%10+9 at h38b
  have second39 : (B 39 : Nat)+1=(B 38 : Nat) := by omega
  have later := phase39_head_selection A B h (by omega)
  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  rw [a39] at e39
  obtain ⟨k39,hk39,h39a,h39b⟩ := low_arithmetic 16 16 _ _ _ e39
  change (A 40 : Nat)=7+(16+((B 39 : Nat)+k39)/10)%10 at h39a
  change (B 40 : Nat)=((B 39 : Nat)+1)%10+
    ((B 39 : Nat)+k39)%10 at h39b
  have q39 : ((B 39 : Nat)+k39)/10=1 := by omega
  have a40 : (A 40 : Nat)=14 := by omega
  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40] at e40
  obtain ⟨k40,hk40,h40a,h40b⟩ := high_arithmetic 14 14 _ _ _ e40
  have bound40 : (B 40 : Nat)≤18 := Nat.le_of_lt_succ (B 40).isLt
  have q40 : ((B 40 : Nat)+k40)/10≤1 := by omega
  have middle40 : (14+((B 40 : Nat)+k40)/10)/10=1 := by omega
  rw [middle40] at h40a
  have a41 : (A 41 : Nat)=10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40a
  change (B 41 : Nat)=((B 40 : Nat)+1)%10+
    (14+((B 40 : Nat)+k40)/10)%10 at h40b
  have upper41 : (B 41 : Nat)≤8 := by
    rcases b38 with hb|hb|hb|hb <;> omega
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41] at e41
  obtain ⟨k41,hk41,h41a,_h41b⟩ := low_arithmetic 10 10 _ _ _ e41
  clear _h41b
  have q41 : ((B 41 : Nat)+k41)/10=0 := by omega
  rw [q41] at h41a
  have a42 : (A 42 : Nat)=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h41a
  rcases later.2.1 with ha|ha <;> omega

private theorem phase38_nine_small_second
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=9)
    (b38 : (B (38 : Fin 228) : Nat)≤1) : False := by
  have e38 := h (38 : Fin 228)
  change LocalEdge true false 8 (A 38) (B 38) (A 39) (B 39) at e38
  rw [a38] at e38
  obtain ⟨k38,hk38,h38a,h38b⟩ := high_arithmetic 8 9 _ _ _ e38
  have q38 : ((B 38 : Nat)+k38)/10=0 := by omega
  rw [q38] at h38a h38b
  have a39 : (A 39 : Nat)=17 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h38a
  change (B 39 : Nat)=(B 38 : Nat)%10+9 at h38b
  have r39 : 9≤(B 39 : Nat) ∧ (B 39 : Nat)≤10 := by omega
  have later := phase39_head_selection A B h (by omega)
  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  rw [a39] at e39
  obtain ⟨k39,hk39,h39a,h39b⟩ := low_arithmetic 16 17 _ _ _ e39
  change (A 40 : Nat)=8+(17+((B 39 : Nat)+k39)/10)%10 at h39a
  change (B 40 : Nat)=((B 39 : Nat)+1)%10+
    ((B 39 : Nat)+k39)%10 at h39b
  have q39 : ((B 39 : Nat)+k39)/10=1 := by omega
  have a40 : (A 40 : Nat)=16 := by omega
  have upper40 : (B 40 : Nat)≤2 := by omega
  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40] at e40
  obtain ⟨k40,hk40,h40a,h40b⟩ := high_arithmetic 14 16 _ _ _ e40
  have q40 : ((B 40 : Nat)+k40)/10=0 := by omega
  rw [q40] at h40a h40b
  have a41 : (A 41 : Nat)=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40a
  change (B 41 : Nat)=((B 40 : Nat)+1)%10+6 at h40b
  have upper41 : (B 41 : Nat)≤9 := by omega
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41] at e41
  obtain ⟨k41,hk41,h41a,h41b⟩ := low_arithmetic 10 12 _ _ _ e41
  change (A 42 : Nat)=3+(12+((B 41 : Nat)+k41)/10)%10 at h41a
  have q41 : ((B 41 : Nat)+k41)/10=1 := by omega
  have a42 : (A 42 : Nat)=6 := by omega
  have second41 : (B 41 : Nat)=9 := by omega
  have one41 : k41=1 := by omega
  rw [second41,one41] at h41b
  have b42 : (B 42 : Nat)=0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h41b
  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42,b42] at e42
  obtain ⟨k42,hk42,h42a,h42b⟩ := high_arithmetic 2 6 0 _ _ e42
  have q42 : (0+k42)/10=0 := by omega
  rw [q42] at h42a h42b
  have a43 : (A 43 : Nat)=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h42a
  have b43 : (B 43 : Nat)=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h42b
  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43,b43] at e43
  obtain ⟨k43,hk43,h43a,_h43b⟩ := low_arithmetic 4 8 6 _ _ e43
  clear _h43b
  have q43 : (6+k43)/10=0 := by omega
  rw [q43] at h43a
  have a44 : (A 44 : Nat)=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h43a
  rcases later.2.2 with ha|ha <;> omega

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

private theorem phase32_drop_five (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 0=1) :
    (window (8::8::17::8::9::T) 0 0 [L] [8] []).drop 5 =
      window T 0 0 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

private theorem phase32_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a32 : coeff (R 32) 0=17) (b32 : coeff (R 32) 1=8)
    (c32 : coeff (R 32) 2=9)
    (k32 : exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=1)
    (k33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=1) :
    False := by
  let T : List Nat := (R 32).drop 3
  let U : List Nat := (R 33).drop 3
  have row32 := split_three (R 32) (hw (32 : Fin 228))
  rw [a32,b32,c32] at row32
  change R 32=17::8::9::T at row32
  have row33 : R 33=coeff (R 33) 0::coeff (R 33) 1::coeff (R 33) 2::U :=
    split_three (R 33) (hw (33 : Fin 228))
  have source_exit : exitCarry T.reverse 0=1 := k32
  have target_exit : exitCarry U.reverse 0=1 := k33
  have edge := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge
  rw [row32] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat := if exitCarry (8::8::17::8::9::T) 0=0 then 4 else 5
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have window32 :
      window (8::8::17::8::9::T) 0 0 [L] [8] [] =
        ([16,16]++R 33)++[5] := by
    have whole := edge.2.2.1
    change window (8::8::17::8::9::T) 0 0
      (if exitCarry (8::8::17::8::9::T) 0=0 then [4] else [5])
      (if exitCarry (8::8::17::8::9::T).reverse 0=0 then [8] else [8])
      (if exitCarry (8::8::17::8::9::T) 0=0 then [] else []) =
        []++([16,16]++R 33)++[5] at whole
    by_cases hl : exitCarry (8::8::17::8::9::T) 0=0 <;>
      by_cases hg : exitCarry (8::8::17::8::9::T).reverse 0=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 5) window32
  change (window (8::8::17::8::9::T) 0 0 [L] [8] []).drop 5 =
    (([16,16]++R 33)++[5]).drop 5 at tail
  rw [phase32_drop_five T L source_exit,row33] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply small_boundary_dual_nine_latch_impossible T 0 L
    (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

/-- Necessary inward conditions for the actual phase32 prefix [17,8,9].
All carries below are the reverse exits of the original drop-three suffixes
at their own table inlets. The widths are independent and only bounded below. -/
theorem right228_phase32_prefix1789_carry_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a32 : coeff (R 32) 0=17) (b32 : coeff (R 32) 1=8)
    (c32 : coeff (R 32) 2=9) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (K 32=0 ∨ K 33=0) ∧
    coeff (R 33) 0=16 ∧ coeff (R 33) 1=16 ∧ coeff (R 33) 2=17+K 32 ∧
    coeff (R 34) 0=14 ∧ coeff (R 34) 1=14 ∧
      coeff (R 34) 2=15+2*K 32+K 33 ∧
    coeff (R 35) 0=10 ∧ coeff (R 35) 1=10 ∧
      coeff (R 35) 2=11+2*K 32+K 33 ∧
    coeff (R 36) 0=2 ∧ coeff (R 36) 1=2 ∧
      coeff (R 36) 2=3+4*K 32+2*K 33+K 35 ∧
    4≤coeff (R 36) 2 ∧ coeff (R 36) 2≤7 ∧
    coeff (R 37) 0=4 ∧ coeff (R 37) 1=4 ∧
      coeff (R 37) 2=coeff (R 36) 2+2 ∧
    ((K 32=0 ∧ K 33=0 ∧ K 35=1) ∨
     (K 32=0 ∧ K 33=1 ∧ K 35=K 37) ∨
     (K 32=1 ∧ K 33=0 ∧ K 35=0)) := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  have hk32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have hk33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have hk34 : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have hk35 : K 35≤1 := actual_suffix_bound R h (35 : Fin 228) 3
  have hk36 : K 36≤1 := actual_suffix_bound R h (36 : Fin 228) 3
  have hk37 : K 37≤1 := actual_suffix_bound R h (37 : Fin 228) 3
  have no_double : K 32=0 ∨ K 33=0 := by
    by_cases z32 : K 32=0
    · exact Or.inl z32
    · have k32 : K 32=1 := by omega
      by_cases z33 : K 33=0
      · exact Or.inr z33
      · have k33 : K 33=1 := by omega
        exact (phase32_no_double_one R h hw a32 b32 c32 k32 k33).elim
  have len32 : 3≤(R (32 : Nat)).length := hw (32 : Fin 228)
  have len33 : 3≤(R (33 : Nat)).length := hw (33 : Fin 228)
  have len34 : 3≤(R (34 : Nat)).length := hw (34 : Fin 228)
  have len35 : 3≤(R (35 : Nat)).length := hw (35 : Fin 228)
  have len36 : 3≤(R (36 : Nat)).length := hw (36 : Fin 228)
  have len37 : 3≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have len38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have row32 := split_three (R 32) len32
  rw [a32,b32,c32] at row32
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [row32] at edge32
  have s32 := high_three (tableFrame 32) 8 17 8 9 0 8 16
    ((R 32).drop 3) (R 33) rfl rfl len33 edge32
  change highPairValue 8 17 0 ((8+(9+K 32)/10)/10)=coeff (R 33) 0 ∧
    highPairValue 17 8 0 ((9+K 32)/10)=coeff (R 33) 1 ∧
    highPairValue 8 9 1 (K 32)=coeff (R 33) 2 at s32
  have step33 : coeff (R 33) 0=16 ∧ coeff (R 33) 1=16 ∧
      coeff (R 33) 2=17+K 32 := by
    obtain ⟨h0,h1,h2⟩ := s32
    have q : (9+K 32)/10=K 32 := by omega
    have qq : (8+K 32)/10=0 := by omega
    simp only [highPairValue,q,qq,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at h0 h1 h2
    exact ⟨by omega,by omega,by omega⟩
  clear s32 row32 edge32
  have row33 := split_three (R 33) len33
  rw [step33.1,step33.2.1] at row33
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [row33] at edge33
  have s33 := low_three (tableFrame 33) 16 16 16 (coeff (R 33) 2) 1 7 14
    ((R 33).drop 3) (R 34) rfl rfl len34 edge33
  change lowJointValue 16 16 1 ((coeff (R 33) 2+K 33)/10)=
      (coeff (R 34) 0,coeff (R 34) 1) ∧
    lowJointValue 16 (coeff (R 33) 2) 1 (K 33)=
      (coeff (R 34) 1,coeff (R 34) 2) at s33
  have step34 : coeff (R 34) 0=14 ∧ coeff (R 34) 1=14 ∧
      coeff (R 34) 2=15+2*K 32+K 33 := by
    have q : (coeff (R 33) 2+K 33)/10=1 := by omega
    have h0 := congrArg Prod.fst s33.1
    have h1 := congrArg Prod.snd s33.1
    have h2 := congrArg Prod.snd s33.2
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.fst,Prod.snd,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h0 h1 h2
    exact ⟨by omega,by omega,by omega⟩
  clear s33 row33 edge33
  have row34 := split_three (R 34) len34
  rw [step34.1,step34.2.1] at row34
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [row34] at edge34
  have s34 := high_three (tableFrame 34) 14 14 14 (coeff (R 34) 2) 1 5 10
    ((R 34).drop 3) (R 35) rfl rfl len35 edge34
  change highPairValue 14 14 1 ((14+(coeff (R 34) 2+K 34)/10)/10)=
      coeff (R 35) 0 ∧
    highPairValue 14 14 1 ((coeff (R 34) 2+K 34)/10)=coeff (R 35) 1 ∧
    highPairValue 14 (coeff (R 34) 2) 1 (K 34)=coeff (R 35) 2 at s34
  have step35 : coeff (R 35) 0=10 ∧ coeff (R 35) 1=10 ∧
      coeff (R 35) 2=11+2*K 32+K 33 := by
    have q : (coeff (R 34) 2+K 34)/10=1 := by omega
    obtain ⟨h0,h1,h2⟩ := s34
    simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at h0 h1 h2
    exact ⟨by omega,by omega,by omega⟩
  clear s34 row34 edge34
  have row35 := split_three (R 35) len35
  rw [step35.1,step35.2.1] at row35
  have edge35 := h 35 (by decide)
  change Accept (rightFrame (tableFrame 35) 1 1 2)
    ([10,10]++R 35) ([2,2]++R 36) at edge35
  rw [row35] at edge35
  have s35 := low_three (tableFrame 35) 10 10 10 (coeff (R 35) 2) 1 1 2
    ((R 35).drop 3) (R 36) rfl rfl len36 edge35
  change lowJointValue 10 10 1 ((coeff (R 35) 2+K 35)/10)=
      (coeff (R 36) 0,coeff (R 36) 1) ∧
    lowJointValue 10 (coeff (R 35) 2) 1 (K 35)=
      (coeff (R 36) 1,coeff (R 36) 2) at s35
  have step36 : coeff (R 36) 0=2 ∧ coeff (R 36) 1=2 ∧
      coeff (R 36) 2=3+4*K 32+2*K 33+K 35 := by
    have q : (coeff (R 35) 2+K 35)/10=1 := by omega
    have h0 := congrArg Prod.fst s35.1
    have h1 := congrArg Prod.snd s35.1
    have h2 := congrArg Prod.snd s35.2
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.fst,Prod.snd,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h0 h1 h2
    exact ⟨by omega,by omega,by omega⟩
  clear s35 row35 edge35
  have range36 : 3≤coeff (R 36) 2 ∧ coeff (R 36) 2≤8 := by
    rcases no_double with hz|hz <;> omega
  have row36 := split_three (R 36) len36
  rw [step36.1,step36.2.1] at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have s36 := high_three (tableFrame 36) 2 2 2 (coeff (R 36) 2) 0 2 4
    ((R 36).drop 3) (R 37) rfl rfl len37 edge36
  change highPairValue 2 2 0 ((2+(coeff (R 36) 2+K 36)/10)/10)=
      coeff (R 37) 0 ∧
    highPairValue 2 2 0 ((coeff (R 36) 2+K 36)/10)=coeff (R 37) 1 ∧
    highPairValue 2 (coeff (R 36) 2) 0 (K 36)=coeff (R 37) 2 at s36
  have step37 : coeff (R 37) 0=4 ∧ coeff (R 37) 1=4 ∧
      coeff (R 37) 2=coeff (R 36) 2+2 := by
    have q : (coeff (R 36) 2+K 36)/10=0 := by omega
    obtain ⟨h0,h1,h2⟩ := s36
    simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at h0 h1 h2
    exact ⟨by omega,by omega,by omega⟩
  clear s36 row36 edge36
  have row37 := split_three (R 37) len37
  rw [step37.1,step37.2.1] at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have long38 : 2+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have s37 := actual_low_value (tableFrame 37) [4,4,4] ((R 37).drop 3)
    ([8,8]++R 38) 4 (coeff (R 37) 2) 0 4 8 2 rfl rfl long38 edge37
  change lowJointValue 4 (coeff (R 37) 2) 0 (K 37)=
    (coeff (R 38) 0,coeff (R 38) 1) at s37
  have h38a := congrArg Prod.fst s37
  have h38b := congrArg Prod.snd s37
  change 4+(4+(coeff (R 37) 2+K 37)/10)%10=coeff (R 38) 0 at h38a
  change coeff (R 37) 2%10+(coeff (R 37) 2+K 37)%10=coeff (R 38) 1 at h38b
  have q37 : (coeff (R 37) 2+K 37)/10≤1 := by omega
  have head38 : coeff (R 38) 0=8+(coeff (R 37) 2+K 37)/10 := by omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have no8 : coeff (R 38) 0=8 →
      (coeff (R 38) 1=10 ∨ coeff (R 38) 1=11 ∨
        coeff (R 38) 1=15 ∨ coeff (R 38) 1=16) → False := by
    intro ha hb
    apply phase38_eight_bad_second (capA 0 R ret) (capB 0 R ret) orbit
    · change (R 38).headD 0=8
      simpa only [coeff_zero] using ha
    · change (R 38).tail.headD 0=10 ∨ (R 38).tail.headD 0=11 ∨
        (R 38).tail.headD 0=15 ∨ (R 38).tail.headD 0=16
      simpa only [coeff_one] using hb
  have no9 : coeff (R 38) 0=9 → coeff (R 38) 1≤1 → False := by
    intro ha hb
    apply phase38_nine_small_second (capA 0 R ret) (capB 0 R ret) orbit
    · change (R 38).headD 0=9
      simpa only [coeff_zero] using ha
    · change (R 38).tail.headD 0≤1
      simpa only [coeff_one] using hb
  have not5 : coeff (R 37) 2≠5 := by
    intro hc
    have ha : coeff (R 38) 0=8 := by omega
    have hb : coeff (R 38) 1=10 ∨ coeff (R 38) 1=11 ∨
        coeff (R 38) 1=15 ∨ coeff (R 38) 1=16 := by omega
    exact no8 ha hb
  have not10 : coeff (R 37) 2≠10 := by
    intro hc
    have ha : coeff (R 38) 0=9 := by omega
    have hb : coeff (R 38) 1≤1 := by omega
    exact no9 ha hb
  have range36' : 4≤coeff (R 36) 2 ∧ coeff (R 36) 2≤7 := by omega
  have branches :
      (K 32=0 ∧ K 33=0 ∧ K 35=1) ∨
      (K 32=0 ∧ K 33=1 ∧ K 35=K 37) ∨
      (K 32=1 ∧ K 33=0 ∧ K 35=0) := by
    rcases carry_cases (K 32) hk32 with hz32|ho32
    · rcases carry_cases (K 33) hk33 with hz33|ho33
      · exact Or.inl ⟨hz32,hz33,by omega⟩
      · have same : K 35=K 37 := by
          apply Classical.byContradiction
          intro hne
          have ha : coeff (R 38) 0=8 := by omega
          have hb : coeff (R 38) 1=10 ∨ coeff (R 38) 1=11 ∨
              coeff (R 38) 1=15 ∨ coeff (R 38) 1=16 := by omega
          exact no8 ha hb
        exact Or.inr (Or.inl ⟨hz32,ho33,same⟩)
    · have hz33 : K 33=0 := by omega
      exact Or.inr (Or.inr ⟨ho32,hz33,by omega⟩)
  exact ⟨no_double,step33.1,step33.2.1,step33.2.2,
    step34.1,step34.2.1,step34.2.2,step35.1,step35.2.1,step35.2.2,
    step36.1,step36.2.1,step36.2.2,range36'.1,range36'.2,
    step37.1,step37.2.1,step37.2.2,branches⟩

end N76RightPhaseThirtyTwoPrefix1789
#print axioms N76RightPhaseThirtyTwoPrefix1789.right228_phase32_prefix1789_carry_refinement
