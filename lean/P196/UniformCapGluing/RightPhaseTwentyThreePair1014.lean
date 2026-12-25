import P196.UniformCapGluing.RightPhaseTwentyThreeToThirty

/-!
SOURCE ONLY, UNCOMPILED.
Original phase23 pair(10,14) has two possible second coefficients at24.
Second24=9 contradicts the required head29; second24=10 contradicts
the required head30. Every edge23..29 is stationary; the imported
phase23..30 theorem uses the actual moving30 collar.
-/
namespace N76RightPhaseTwentyThreePair1014
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightPhaseTwentyThreeToThirty
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem low25_three (y z : Nat)
    (h : LocalEdge false false 4 4 3 y z) : y=8 ∧ 6≤z ∧ z≤7 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 4 4 3 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  all_goals omega


private theorem high26_six_seven (b y z : Nat) (bl : 6≤b) (bu : b≤7)
    (h : LocalEdge true false 8 8 b y z) : y=16 ∧ 14≤z ∧ z≤15 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 8 b y z h
  have zero : (b+k)/10=0 := by omega
  rw [zero] at hy hz
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  have bm : b%10=b := Nat.mod_eq_of_lt (by omega)
  rw [bm] at hz
  omega


private theorem low27_fourteen_fifteen (b y z : Nat)
    (bl : 14≤b) (bu : b≤15)
    (h : LocalEdge false false 16 16 b y z) : y=14 ∧ 9≤z ∧ z≤12 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 16 16 b y z h
  have one : (b+k)/10=1 := by omega
  rw [one] at hy
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  omega


private theorem high28_nine_twelve (b y z : Nat) (bl : 9≤b) (bu : b≤12)
    (h : LocalEdge true false 14 14 b y z) : z≤8 := by
  obtain ⟨k,hk,_hy,hz⟩ := high_arithmetic 14 14 b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with hc|hc
  all_goals rw [hc] at hz
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hz
  all_goals omega


private theorem low29_small (b y z : Nat) (bu : b≤8)
    (h : LocalEdge false false 10 10 b y z) : y=1 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 10 10 b y z h
  have zero : (b+k)/10=0 := by omega
  rw [zero] at hy
  simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hy


private theorem low23_pair1014 (y z : Nat)
    (h : LocalEdge false false 10 10 14 y z) :
    y=2 ∧ (z=9 ∨ z=10) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 14 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem high24_second9 (y z : Nat)
    (h : LocalEdge true false 2 2 9 y z) :
    y=4 ∧ 11≤z ∧ z≤12 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 9 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem high24_second10 (y z : Nat)
    (h : LocalEdge true false 2 2 10 y z) : y=4 ∧ z=3 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 10 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem low25_second11_12 (b y z : Nat) (bl : 11≤b) (bu : b≤12)
    (h : LocalEdge false false 4 4 b y z) : y=9 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 4 4 b y z h
  have one : (b+k)/10=1 := by omega
  rw [one] at hy
  simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hy

private theorem high26_head9 (b y z : Nat) (hb : b≤18)
    (h : LocalEdge true false 8 9 b y z) : y=17 ∨ y=18 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 9 b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with hc0|hc1
  · rw [hc0] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    exact Or.inl hy
  · rw [hc1] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    exact Or.inr hy

private theorem low27_head17_18 (a b y z : Nat)
    (ha : a=17 ∨ a=18) (hb : b≤18)
    (h : LocalEdge false false 16 a b y z) : 15≤y ∧ y≤18 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 a b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases ha with rfl|rfl <;>
    rcases carry_cases ((b+k)/10) hc with hc0|hc1
  all_goals
    first | rw [hc0] at hy | rw [hc1] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    omega

private theorem high28_head15_18 (a b y z : Nat)
    (al : 15≤a) (au : a≤18) (hb : b≤18)
    (h : LocalEdge true false 14 a b y z) : 11≤y := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 14 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have outer : (a+(b+k)/10)/10=1 := by omega
  have rem : (a+1)%10=a-9 := by omega
  rw [outer] at hy
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,rem] at hy
  omega

/-- The original stationary23..29 edges exclude phase23 pair(10,14).
The second24=9 branch fails at head29; the second24=10 branch fails at head30. -/
theorem prefix_orbit_phase23_ne_10_14
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a23 : (A (23 : Fin 228) : Nat)=10)
    (b23 : (B (23 : Fin 228) : Nat)=14) : False := by
  have abound : (A (23 : Fin 228) : Nat)≤14 := by omega
  obtain ⟨_heads23,_eq24,_eq25,a29,a30,_b23⟩ :=
    prefix_orbit_phase23_small_to_phase30 A B h abound
  have bound (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have h23 := h (23 : Fin 228)
  change LocalEdge false false 10 (A 23) (B 23) (A 24) (B 24) at h23
  rw [a23,b23] at h23
  obtain ⟨a24,second24⟩ := low23_pair1014 _ _ h23
  have h24 := h (24 : Fin 228)
  change LocalEdge true false 2 (A 24) (B 24) (A 25) (B 25) at h24
  rw [a24] at h24
  rcases second24 with nine24|ten24
  · rw [nine24] at h24
    obtain ⟨a25,bl25,bu25⟩ := high24_second9 _ _ h24
    have h25 := h (25 : Fin 228)
    change LocalEdge false false 4 (A 25) (B 25) (A 26) (B 26) at h25
    rw [a25] at h25
    have a26 := low25_second11_12 _ _ _ bl25 bu25 h25
    have h26 := h (26 : Fin 228)
    change LocalEdge true false 8 (A 26) (B 26) (A 27) (B 27) at h26
    rw [a26] at h26
    have a27 := high26_head9 _ _ _ (bound 26) h26
    have h27 := h (27 : Fin 228)
    change LocalEdge false false 16 (A 27) (B 27) (A 28) (B 28) at h27
    obtain ⟨al28,au28⟩ := low27_head17_18 _ _ _ _ a27 (bound 27) h27
    have h28 := h (28 : Fin 228)
    change LocalEdge true false 14 (A 28) (B 28) (A 29) (B 29) at h28
    have lower29 := high28_head15_18 _ _ _ _ al28 au28 (bound 28) h28
    omega
  · rw [ten24] at h24
    obtain ⟨a25,b25⟩ := high24_second10 _ _ h24
    have h25 := h (25 : Fin 228)
    change LocalEdge false false 4 (A 25) (B 25) (A 26) (B 26) at h25
    rw [a25,b25] at h25
    obtain ⟨a26,bl26,bu26⟩ := low25_three _ _ h25
    have h26 := h (26 : Fin 228)
    change LocalEdge true false 8 (A 26) (B 26) (A 27) (B 27) at h26
    rw [a26] at h26
    obtain ⟨a27,bl27,bu27⟩ := high26_six_seven _ _ _ bl26 bu26 h26
    have h27 := h (27 : Fin 228)
    change LocalEdge false false 16 (A 27) (B 27) (A 28) (B 28) at h27
    rw [a27] at h27
    obtain ⟨a28,bl28,bu28⟩ := low27_fourteen_fifteen _ _ _ bl27 bu27 h27
    have h28 := h (28 : Fin 228)
    change LocalEdge true false 14 (A 28) (B 28) (A 29) (B 29) at h28
    rw [a28] at h28
    have bu29 := high28_nine_twelve _ _ _ bl28 bu28 h28
    have h29 := h (29 : Fin 228)
    change LocalEdge false false 10 (A 29) (B 29) (A 30) (B 30) at h29
    rw [a29] at h29
    have one30 := low29_small _ _ _ bu29 h29
    omega

/-- Physical version at the original rotation0 with all row widths>=3. -/
theorem right228_phase23_ne_10_14
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=14) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first : (capA 0 R ret (23 : Fin 228) : Nat)=10 := by
    change (R 23).headD 0=10
    simpa only [coeff_zero] using a23
  have second : (capB 0 R ret (23 : Fin 228) : Nat)=14 := by
    change (R 23).tail.headD 0=14
    simpa only [coeff_one] using b23
  exact prefix_orbit_phase23_ne_10_14
    (capA 0 R ret) (capB 0 R ret) orbit first second

end N76RightPhaseTwentyThreePair1014
#print axioms N76RightPhaseTwentyThreePair1014.prefix_orbit_phase23_ne_10_14
#print axioms N76RightPhaseTwentyThreePair1014.right228_phase23_ne_10_14
