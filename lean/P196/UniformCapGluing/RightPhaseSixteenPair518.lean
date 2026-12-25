import P196.UniformCapGluing.RightPhaseSixteenFiveToTwentyTwo

/-!
Source-only exclusion of the actual phase16 pair(5,18).
The head16=5 trace forces the phase18 second to10; subsequent exact
prefix edges give phase23 head at most8. The original low23/u10 collar
requires a larger head. No q14, rank or cap-existence premise is used.
All claims require canonical compilation and official kernel replay.
-/
namespace N76RightPhaseSixteenPair518
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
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


open N76RightPhaseSixteenFiveToTwentyTwo

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem edge16 (y z : Nat)
    (h : LocalEdge true false 14 5 18 y z) : y=10 ∧ z=14 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 5 18 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge17 (y z : Nat)
    (h : LocalEdge false false 10 10 14 y z) :
    y=2 ∧ (z=9 ∨ z=10) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 14 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge18 (b y z : Nat) (hb : b=9 ∨ b=10) (zu : z≤9)
    (h : LocalEdge true false 2 2 b y z) : y=4 ∧ z=3 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge19 (y z : Nat)
    (h : LocalEdge false false 4 4 3 y z) :
    y=8 ∧ (z=6 ∨ z=7) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 4 4 3 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge20 (b y z : Nat) (hb : b=6 ∨ b=7)
    (h : LocalEdge true false 8 8 b y z) :
    y=16 ∧ (z=14 ∨ z=15) := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 8 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge21 (b y z : Nat) (hb : b=14 ∨ b=15)
    (h : LocalEdge false false 16 16 b y z) :
    y=14 ∧ 9≤z ∧ z≤12 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 16 16 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem moving22_small_head (b y z : Nat)
    (bl : 9≤b) (bu : b≤12)
    (h : LocalEdge true true 14 14 b y z) : y≤8 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hb : (b+(e+k)/10)/10≤1 := by omega
  have ha : (14+(b+(e+k)/10)/10)/10=1 := by omega
  have hp :
      (b+1)%10+(14+(b+(e+k)/10)/10)%10=y ∧
      (e+(b+1)/10)%10+(b+(e+k)/10)%10=z := by
    simpa [localStep,ha] using hs
  have rem : (14+(b+(e+k)/10)/10)%10=4+(b+(e+k)/10)/10 := by omega
  have first := hp.1
  rw [rem] at first
  have small : (b+1)%10≤3 := by omega
  omega

private theorem low23_forbids_small (a b y z : Nat)
    (au : a≤8) (bu : b≤18)
    (h : LocalEdge false false 10 a b y z) : False := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  have hb : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10=0 := by omega
  simp [localStep,ha] at hs

/-- The original prefix edges from phase16(5,18) contradict the
original low23 collar after the moving22 shift. -/
theorem prefix_orbit_phase16_ne_5_18
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B) :
    ¬ ((A (16 : Fin 228) : Nat)=5 ∧ (B (16 : Fin 228) : Nat)=18) := by
  intro start
  obtain ⟨_,_,_,_,_,_,_,bound19,_⟩ :=
    prefix_orbit_phase16_five_to_phase22_fourteen A B h start.1
  have h16 := h (16 : Fin 228)
  change LocalEdge true false 14 (A 16) (B 16) (A 17) (B 17) at h16
  rw [start.1,start.2] at h16
  have s16 := edge16 _ _ h16
  have h17 := h (17 : Fin 228)
  change LocalEdge false false 10 (A 17) (B 17) (A 18) (B 18) at h17
  rw [s16.1,s16.2] at h17
  have s17 := edge17 _ _ h17
  have h18 := h (18 : Fin 228)
  change LocalEdge true false 2 (A 18) (B 18) (A 19) (B 19) at h18
  rw [s17.1] at h18
  have s18 := edge18 _ _ _ s17.2 bound19 h18
  have h19 := h (19 : Fin 228)
  change LocalEdge false false 4 (A 19) (B 19) (A 20) (B 20) at h19
  rw [s18.1,s18.2] at h19
  have s19 := edge19 _ _ h19
  have h20 := h (20 : Fin 228)
  change LocalEdge true false 8 (A 20) (B 20) (A 21) (B 21) at h20
  rw [s19.1] at h20
  have s20 := edge20 _ _ _ s19.2 h20
  have h21 := h (21 : Fin 228)
  change LocalEdge false false 16 (A 21) (B 21) (A 22) (B 22) at h21
  rw [s20.1] at h21
  have s21 := edge21 _ _ _ s20.2 h21
  have h22 := h (22 : Fin 228)
  change LocalEdge true true 14 (A 22) (B 22) (A 23) (B 23) at h22
  rw [s21.1] at h22
  have s22 := moving22_small_head _ _ _ s21.2.1 s21.2.2 h22
  have h23 := h (23 : Fin 228)
  change LocalEdge false false 10 (A 23) (B 23) (A 24) (B 24) at h23
  exact low23_forbids_small _ _ _ _ s22 (Nat.le_of_lt_succ (B 23).isLt) h23

/-- Physical version for all original228 edges and variable widths>=3. -/
theorem right228_phase16_ne_5_18
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length) :
    ¬ (coeff (R 16) 0=5 ∧ coeff (R 16) 1=18) := by
  intro hab
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  apply prefix_orbit_phase16_ne_5_18 (capA 0 R hr) (capB 0 R hr) hp
  constructor
  · change (R 16).headD 0=5
    simpa only [coeff,List.drop_zero] using hab.1
  · change (R 16).tail.headD 0=18
    cases he : R 16 with
    | nil => simpa [coeff,he] using hab.2
    | cons a T => simpa [coeff,he] using hab.2

#print axioms prefix_orbit_phase16_ne_5_18
#print axioms right228_phase16_ne_5_18
end N76RightPhaseSixteenPair518
