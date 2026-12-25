import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
Uncompiled symbolic exclusion of the actual phase8 pair(17,2).
The physical prefix orbit forces heads8..15 = [17,16,14,10,1,3,6,14].
The last head is incompatible with the original moving frame15 collar.
The accepted Pair179 proof supplies unchanged arithmetic and physical
projection support; its mathematical conclusion is not a premise here.
No rank certificate, independent physical suffix, common width or
actual196 entry is assumed. Acceptance awaits an actual canonical gate.
-/
namespace N76RightPhaseEightPair172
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

private theorem edge8 (y z : Nat)
    (h : LocalEdge true false 8 17 2 y z) : y=16 ∧ z=10 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 17 2 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge9 (y z : Nat)
    (h : LocalEdge false false 16 16 10 y z) :
    y=14 ∧ (z=1 ∨ z=2) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 16 16 10 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge10 (b y z : Nat) (hb : b=1 ∨ b=2)
    (h : LocalEdge true false 14 14 b y z) :
    y=10 ∧ (z=6 ∨ z=7) := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 14 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge11 (b y z : Nat) (hb : b=6 ∨ b=7)
    (h : LocalEdge false false 10 10 b y z) :
    y=1 ∧ 13≤z ∧ z≤16 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge12 (b y z : Nat) (bl : 13≤b) (bu : b≤16)
    (h : LocalEdge true false 2 1 b y z) :
    y=3 ∧ 5≤z ∧ z≤8 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 1 b y z h
  have hc : (b+k)/10=1 := by omega
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,hc,
    Nat.add_zero,Nat.zero_add] at hy hz
  omega

private theorem edge13 (b y z : Nat) (bl : 5≤b) (bu : b≤8)
    (h : LocalEdge false false 4 3 b y z) :
    y=6 ∧ 10≤z ∧ z≤17 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 4 3 b y z h
  have hc : (b+k)/10=0 := by omega
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,hc,
    Nat.add_zero,Nat.zero_add] at hy hz
  omega

private theorem edge14 (b y z : Nat) (bu : b≤18)
    (h : LocalEdge true false 8 6 b y z) : y=14 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 6 b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (6+(b+k)/10)/10=0 := by omega
  simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,ha,
    Nat.add_zero,Nat.zero_add] using hy

private theorem moving_head14_impossible (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false true 16 14 b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hd : (b+(e+k)/10)/10≤1 := by omega
  have hbad : 5+(14+(b+(e+k)/10)/10)%10≠14 := by omega
  simp [localStep,hbad] at hs

/-- An original228-phase two-cell prefix orbit cannot contain phase8
pair(17,2). This uses only its eight actual LocalEdge assumptions. -/
theorem prefix_orbit_phase8_ne_17_2
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B) :
    ¬ ((A (8 : Fin 228) : Nat)=17 ∧ (B (8 : Fin 228) : Nat)=2) := by
  rintro ⟨ha,hb⟩
  have h8 := h (8 : Fin 228)
  change LocalEdge true false 8 (A 8) (B 8) (A 9) (B 9) at h8
  rw [ha,hb] at h8
  have s8 := edge8 (A 9) (B 9) h8
  have h9 := h (9 : Fin 228)
  change LocalEdge false false 16 (A 9) (B 9) (A 10) (B 10) at h9
  rw [s8.1,s8.2] at h9
  have s9 := edge9 (A 10) (B 10) h9
  have h10 := h (10 : Fin 228)
  change LocalEdge true false 14 (A 10) (B 10) (A 11) (B 11) at h10
  rw [s9.1] at h10
  have s10 := edge10 (B 10) (A 11) (B 11) s9.2 h10
  have h11 := h (11 : Fin 228)
  change LocalEdge false false 10 (A 11) (B 11) (A 12) (B 12) at h11
  rw [s10.1] at h11
  have s11 := edge11 (B 11) (A 12) (B 12) s10.2 h11
  have h12 := h (12 : Fin 228)
  change LocalEdge true false 2 (A 12) (B 12) (A 13) (B 13) at h12
  rw [s11.1] at h12
  have s12 := edge12 (B 12) (A 13) (B 13) s11.2.1 s11.2.2 h12
  have h13 := h (13 : Fin 228)
  change LocalEdge false false 4 (A 13) (B 13) (A 14) (B 14) at h13
  rw [s12.1] at h13
  have s13 := edge13 (B 13) (A 14) (B 14) s12.2.1 s12.2.2 h13
  have h14 := h (14 : Fin 228)
  change LocalEdge true false 8 (A 14) (B 14) (A 15) (B 15) at h14
  rw [s13.1] at h14
  have s14 := edge14 (B 14) (A 15) (B 15)
    (Nat.le_of_lt_succ (B 14).isLt) h14
  have h15 := h (15 : Fin 228)
  change LocalEdge false true 16 (A 15) (B 15) (A 16) (B 16) at h15
  rw [s14] at h15
  exact moving_head14_impossible (B 15) (A 16) (B 16)
    (Nat.le_of_lt_succ (B 15).isLt) h15

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/-- The same exclusion holds for actual standalone right caps through
the existing physical projection at all228 phases. -/
theorem right228_phase8_ne_17_2
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length) :
    ¬ (coeff (R 8) 0=17 ∧ coeff (R 8) 1=2) := by
  intro hab
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  apply prefix_orbit_phase8_ne_17_2 (capA 0 R hr) (capB 0 R hr) hp
  constructor
  · change (R 8).headD 0=17
    simpa only [coeff,List.drop_zero] using hab.1
  · change (R 8).tail.headD 0=2
    cases he : R 8 with
    | nil => simpa [coeff,he] using hab.2
    | cons a T => simpa [coeff,he] using hab.2

#print axioms prefix_orbit_phase8_ne_17_2
#print axioms right228_phase8_ne_17_2
end N76RightPhaseEightPair172
