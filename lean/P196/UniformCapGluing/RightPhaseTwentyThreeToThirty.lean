import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED.
Stationary phases23..29 and the true moving30 collar constrain head23<=14.
Original variable widths>=3 are retained. No cap witness or actual196 entry.
Shared support reuses Head16Five; the distinct23..30 proof is new.
-/
namespace N76RightPhaseTwentyThreeToThirty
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

private theorem low_arithmetic_guard (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hc,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs


private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem moving30_heads (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge true true 2 a b y z) : a=2 ∨ a=11 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hd : (b+(e+k)/10)/10≤1 := by omega
  have hf :
      (a+2/10)%10+(2+(a+(b+(e+k)/10)/10)/10)%10 =
        (2+2/10)%10+(2+2/10)%10 := by
    by_cases hfirst :
        (a+2/10)%10+(2+(a+(b+(e+k)/10)/10)/10)%10 =
          (2+2/10)%10+(2+2/10)%10
    · exact hfirst
    · simp [localStep,hfirst] at hs
      simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.add_zero] using hs.1
  have hh : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+(e+k)/10)/10)/10) hh with h0|h1
  · rw [h0] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega
  · rw [h1] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega

private theorem low23_upper (a b y z : Nat)
    (ha : a≤14) (hb : b≤18)
    (h : LocalEdge false false 10 a b y z) : y≤10 := by
  obtain ⟨k,hk,hc,he,_⟩ := low_arithmetic_guard 10 a b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with h0|h1
  all_goals
    first | rw [h0] at hc he | rw [h1] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    omega



private theorem low29_selection (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (hy : y=2 ∨ y=11)
    (h : LocalEdge false false 10 a b y z) : (a=10 ∧ y=2) ∨ (a=15 ∧ y=11) := by
  obtain ⟨k,hk,hc,he,_⟩ := low_arithmetic_guard 10 a b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with h0|h1
  · rw [h0] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    right
    constructor <;> omega
  · rw [h1] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    left
    constructor <;> omega


private theorem low27_selection (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (hy : y=5 ∨ y=14)
    (h : LocalEdge false false 16 a b y z) : a=12 ∨ a=16 := by
  obtain ⟨k,hk,hc,he,_⟩ := low_arithmetic_guard 16 a b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with h0|h1
  · rw [h0] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    left
    omega
  · rw [h1] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    right
    omega


private theorem low25_selection (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (hy : y=4 ∨ y=8 ∨ y=13 ∨ y=17)
    (h : LocalEdge false false 4 a b y z) : a=2 ∨ a=4 ∨ a=6 ∨ a=8 := by
  obtain ⟨k,hk,hc,he,_⟩ := low_arithmetic_guard 4 a b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with h0|h1
  all_goals
    first | rw [h0] at hc he | rw [h1] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    omega



private theorem low23_selection (a b y z : Nat)
    (ha : a≤14) (hb : b≤18)
    (hy : y=0 ∨ y=2 ∨ y=4 ∨ y=6)
    (h : LocalEdge false false 10 a b y z) : (a=9 ∨ a=10 ∨ a=11 ∨ a=12) ∧ y+18=2*a ∧ 9≤b := by
  obtain ⟨k,hk,hc,he,_⟩ := low_arithmetic_guard 10 a b y z h
  have hq : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hq with h0|h1
  · rw [h0] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    omega
  · rw [h1] at hc he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hc he
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem high28_selection (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (hy : y=10 ∨ y=15)
    (h : LocalEdge true false 14 a b y z) : (a=5 ∨ a=14) ∧ y=10 := by
  obtain ⟨k,hk,he,_⟩ := high_arithmetic 14 a b y z h
  have hq : (b+k)/10≤1 := by omega
  have hq' : (a+(b+k)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+k)/10)/10) hq' with h0|h1
  · rw [h0] at he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    exact ⟨Or.inl (by omega),by omega⟩
  · rw [h1] at he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    exact ⟨Or.inr (by omega),by omega⟩


private theorem high26_selection (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (hy : y=12 ∨ y=16)
    (h : LocalEdge true false 8 a b y z) : a=4 ∨ a=8 ∨ a=13 ∨ a=17 := by
  obtain ⟨k,hk,he,_⟩ := high_arithmetic 8 a b y z h
  have hq : (b+k)/10≤1 := by omega
  have hq' : (a+(b+k)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+k)/10)/10) hq' with h0|h1
  all_goals
    first | rw [h0] at he | rw [h1] at he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    omega


private theorem high24_selection (a b y z : Nat)
    (ha : a≤10) (hb : b≤18)
    (hy : y=2 ∨ y=4 ∨ y=6 ∨ y=8)
    (h : LocalEdge true false 2 a b y z) : (a=0 ∨ a=2 ∨ a=4 ∨ a=6) ∧ y=a+2 := by
  obtain ⟨k,hk,he,_⟩ := high_arithmetic 2 a b y z h
  have hq : (b+k)/10≤1 := by omega
  have hq' : (a+(b+k)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+k)/10)/10) hq' with h0|h1
  · rw [h0] at he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    constructor <;> omega
  · rw [h1] at he
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    omega


/-- The actual moving30 collar, propagated backward through the seven
stationary23..29 edges, restricts every small phase23 head. -/
theorem prefix_orbit_phase23_small_to_phase30
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a23 : (A (23 : Fin 228) : Nat)≤14) :
    ((A (23 : Fin 228) : Nat)=9 ∨ (A (23 : Fin 228) : Nat)=10 ∨
      (A (23 : Fin 228) : Nat)=11 ∨ (A (23 : Fin 228) : Nat)=12) ∧
    (A (24 : Fin 228) : Nat)+18=2*(A (23 : Fin 228) : Nat) ∧
    (A (25 : Fin 228) : Nat)=(A (24 : Fin 228) : Nat)+2 ∧
    (A (29 : Fin 228) : Nat)=10 ∧ (A (30 : Fin 228) : Nat)=2 ∧
    9≤(B (23 : Fin 228) : Nat) := by
  have abound (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have bbound (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have h23 := h (23 : Fin 228)
  change LocalEdge false false 10 (A 23) (B 23) (A 24) (B 24) at h23
  have a24upper := low23_upper _ _ _ _ a23 (bbound 23) h23
  have h30 := h (30 : Fin 228)
  change LocalEdge true true 2 (A 30) (B 30) (A 31) (B 31) at h30
  have s30 := moving30_heads _ _ _ _ (abound 30) (bbound 30) h30
  have h29 := h (29 : Fin 228)
  change LocalEdge false false 10 (A 29) (B 29) (A 30) (B 30) at h29
  have s29 := low29_selection _ _ _ _ (abound 29) (bbound 29) s30 h29
  have a29cases : (A (29 : Fin 228) : Nat)=10 ∨
      (A (29 : Fin 228) : Nat)=15 := by
    rcases s29 with hs|hs
    · exact Or.inl hs.1
    · exact Or.inr hs.1
  have h28 := h (28 : Fin 228)
  change LocalEdge true false 14 (A 28) (B 28) (A 29) (B 29) at h28
  have s28 := high28_selection _ _ _ _ (abound 28) (bbound 28) a29cases h28
  have h27 := h (27 : Fin 228)
  change LocalEdge false false 16 (A 27) (B 27) (A 28) (B 28) at h27
  have s27 := low27_selection _ _ _ _ (abound 27) (bbound 27) s28.1 h27
  have h26 := h (26 : Fin 228)
  change LocalEdge true false 8 (A 26) (B 26) (A 27) (B 27) at h26
  have s26 := high26_selection _ _ _ _ (abound 26) (bbound 26) s27 h26
  have h25 := h (25 : Fin 228)
  change LocalEdge false false 4 (A 25) (B 25) (A 26) (B 26) at h25
  have s25 := low25_selection _ _ _ _ (abound 25) (bbound 25) s26 h25
  have h24 := h (24 : Fin 228)
  change LocalEdge true false 2 (A 24) (B 24) (A 25) (B 25) at h24
  have s24 := high24_selection _ _ _ _ a24upper (bbound 24) s25 h24
  have s23 := low23_selection _ _ _ _ a23 (bbound 23) s24.1 h23
  have a30 : (A (30 : Fin 228) : Nat)=2 := by
    rcases s29 with hs|hs
    · exact hs.2
    · have a29 := s28.2
      omega
  exact ⟨s23.1,s23.2.1,s24.2,s28.2,a30,s23.2.2⟩

/-- Physical version for the original228 right-cap rows at rotation0.
The widths may vary and only their lower bound3 is assumed. -/
theorem right228_phase23_small_to_phase30
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0≤14) :
    (coeff (R 23) 0=9 ∨ coeff (R 23) 0=10 ∨
      coeff (R 23) 0=11 ∨ coeff (R 23) 0=12) ∧
    coeff (R 24) 0+18=2*coeff (R 23) 0 ∧
    coeff (R 25) 0=coeff (R 24) 0+2 ∧
    coeff (R 29) 0=10 ∧ coeff (R 30) 0=2 ∧ 9≤coeff (R 23) 1 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start : (capA 0 R ret (23 : Fin 228) : Nat)≤14 := by
    change (R 23).headD 0≤14
    simpa only [coeff_zero] using a23
  have trace := prefix_orbit_phase23_small_to_phase30
    (capA 0 R ret) (capB 0 R ret) orbit start
  change ((R 23).headD 0=9 ∨ (R 23).headD 0=10 ∨
      (R 23).headD 0=11 ∨ (R 23).headD 0=12) ∧
    (R 24).headD 0+18=2*(R 23).headD 0 ∧
    (R 25).headD 0=(R 24).headD 0+2 ∧
    (R 29).headD 0=10 ∧ (R 30).headD 0=2 ∧
    9≤(R 23).tail.headD 0 at trace
  simpa only [coeff_zero,coeff_one] using trace

end N76RightPhaseTwentyThreeToThirty
#print axioms N76RightPhaseTwentyThreeToThirty.prefix_orbit_phase23_small_to_phase30
#print axioms N76RightPhaseTwentyThreeToThirty.right228_phase23_small_to_phase30
