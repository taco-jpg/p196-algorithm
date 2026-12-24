import P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate

/-! New phase-nine second6/9 arithmetic, using original D12/D13 domains.
The previously accepted second3..5 case is not reproved here. -/
namespace UniformCapLeftTailDynamics.PhaseNineOtherArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def SixPair (w c a10 : Nat) : Prop :=
  (w=12 ∧ c=1 ∧ a10=0) ∨ (w=13 ∧ c=1 ∧ a10=0) ∨
  (w=17 ∧ c=0 ∧ a10=1) ∨ (w=18 ∧ c=0 ∧ a10=1)

def NinePair (w c a11 : Nat) : Prop :=
  (w=4 ∧ c=1 ∧ a11=1) ∨ (w=5 ∧ c=1 ∧ a11=1) ∨
  (w=7 ∧ c=0 ∧ a11=0) ∨ (w=8 ∧ c=0 ∧ a11=0)

/- The timeout repair separates bounded suffix masks from earlier
preimages. No physical context reaches these numeric case splits. -/
private theorem bounded_bit_cases (n : Nat) (hn : n≤1) :
    n=0 ∨ n=1 := by
  omega

private theorem bounded_nine_cases (n : Nat) (hn : n≤9) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by
  omega

private theorem bounded_fourteen_cases (n : Nat) (hn : n≤14) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by
  omega

private theorem bounded_eighteen_cases (n : Nat) (hn : n≤18) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 := by
  omega

private theorem six_middle_bound (w10 c10 z : Nat)
    (hw10 : w10≤18) (hc10 : c10≤1)
    (hz : z=4+(w10+c10)/10+(w10+1)%10) : z≤14 := by
  have hq : (w10+c10)/10≤1 := by omega
  have hm : (w10+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  omega

private theorem six_suffix_mask
    (z a x12 z12 a12 x13 : Nat)
    (hz : z≤14) (ha : a≤1) (ha12 : a12≤1)
    (hX12 : x12=(10+(z+a)/10)%10+1)
    (hZ12 : z12=(z+a)%10+(z+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    (z=10 ∨ z=12) ∧ a=1 := by
  rcases bounded_fourteen_cases z hz with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> rcases bounded_bit_cases a ha with rfl|rfl
  <;> rcases bounded_bit_cases a12 ha12 with rfl|rfl
  <;> subst x12
  <;> subst z12
  <;> subst x13
  <;> simp_all

private theorem six_preimage
    (w c w10 c10 z : Nat)
    (hw : w≤18) (hc : c≤1) (hc10 : c10≤1)
    (hout : (w+c)/10=1)
    (hW10 : w10=(w+c)%10+w%10)
    (hZ : z=4+(w10+c10)/10+(w10+1)%10)
    (hz : z=10 ∨ z=12) :
    SixPair w c ((w10+c10)/10) := by
  rcases bounded_eighteen_cases w hw with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> rcases bounded_bit_cases c hc with rfl|rfl
  <;> rcases bounded_bit_cases c10 hc10 with rfl|rfl
  <;> subst w10
  <;> subst z
  <;> simp_all [SixPair]

private theorem nine_suffix_mask
    (z a x12 z12 a12 x13 : Nat)
    (hz : z≤9) (ha : a≤1) (ha12 : a12≤1)
    (hX12 : x12=(15+(z+a)/10)%10+6)
    (hZ12 : z12=(z+a)%10+(z+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    (z=0 ∧ a=1) ∨ (z=2 ∧ a=1) ∨
      (z=5 ∧ a=0) ∨ (z=7 ∧ a=0) := by
  rcases bounded_nine_cases z hz with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> rcases bounded_bit_cases a ha with rfl|rfl
  <;> rcases bounded_bit_cases a12 ha12 with rfl|rfl
  <;> subst x12
  <;> subst z12
  <;> subst x13
  <;> simp_all

private theorem nine_preimage
    (w c w10 c10 z a : Nat)
    (hw : w≤18) (hc : c≤1) (hc10 : c10≤1)
    (hout : (w+c)/10=0) (hout10 : (w10+c10)/10=1)
    (hW10 : w10=(w+c)%10+(w+1)%10)
    (hZ : z=w10%10)
    (hmask : (z=0 ∧ a=1) ∨ (z=2 ∧ a=1) ∨
      (z=5 ∧ a=0) ∨ (z=7 ∧ a=0)) :
    NinePair w c a := by
  rcases bounded_eighteen_cases w hw with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> rcases bounded_bit_cases c hc with rfl|rfl
  <;> rcases bounded_bit_cases c10 hc10 with rfl|rfl
  <;> subst w10
  <;> subst z
  <;> simp_all [NinePair]

theorem late_six_pair
    (w c w10 c10 z11 a11 x12 z12 a12 x13 : Nat)
    (hw : w≤18) (hc : c≤1) (hw10 : w10≤18) (hc10 : c10≤1)
    (ha11 : a11≤1) (ha12 : a12≤1)
    (hout : (w+c)/10=1)
    (hW10 : w10=(w+c)%10+w%10)
    (hZ11 : z11=4+(w10+c10)/10+(w10+1)%10)
    (hX12 : x12=(10+(z11+a11)/10)%10+1)
    (hZ12 : z12=(z11+a11)%10+(z11+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    SixPair w c ((w10+c10)/10) ∧ a11=1 := by
  have hz : z11≤14 := six_middle_bound w10 c10 z11 hw10 hc10 hZ11
  obtain ⟨hmask,ha⟩ := six_suffix_mask z11 a11 x12 z12 a12 x13
    hz ha11 ha12 hX12 hZ12 hX13 hD12 hD13
  exact ⟨six_preimage w c w10 c10 z11 hw hc hc10
    hout hW10 hZ11 hmask,ha⟩

theorem late_nine_pair
    (w c w10 c10 z11 a11 x12 z12 a12 x13 : Nat)
    (hw : w≤18) (hc : c≤1) (hw10 : w10≤18) (hc10 : c10≤1)
    (ha11 : a11≤1) (ha12 : a12≤1)
    (hout : (w+c)/10=0) (hout10 : (w10+c10)/10=1)
    (hW10 : w10=(w+c)%10+(w+1)%10)
    (hZ11 : z11=w10%10)
    (hX12 : x12=(15+(z11+a11)/10)%10+6)
    (hZ12 : z12=(z11+a11)%10+(z11+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    NinePair w c a11 := by
  have hz : z11≤9 := by
    rw [hZ11]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hmask := nine_suffix_mask z11 a11 x12 z12 a12 x13
    hz ha11 ha12 hX12 hZ12 hX13 hD12 hD13
  exact nine_preimage w c w10 c10 z11 a11 hw hc hc10
    hout hout10 hW10 hZ11 hmask

#print axioms late_six_pair
#print axioms late_nine_pair
end UniformCapLeftTailDynamics.PhaseNineOtherArithmetic
