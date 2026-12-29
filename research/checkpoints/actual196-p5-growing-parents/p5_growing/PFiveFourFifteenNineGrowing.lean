import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Exact growing source profiles for P=[5,4,15,9,z], z=13 or14.
The complete source function and its actual carries are preserved. No age
bound forcing growth or occurrence on the actual orbit is assumed here. -/
namespace P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def GrowingProfile (q : Nat → Nat) (N z : Nat) : Prop :=
  carry q N = 1 ∧ q 0 = 14 ∧ q 1 = 9 ∧ q 2 = 5 ∧
  carry q 0 = 0 ∧ carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 0 ∧
  backCarry q N 0 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
  backCarry q N 5 ≤ 1 ∧
  ((z = 13 ∧
      ((q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧ backCarry q N 5 = 0) ∨
       (q 3 = 4 ∧ q 4 = 18 ∧ carry q 4 = 0 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 1) ∨
       (q 3 = 13 ∧ q 4 = 18 ∧ carry q 4 = 1 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 1 ∧ backCarry q N 4 = 1))) ∨
    (z = 14 ∧ q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1))

private theorem fringe_carries (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (i+1) = (q i + carry q i) / 10 ∧
      backCarry q N i = (q i + backCarry q N (i+1)) / 10 := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i+1) + backCarry q N (i-1)) =
      q i + q (i-1) + carry q i + backCarry q N i := by
  have hIndex : N-(i-1) = N-i+1 := by omega
  simpa only [backCarry, hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

private theorem scalar_g0 (x c b : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hb : b ≤ 1) (_he : 5+10*c = x+1) (_hr : 1=(x+b)/10) :
    x=14 ∧ c=1 := by omega

private theorem scalar_g1 (x c b d : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hb : b ≤ 1) (_hd : d ≤ 1) (_he : 4+10*(c+1)=x+14+1+b)
    (_hl : c=(x+1)/10) (_hr : b=(x+d)/10) :
    x=9 ∧ c=1 ∧ b=0 ∧ d=0 := by omega

private theorem scalar_g2 (x c d : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hd : d ≤ 1) (_he : 15+10*c=x+9+1)
    (_hl : c=(x+1)/10) (_hr : 0=(x+d)/10) :
    x=5 ∧ c=0 := by omega

private theorem scalar_g3 (x c b d : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hb : b ≤ 1) (_hd : d ≤ 1) (_he : 9+10*c=x+5+b)
    (_hl : c=x/10) (_hr : b=(x+d)/10) :
    (x=4 ∧ c=0 ∧ b=0) ∨ (x=13 ∧ c=1 ∧ b=1) := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hcCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem scalar_g4_low (z x c b d : Nat) (_hz : z=13 ∨ z=14)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_he : z+10*c=x+4+b) (_hl : c=x/10) (_hr : b=(x+d)/10) :
    (z=13 ∧ x=9 ∧ c=0 ∧ b=0 ∧ d=0) ∨
    (z=13 ∧ x=18 ∧ c=1 ∧ b=1) ∨
    (z=14 ∧ x=9 ∧ c=0 ∧ b=1 ∧ d=1) := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases _hz with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem scalar_g4_high (z x c b d : Nat) (_hz : z=13 ∨ z=14)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_he : z+10*(c+1)=x+13+1+b) (_hl : c=(x+1)/10) (_hr : b=(x+d)/10) :
    z=13 ∧ x=18 ∧ c=1 ∧ b=1 := by
  rcases _hz with rfl | rfl <;> omega

/-- Complete profile of the same supplied full word, retaining five low
and five reflected carries. -/
theorem raw_growing_profile (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hz : z=13 ∨ z=14)
    (hGrow : carry q N=1)
    (hWord : nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z) :
    GrowingProfile q N z := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hi (i : Nat) (h : i < 5) : i < N := Nat.lt_of_lt_of_le h hN
  have hqB (i : Nat) (h : i < 5) : q i ≤ 18 := hq.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i ≤ 5) : carry q i ≤ 1 :=
    carry_bounded q N hq.2.2.1 i (Nat.le_trans h hN)
  have hbB (i : Nat) : backCarry q N i ≤ 1 := backCarry_bounded q N i hq.2.2.1
  have hc0 : carry q 0=0 := rfl
  have hb0 : backCarry q N 0=1 := by simpa only [backCarry,Nat.sub_zero] using hGrow
  have hr0 := fringe_carries q N 0 hq (hi 0 (by decide))
  have hr1 := fringe_carries q N 1 hq (hi 1 (by decide))
  have hr2 := fringe_carries q N 2 hq (hi 2 (by decide))
  have hr3 := fringe_carries q N 3 hq (hi 3 (by decide))
  have hr4 := fringe_carries q N 4 hq (hi 4 (by decide))
  have e0 := next_column_overflow_outer q N hq.1 hGrow
  have e1 := growing_equation q N 1 hq (by decide) (hi 1 (by decide)) hGrow
  have e2 := growing_equation q N 2 hq (by decide) (hi 2 (by decide)) hGrow
  have e3 := growing_equation q N 3 hq (by decide) (hi 3 (by decide)) hGrow
  have e4 := growing_equation q N 4 hq (by decide) (hi 4 (by decide)) hGrow
  simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 hr0
  obtain ⟨q0,c1⟩ := scalar_g0 (q 0) (carry q 1) (backCarry q N 1)
    (hqB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 hr0.2
  simp only [h1,q0,c1,hb0,Nat.add_zero,Nat.zero_add] at e1 hr1
  obtain ⟨q1,c2,b1,b2⟩ := scalar_g1 (q 1) (carry q 2) (backCarry q N 1)
    (backCarry q N 2) (hqB 1 (by decide)) (hcB 2 (by decide))
    (hbB 1) (hbB 2) e1 hr1.1 hr1.2
  simp only [h2,q1,c2,b1,b2,Nat.add_zero,Nat.zero_add] at e2 hr2
  obtain ⟨q2,c3⟩ := scalar_g2 (q 2) (carry q 3) (backCarry q N 3)
    (hqB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 hr2.1 hr2.2
  simp only [h3,q2,c3,b2,Nat.add_zero,Nat.zero_add] at e3 hr3
  have third := scalar_g3 (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4)
    (hqB 3 (by decide)) (hcB 4 (by decide)) (hbB 3) (hbB 4) e3 hr3.1 hr3.2
  refine ⟨hGrow,q0,q1,q2,hc0,c1,c2,c3,hb0,b1,b2,hbB 5,?_⟩
  rcases third with ⟨q3,c4,b3⟩ | ⟨q3,c4,b3⟩
  · simp only [h4,q3,c4,b3,Nat.add_zero,Nat.zero_add] at e4 hr4
    have fourth := scalar_g4_low z (q 4) (carry q 5) (backCarry q N 4)
      (backCarry q N 5) hz (hqB 4 (by decide)) (hcB 5 (by decide))
      (hbB 4) (hbB 5) e4 hr4.1 hr4.2
    rcases fourth with ⟨hz13,q4,c5,b4,b5⟩ | ⟨hz13,q4,c5,b4⟩ | ⟨hz14,q4,c5,b4,b5⟩
    · exact Or.inl ⟨hz13,Or.inl ⟨q3,q4,c4,c5,b3,b4,b5⟩⟩
    · exact Or.inl ⟨hz13,Or.inr (Or.inl ⟨q3,q4,c4,c5,b3,b4⟩)⟩
    · exact Or.inr ⟨hz14,q3,q4,c4,c5,b3,b4,b5⟩
  · simp only [h4,q3,c4,b3,Nat.add_zero,Nat.zero_add] at e4 hr4
    obtain ⟨hz13,q4,c5,b4⟩ := scalar_g4_high z (q 4) (carry q 5)
      (backCarry q N 4) (backCarry q N 5) hz (hqB 4 (by decide))
      (hcB 5 (by decide)) (hbB 4) (hbB 5) e4 hr4.1 hr4.2
    exact Or.inl ⟨hz13,Or.inr (Or.inr ⟨q3,q4,c4,c5,b3,b4⟩)⟩

/-- Sufficiency for the supplied full word; no global fringe-existence claim. -/
theorem profile_output (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hp : GrowingProfile q N z) :
    nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z := by
  obtain ⟨hg,q0,q1,q2,c0,c1,c2,c3,b0,b1,b2,_b5,tail⟩ := hp
  have e0 := next_column_overflow_outer q N hq.1 hg
  have e1 := growing_equation q N 1 hq (by decide) (by omega) hg
  have e2 := growing_equation q N 2 hq (by decide) (by omega) hg
  have e3 := growing_equation q N 3 hq (by decide) (by omega) hg
  have e4 := growing_equation q N 4 hq (by decide) (by omega) hg
  simp only [Nat.reduceAdd, Nat.reduceSub] at e1 e2 e3 e4
  rcases tail with ⟨hz,htail⟩ | ⟨hz,q3,q4,c4,c5,b3,b4,b5⟩
  · rcases htail with ⟨q3,q4,c4,c5,b3,b4,b5⟩ |
      ⟨q3,q4,c4,c5,b3,b4⟩ | ⟨q3,q4,c4,c5,b3,b4⟩ <;> omega
  · omega

/-- Exact equivalence on admissible growing full words. -/
theorem raw_growing_profile_iff (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hz : z=13 ∨ z=14)
    (hGrow : carry q N=1) :
    (nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z) ↔
    GrowingProfile q N z :=
  ⟨raw_growing_profile q N z hq hN hz hGrow, profile_output q N z hq hN⟩

#print axioms raw_growing_profile
#print axioms profile_output
#print axioms raw_growing_profile_iff
end P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
