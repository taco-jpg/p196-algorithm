import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Tail-independent predecessor implications for the first three columns.
Every actual output beginning [14,9,5] is nongrowing and has the same full
source beginning [7,4,12]. Every growing output beginning [5,4,15] has the
same full source beginning [14,9,5]. No fourth or fifth coefficient is
specified, and the required widths are derived from actual admissibility. -/
namespace P196.Direct196Nongrowth.FirstThreePrefixPredecessors
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem fringe_carries (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (i+1) = (q i + carry q i) / 10 ∧
      backCarry q N i = (q i + backCarry q N (i+1)) / 10 := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem nongrowing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) (hZero : carry q N = 0) :
    nextColumns q N i + 10 * (carry q (i+1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i+1) := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

private theorem growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i+1) + backCarry q N (i-1)) =
      q i + q (i-1) + carry q i + backCarry q N i := by
  have hIndex : N-(i-1) = N-i+1 := by omega
  simpa only [backCarry, hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

private theorem scalar_q1 (x c b : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 9+10*c = 2*x+b) (_hl : c=x/10) (_hr : 0=(x+b)/10) :
    x=4 ∧ c=0 ∧ b=1 := by omega

private theorem scalar_q2 (x c b : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 5+10*(c+1) = 2*x+b) (_hl : c=x/10) (_hr : 1=(x+b)/10) :
    x=12 ∧ c=1 ∧ b=1 := by omega

private theorem scalar_p0 (x c b : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 5+10*c=x+1) (_hr : 1=(x+b)/10) :
    x=14 ∧ c=1 := by omega

private theorem scalar_p1 (x c b d : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_he : 4+10*(c+1)=x+14+1+b)
    (_hl : c=(x+1)/10) (_hr : b=(x+d)/10) :
    x=9 ∧ c=1 ∧ b=0 ∧ d=0 := by omega

private theorem scalar_p2 (x c b : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 15+10*c=x+9+1)
    (_hl : c=(x+1)/10) (_hr : 0=(x+b)/10) :
    x=5 ∧ c=0 := by omega

/-- No tail condition is needed: every output [14,9,5] has this exact
actual nongrowing predecessor prefix and its first three carry pairs. -/
theorem raw_fourteen_nine_five_inverse (r : Nat → Nat) (N : Nat)
    (hr : Admissible N r)
    (hWord : Prefix (nextColumns r N) (nextWidth r N) 14 9 5) :
    carry r N=0 ∧ Prefix r N 7 4 12 ∧
      carry r 1=0 ∧ carry r 2=0 ∧ carry r 3=1 ∧
      backCarry r N 1=0 ∧ backCarry r N 2=1 ∧ backCarry r N 3=1 := by
  have hN4 := input_width_ge_four r N 14 9 5 hr hWord (by decide) (by decide)
  have hi (i : Nat) (h : i < 3) : i < N := by omega
  have hrB (i : Nat) (h : i < 3) : r i ≤ 18 := hr.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i ≤ 3) : carry r i ≤ 1 :=
    carry_bounded r N hr.2.2.1 i (by omega)
  have hbB (i : Nat) : backCarry r N i ≤ 1 := backCarry_bounded r N i hr.2.2.1
  have hc0 : carry r 0=0 := rfl
  have h0 := hWord.2.1
  have h1 := hWord.2.2.1
  have h2 := hWord.2.2.2
  have hZero : carry r N=0 := by
    by_cases hz : carry r N=0
    · exact hz
    · have hBound := carry_bounded r N hr.2.2.1 N (Nat.le_refl N)
      have hGrow : carry r N=1 := by omega
      have hOuter := next_column_overflow_outer r N hr.1 hGrow
      have hColumn : output r 0 + 10 * carry r 1 = r 0 := by
        simpa only [Nat.zero_add,hc0,Nat.add_zero] using column_equation r 0
      have hDigit := output_bounded r 0
      rw [h0] at hOuter
      omega
  obtain ⟨r0,c1,b1raw⟩ := even_no_overflow_inverse r N 0 7 hr hr.1 hZero rfl
    (by simpa only [Nat.sub_zero] using hZero) h0
  have b1 : backCarry r N 1=0 := by
    simpa only [backCarry,Nat.sub_zero] using b1raw
  have e1 := nongrowing_equation r N 1 hr (hi 1 (by decide)) hZero
  have e2 := nongrowing_equation r N 2 hr (hi 2 (by decide)) hZero
  have f1 := fringe_carries r N 1 hr (hi 1 (by decide))
  have f2 := fringe_carries r N 2 hr (hi 2 (by decide))
  simp only [h1,c1,b1,Nat.add_zero,Nat.zero_add] at e1 f1
  obtain ⟨r1,c2,b2⟩ := scalar_q1 (r 1) (carry r 2) (backCarry r N 2)
    (hrB 1 (by decide)) (hcB 2 (by decide)) (hbB 2) e1 f1.1 f1.2
  simp only [h2,c2,b2,Nat.add_zero,Nat.zero_add] at e2 f2
  obtain ⟨r2,c3,b3⟩ := scalar_q2 (r 2) (carry r 3) (backCarry r N 3)
    (hrB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 f2.1 f2.2
  exact ⟨hZero,⟨by omega,r0,r1,r2⟩,c1,c2,c3,b1,b2,b3⟩

/-- Growth plus only the first three output coefficients forces the
same full source prefix [14,9,5]; no fourth/fifth-column assumption occurs. -/
theorem raw_growing_five_four_fifteen_inverse (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hGrow : carry q N=1)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 5 4 15) :
    Prefix q N 14 9 5 ∧ carry q 1=1 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=0 ∧ backCarry q N 2=0 := by
  have hN4 := input_width_ge_four q N 5 4 15 hq hWord (by decide) (by decide)
  have hi (i : Nat) (h : i < 3) : i < N := by omega
  have hqB (i : Nat) (h : i < 3) : q i ≤ 18 := hq.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i ≤ 3) : carry q i ≤ 1 :=
    carry_bounded q N hq.2.2.1 i (by omega)
  have hbB (i : Nat) : backCarry q N i ≤ 1 := backCarry_bounded q N i hq.2.2.1
  have hc0 : carry q 0=0 := rfl
  have hb0 : backCarry q N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have h0 := hWord.2.1
  have h1 := hWord.2.2.1
  have h2 := hWord.2.2.2
  have f0 := fringe_carries q N 0 hq (hi 0 (by decide))
  have f1 := fringe_carries q N 1 hq (hi 1 (by decide))
  have f2 := fringe_carries q N 2 hq (hi 2 (by decide))
  have e0 := next_column_overflow_outer q N hq.1 hGrow
  have e1 := growing_equation q N 1 hq (by decide) (hi 1 (by decide)) hGrow
  have e2 := growing_equation q N 2 hq (by decide) (hi 2 (by decide)) hGrow
  simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 f0
  obtain ⟨q0,c1⟩ := scalar_p0 (q 0) (carry q 1) (backCarry q N 1)
    (hqB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 f0.2
  simp only [h1,q0,c1,hb0,Nat.add_zero,Nat.zero_add] at e1 f1
  obtain ⟨q1,c2,b1,b2⟩ := scalar_p1 (q 1) (carry q 2)
    (backCarry q N 1) (backCarry q N 2)
    (hqB 1 (by decide)) (hcB 2 (by decide)) (hbB 1) (hbB 2) e1 f1.1 f1.2
  simp only [h2,q1,c2,b1,b2,Nat.add_zero,Nat.zero_add] at e2 f2
  obtain ⟨q2,c3⟩ := scalar_p2 (q 2) (carry q 3) (backCarry q N 3)
    (hqB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 f2.1 f2.2
  exact ⟨⟨by omega,q0,q1,q2⟩,c1,c2,c3,b1,b2⟩

#print axioms raw_fourteen_nine_five_inverse
#print axioms raw_growing_five_four_fifteen_inverse
end P196.Direct196Nongrowth.FirstThreePrefixPredecessors
