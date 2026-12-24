import P196.Drafts.D20261015ScalarHierarchyReviewSourceSnapshots.ScalarOrbit

/-! A necessary actual-carry condition for retaining the alternating clock
after a no-overflow state whose leading pair coefficient is eight.
The generic whole-word scalar transition is reused from ActualScalar.
No claim that an original V3 source forces the exceptional carry is made. -/
namespace V3ProtectedFront.RootClockCriterion

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory

private theorem bit_le (c : Bool) : c.toNat ≤ 1 := by
  cases c <;> decide

/-- The last no-overflow condition excludes the exceptional intermediate
head nine: an overflow there would emit head ten. -/
theorem low_high_low (a b c : Nat) (u v w : Bool)
    (ha : a ≤ 8)
    (h0 : ScalarClock.step a u = (b,0))
    (h1 : ScalarClock.step b v = (c,1))
    (h2 : (ScalarClock.step c w).2 = 0) :
    10 ≤ b ∧ c+9=b ∧ b ≤ 2*a+1 := by
  have hu := bit_le u
  have hv := bit_le v
  have hw := bit_le w
  have hg0 := congrArg Prod.snd h0
  change (a+u.toNat)/10=0 at hg0
  have hb : b=2*a+u.toNat := by
    have hx := congrArg Prod.fst h0
    change (if (a+u.toNat)/10=0 then
      a%10+(a+u.toNat)%10 else a%10+1)=b at hx
    rw [if_pos hg0, Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.mod_eq_of_lt (show a+u.toNat<10 by omega)] at hx
    omega
  have hg1 := congrArg Prod.snd h1
  change (b+v.toNat)/10=1 at hg1
  have hc : c=b%10+1 := by
    have hx := congrArg Prod.fst h1
    change (if (b+v.toNat)/10=0 then
      b%10+(b+v.toNat)%10 else b%10+1)=c at hx
    rw [if_neg (by omega)] at hx
    omega
  change (c+w.toNat)/10=0 at h2
  omega

/-- Starting from head eight, nine successive clocks 0,1,...,0 require
the initial actual inward carry to be one. Thus carry zero forces a clock
mismatch at an index at most eight, measured from this no-overflow state. -/
theorem nine_clocks_force_one (a : Nat → Nat) (u : Nat → Bool)
    (hhead : a 0=8)
    (hstep : ∀ t, t<9 → ScalarClock.step (a t) (u t) = (a (t+1),t%2)) :
    u 0=true := by
  cases hu : u 0 with
  | true => rfl
  | false =>
    have h0 := hstep 0 (by decide)
    rw [hhead,hu] at h0
    change (16,0)=(a 1,0) at h0
    have ha1 : a 1=16 := (congrArg Prod.fst h0).symm
    have h16 : ∀ c : Bool, ScalarClock.step 16 c=(7,1) := by decide +kernel
    have h1 := hstep 1 (by decide)
    rw [ha1,h16] at h1
    have ha2 : a 2=7 := (congrArg Prod.fst h1).symm
    have h2 : ScalarClock.step (a 2) (u 2)=(a 3,0) := by
      simpa using hstep 2 (by decide)
    have h3 : ScalarClock.step (a 3) (u 3)=(a 4,1) := by
      simpa using hstep 3 (by decide)
    have h4 : ScalarClock.step (a 4) (u 4)=(a 5,0) := by
      simpa using hstep 4 (by decide)
    have h5 : ScalarClock.step (a 5) (u 5)=(a 6,1) := by
      simpa using hstep 5 (by decide)
    have h6 : ScalarClock.step (a 6) (u 6)=(a 7,0) := by
      simpa using hstep 6 (by decide)
    have h7 : ScalarClock.step (a 7) (u 7)=(a 8,1) := by
      simpa using hstep 7 (by decide)
    have h8 : ScalarClock.step (a 8) (u 8)=(a 9,0) := by
      simpa using hstep 8 (by decide)
    have r2 := low_high_low (a 2) (a 3) (a 4) (u 2) (u 3) (u 4)
      (by omega) h2 h3 (congrArg Prod.snd h4)
    have ha4 : a 4≤6 := by omega
    have r4 := low_high_low (a 4) (a 5) (a 6) (u 4) (u 5) (u 6)
      (by omega) h4 h5 (congrArg Prod.snd h6)
    have ha6 : a 6≤4 := by omega
    have r6 := low_high_low (a 6) (a 7) (a 8) (u 6) (u 7) (u 8)
      (by omega) h6 h7 (congrArg Prod.snd h8)
    omega

/-- The existing actual whole-word iterator supplies every scalar step.
The controls are its actual carries, not a freely assigned bit sequence. -/
theorem orbit_nine_clocks_force_one (q : Nat → Nat) (L start : Nat)
    (had : Admissible L q)
    (hhead : ScalarOrbit.outerAt q L start=8)
    (hclock : ∀ t, t<9 → ScalarOrbit.overflowAt q L (start+t)=t%2) :
    ScalarOrbit.controlAt q L start=true := by
  have hc := nine_clocks_force_one
    (fun t => ScalarOrbit.outerAt q L (start+t))
    (fun t => ScalarOrbit.controlAt q L (start+t))
    (by simpa only [Nat.add_zero] using hhead) (by
      intro t ht
      have hs := (ScalarOrbit.actual_step_at q L (start+t) had).symm
      rw [hclock t ht] at hs
      simpa only [Nat.add_assoc] using hs)
  simpa only [Nat.add_zero] using hc

/-- A zero inward carry at head eight forces a mismatch in the actual
overflow sequence within the displayed nine-transition window. -/
theorem orbit_zero_carry_clock_mismatch (q : Nat → Nat) (L start : Nat)
    (had : Admissible L q)
    (hhead : ScalarOrbit.outerAt q L start=8)
    (hzero : ScalarOrbit.controlAt q L start=false) :
    ∃ t, t≤8 ∧ ScalarOrbit.overflowAt q L (start+t)≠t%2 := by
  apply Classical.byContradiction
  intro hn
  have hclock : ∀ t, t<9 → ScalarOrbit.overflowAt q L (start+t)=t%2 := by
    intro t ht
    apply Classical.byContradiction
    intro he
    exact hn ⟨t,by omega,he⟩
  have ho := orbit_nine_clocks_force_one q L start had hhead hclock
  have hf : false=true := hzero.symm.trans ho
  cases hf

#print axioms low_high_low
#print axioms nine_clocks_force_one
#print axioms orbit_nine_clocks_force_one
#print axioms orbit_zero_carry_clock_mismatch
end V3ProtectedFront.RootClockCriterion
