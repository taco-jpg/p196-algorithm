import P196.BulkCarryArithmetic.Examples.Examples
import P196.BulkCarryArithmetic.MixedCarries.Ordinary
import P196.RunLengthDynamics.ThreeRun.Ordinary
import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates

/-! Exact finite-template width accounting with the actual ordinary clock. -/

namespace PaperBulkExamples

open DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalQuantitativeMass
  Lychrel196 CarryHistory

def clockCount (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => clockCount g n + if g n then 1 else 0

theorem clockCount_congr (g f : Nat → Bool) (n : Nat)
    (he : ∀ t, t<n → g t=f t) : clockCount g n=clockCount f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clockCount,clockCount,ih (by intro t ht; apply he; omega),he n (by omega)]

theorem clockCount_add (g : Nat → Bool) (a b : Nat) :
    clockCount g (a+b)=clockCount g a+clockCount (fun t => g (a+t)) b := by
  induction b with
  | zero => simp [clockCount]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,clockCount,ih,clockCount]
    omega

theorem table_clock_count (a : Table) (r : Nat) :
    clockCount a.clock (a.period*r)=r*clockCount a.clock a.period := by
  induction r with
  | zero => simp [clockCount]
  | succ r ih =>
    have he : (fun t => a.clock (a.period*r+t))=a.clock := by
      funext t
      simp [Table.clock,Nat.add_mod]
    rw [Nat.mul_succ,clockCount_add,he,ih,Nat.succ_mul]

/-- The width increments are extracted from the actual complete iterated
column word, with admissibility supplying the genuine zero-or-one carry. -/
theorem actual_width_count (q : Nat → Nat) (L m : Nat) (ha : Admissible L q) :
    (iterPairs q L m).1=L+clockCount (PaperMixedCarries.actualClock q L) m := by
  induction m with
  | zero => simp [iterPairs,clockCount]
  | succ m ih =>
    have had := iterPairs_admissible q L m ha
    have hb := carry_bounded (iterPairs q L m).2 (iterPairs q L m).1
      had.2.2.1 _ (Nat.le_refl _)
    change nextWidth (iterPairs q L m).2 (iterPairs q L m).1 =
      L+(clockCount (PaperMixedCarries.actualClock q L) m+
        if PaperMixedCarries.actualClock q L m then 1 else 0)
    by_cases hz : carry (iterPairs q L m).2 (iterPairs q L m).1=0
    · simpa [nextWidth,PaperMixedCarries.actualClock,hz] using ih
    · have ho : carry (iterPairs q L m).2 (iterPairs q L m).1=1 := by omega
      simpa [nextWidth,PaperMixedCarries.actualClock,ho,Nat.add_assoc] using
        congrArg (fun x => x+1) ih

theorem ordinary_width_count (n : Nat) (d : Nat → Nat) (L m : Nat)
    (hc : Canonical n d L) :
    decimalLength (orbit n m)=decimalLength n+
      clockCount (PaperMixedCarries.actualClock (columnSum d L) L) m := by
  obtain ⟨e,he,_⟩ := iterPairs_representation n d (columnSum d L) L m hc (by simp)
  rw [decimalLength_of_canonical _ _ _ he,decimalLength_of_canonical _ _ _ hc]
  exact actual_width_count _ _ _ (NormalizationBridge.canonical_admissible n d L hc)

def template (B W H : List Nat) (k : Nat) : List Nat :=
  PaperMod11.rooted B W [] [] H k 0

theorem template_length (B W H : List Nat) (k : Nat) :
    (template B W H k).length=2*B.length+2*W.length*k+H.length := by
  rw [template,PaperLength.rooted_length]
  simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_assoc]
  omega

/-- REPORT_204 (4), from actual ordinary endpoints and the exact complete
column words. Neither the width recurrence nor a physical clock is assumed. -/
theorem ordinary_template_width_gate (n : Nat) (d : Nat → Nat) (L m k gain : Nat)
    (hc : Canonical n d L) (B W H : List Nat)
    (hsource : Agent109.pairWord n=template B W H k)
    (htarget : Agent109.pairWord (orbit n m)=template B W H (k+gain)) :
    clockCount (PaperMixedCarries.actualClock (columnSum d L) L) m=2*W.length*gain := by
  have hs := congrArg List.length hsource
  have ht := congrArg List.length htarget
  rw [PaperThreeRun.profile_length,template_length] at hs ht
  have hw := ordinary_width_count n d L m hc
  rw [Nat.mul_add] at ht
  omega

def gainPerCycle (j : Fin 3) : Nat := if j.val=0 then 1 else if j.val=1 then 2 else 4

theorem displayed_clock_counts : ∀ j : Fin 3,
    clockCount (sample j).clock (sample j).period=gainPerCycle j := by
  decide +kernel

theorem whole_cycle_clock_count (j : Fin 3) (r : Nat) :
    clockCount (sample j).clock ((sample j).period*r)=r*gainPerCycle j := by
  rw [table_clock_count,displayed_clock_counts]

/-- Physical compatibility of one of the displayed bulk clocks with a
full fixed-interface return forces the exact paper gain equation. -/
theorem ordinary_whole_cycle_gate (n : Nat) (d : Nat → Nat) (L k gain r : Nat)
    (hc : Canonical n d L) (B W H : List Nat) (j : Fin 3)
    (hw : W.length=(sample j).width)
    (hsource : Agent109.pairWord n=template B W H k)
    (htarget : Agent109.pairWord (orbit n ((sample j).period*r))=template B W H (k+gain))
    (hclock : ∀ t, t<(sample j).period*r →
      PaperMixedCarries.actualClock (columnSum d L) L t=(sample j).clock t) :
    r*gainPerCycle j=2*(sample j).width*gain := by
  have hg := ordinary_template_width_gate n d L ((sample j).period*r) k gain hc B W H
    hsource htarget
  rw [clockCount_congr _ _ _ hclock,whole_cycle_clock_count,hw] at hg
  exact hg

def firstDuration (j : Fin 3) : Nat := if j.val=0 then 24 else if j.val=1 then 16 else 20

/-- At unit band growth the first count-compatible whole-cycle schedules
are exactly 24,16,20 additions. This is a necessary clock gate, not an
assertion that a finite template realizes those clocks. -/
theorem first_count_compatible (j : Fin 3) (r : Nat) :
    r*gainPerCycle j=2*(sample j).width ↔ (sample j).period*r=firstDuration j := by
  have hj := j.isLt
  have hc : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hc with h | h | h <;>
    simp [sample,gainPerCycle,firstDuration,h,cycle3,cycle4A,cycle4B] <;> omega

#print axioms ordinary_width_count
#print axioms ordinary_template_width_gate
#print axioms ordinary_whole_cycle_gate
#print axioms first_count_compatible

end PaperBulkExamples
