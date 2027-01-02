import P196.Direct196Nongrowth.FullProfiledFrontier
import P196.Direct196Nongrowth.FourEntry
import P196.Direct196Nongrowth.FourEntrySecond
import P196.Direct196Nongrowth.FourEntryPrevious
import P196.Direct196Nongrowth.TripleProductProfiles

/-!
Same-history integration of researcher1's second-coefficient bound.
The four literal zero carries and the palindrome belong to the SAME
canonical start of the selected four-addition nongrowth run.

At preparation this is a SOURCE-ONLY integration: TripleProductProfiles
at immutable bbfb20527e75c29ad918a69bfa3ea29bd05228e7 and the local
FourEntrySecond/FourEntryPrevious drafts still require their native gates.
No product certificate or bound is reproved. This file is outside the
separate ready five-target native plan, and makes no conjecture verdict.
-/
namespace Direct196Nongrowth.FourEntryStrong

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FullProfiledFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Derive the postgrowth second bound from the SAME actual four-addition
run and final palindrome. The bound is a conclusion, not a new premise. -/
theorem four_run_second_small (t L : Nat) (d e : Nat → Nat)
    (ht : 4 ≤ t) (hrun : NongrowthRun t L 4 d e)
    (hpal : Palindrome (orbit 196 (t + 1))) : columnSum e L 1 ≤ 3 := by
  have hc := hrun.literal_carries t L 4 d e
  have houter := FourEntry.four_run_outer_one t L d e hrun
  obtain ⟨f, K, hf, hlower, _⟩ := numeric196_width_bounds (t - 4 + 1)
  have hKL := (SevenColumnKernel.PalindromeBridge.canonical_unique hf hrun.start).1
  have hL : 1 < L := by omega
  have htime : t - 4 + 1 + 4 = t + 1 := by omega
  have hpal4 : Palindrome (orbit 196 (t - 4 + 1 + 4)) := by
    rw [htime]
    exact hpal
  exact TripleProductProfiles.actual196_four_nongrowth_second_small
    (t - 4 + 1) L e hrun.start hc.1 (hc.2.1 (by decide))
    (hc.2.2.1 (by decide)) (hc.2.2.2 (by decide)) hpal4 hL houter

/-- One complete actual first-hit record for the selected four-addition
branch. Both predecessor restrictions retain their canonical clock and
all emitted columns, in addition to the existing full profile. -/
structure StrongFourFirstHit (t L W : Nat) (d e g : Nat → Nat) : Prop where
  current : Canonical (orbit 196 t) d L
  no_earlier_hit : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)
  final_palindrome : Palindrome (orbit 196 (t + 1))
  full : FullProfiledRun t L 4 d e
  incoming : Canonical (orbit 196 (t - 4)) g W
  incoming_carry : carry (columnSum g W) W = 1
  incoming_width : W + 1 = L
  incoming_columns : ∀ i, i < L →
    nextColumns (columnSum g W) W i = columnSum e L i
  post_outer : columnSum e L 0 = 1
  post_second : columnSum e L 1 ≤ 3
  incoming_outer : columnSum g W 0 = 10
  incoming_second :
    columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
    columnSum g W 1 = 2 ∨ columnSum g W 1 = 9 ∨
    columnSum g W 1 = 10 ∨ columnSum g W 1 = 11
  previous : ∃ (h : Nat → Nat) (U : Nat),
    Canonical (orbit 196 (t - 5)) h U ∧
    nextWidth (columnSum h U) U = W ∧
    (∀ i, i < W → nextColumns (columnSum h U) U i = columnSum g W i) ∧
    ((carry (columnSum h U) U = 0 ∧ columnSum h U 0 = 5 ∧
      carry (columnSum h U) (U - 1) = 0 ∧
      (columnSum h U 1 = 0 ∨ columnSum h U 1 = 1 ∨
        columnSum h U 1 = 4 ∨ columnSum h U 1 = 5)) ∨
     (carry (columnSum h U) U = 1 ∧ columnSum h U 0 = 9 ∧
      carry (columnSum h U) (U - 1) = 1 ∧
      (columnSum h U 1 = 9 ∨ columnSum h U 1 = 10 ∨
        columnSum h U 1 = 11 ∨ columnSum h U 1 = 12)))

/-- Attach the derived second bound and both original-predecessor
restrictions to the supplied actual k4 first-hit branch. No postgrowth
second-coefficient premise or independent carry selection is supplied. -/
theorem complete_four_first_hit (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g := by
  have hsmall := four_run_second_small t L d e (by omega) hfull.profiled.run hpal
  obtain ⟨hwidth, houter, hcolumns⟩ :=
    FourEntry.four_run_incoming_overflow_outer_ten t L W d e g
      hfull.profiled.run hg hov
  have hsource := FourEntrySecond.actual196_four_run_small_second_source
    t L W d e g hfull.profiled.run hg hov hsmall
  exact {
    current := hcan
    no_earlier_hit := hfirst
    final_palindrome := hpal
    full := hfull
    incoming := hg
    incoming_carry := hov
    incoming_width := hwidth
    incoming_columns := hcolumns
    post_outer := FourEntry.four_run_outer_one t L d e hfull.profiled.run
    post_second := hsmall
    incoming_outer := houter
    incoming_second := hsource.2
    previous := FourEntryPrevious.actual196_four_run_previous_source
      t L W d e g (by omega) hfull.profiled.run hg hov hsmall
  }

#print axioms four_run_second_small
#print axioms complete_four_first_hit

end Direct196Nongrowth.FourEntryStrong
