import P196.Actual196NongrowthAdjacency.Incoming10176Fourth

/-!
Expose the original reflected carry cuts for reuse in earlier-history
consumers. The existing future relation is not enumerated or proved again.
This source-only adapter consumes the exact FourthConsequence theorem.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming10176FourthCuts

open Lychrel196 DecimalDigits FoldedDecimal
open Incoming10176Fourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- All cuts refer to the SAME original q. The ambiguous fourth label9
retains both possibilities, correlated with both actual high carries. -/
def FourthCuts (q s : Nat → Nat) (L : Nat) : Prop :=
  carry q 2 = 1 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0 ∧
  carry q (L-3) = (q 3+carry q (L-1-3))/10 ∧
  ((q 3=8 ∧ s 3=14 ∧ carry q (L-3)=0) ∨
   (q 3=9 ∧
     ((s 3=15 ∧ carry q (L-3)=0 ∧ carry q (L-1-3)=0) ∨
      (s 3=16 ∧ carry q (L-3)=1 ∧ carry q (L-1-3)=1))) ∨
   (q 3=17 ∧ s 3=14 ∧ carry q (L-3)=1) ∨
   (q 3=18 ∧ s 3=15 ∧ carry q (L-3)=1))

/-- Consume the existing full fourth-column consequence without selecting
an earlier inverse or replacing the original reflected carry witnesses. -/
theorem fourth_cuts_of_consequence (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hq0 : q 0 = 10) (hq1 : q 1 = 17) (hq2 : q 2 = 6)
    (hf : FourthConsequence q (nextColumns q L) L) :
    FourthCuts q (nextColumns q L) L := by
  let s := nextColumns q L
  change FourthConsequence q s L at hf
  change FourthCuts q s L
  have hL : 5 ≤ L := hf.1
  have hlo2 : carry q 2 = 1 := by
    simp only [carry, hq0, hq1, Nat.add_zero]
  have hlo3 : carry q 3 = 0 := by
    simp only [carry, hq0, hq1, hq2, Nat.add_zero]
  have hhi2 : carry q (L-2) = 0 := by
    have hb := carry_bounded q L ha.2.2.1 (L-1-2) (by omega)
    have h := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [hq2] at h
    omega
  let c := carry q (L-3)
  let d := carry q (L-1-3)
  have hc : c ≤ 1 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hd : d ≤ 1 := carry_bounded q L ha.2.2.1 (L-1-3) (by omega)
  have hguard := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  change c = (q 3+d)/10 at hguard
  have hdelay := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [show L-1-2 = L-3 by omega, hq2] at hdelay
  change extended q L (L-3) = (6+c)%10 at hdelay
  have hem : s 3 = q 3%10+(6+c)%10 := by
    have h := folded_emission_overflow q L 3 (by omega) hg
    rw [hlo3, hdelay] at h
    simpa only [Nat.add_zero] using h
  refine ⟨hlo2, hlo3, hhi2, hguard, ?_⟩
  rcases hf.2.2.1 with h8 | h9 | h17 | h18
  · have hq := h8.1
    have hs := h8.2
    rw [hq] at hguard
    have hc0 : c = 0 := by omega
    exact Or.inl ⟨hq, hs, hc0⟩
  · have hq := h9.1
    rw [hq] at hguard hem
    refine Or.inr (Or.inl ⟨hq, ?_⟩)
    rcases h9.2 with h15 | h16
    · have hcuts : c = 0 ∧ d = 0 := by omega
      exact Or.inl ⟨h15, hcuts⟩
    · have hcuts : c = 1 ∧ d = 1 := by omega
      exact Or.inr ⟨h16, hcuts⟩
  · have hq := h17.1
    have hs := h17.2
    rw [hq] at hguard
    have hc1 : c = 1 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hq, hs, hc1⟩))
  · have hq := h18.1
    have hs := h18.2
    rw [hq] at hguard
    have hc1 : c = 1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hq, hs, hc1⟩))

#print axioms fourth_cuts_of_consequence

end P196.Actual196NongrowthAdjacency.Incoming10176FourthCuts
