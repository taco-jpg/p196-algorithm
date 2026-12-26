import P196.Actual196OverflowBlocks

/-!
# The same-row continuation of an A0 onset twelve

This module retains the two complete admissible column rows and their
computed successor relation. It restricts the three grammar edges beginning
at an onset (q,p)=(12,5): the next pair is (16,14), followed by (9,0) or
(14,9). The grammar then returns to quiet.

This does not exclude onset twelve, nor does it resolve decimal196.
The private source-emission identity is reused verbatim from the reviewed
Actual196AZeroFirstOddNine interface; it is private there, so the identity
is repeated here only to keep this module dependent on accepted Blocks.
-/

namespace Actual196AZeroTwelveOnset

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowPalindromeBlocks

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem source_emission
    (p : Nat → Nat) (N i : Nat) (hp : Admissible N p)
    (hc : carry p N = 1) (hi0 : 0 < i) (hi : i < N)
    (ports : ∀ j, j < N → carry p (j + 1) = carry p (N - j)) :
    nextColumns p N i + 10 * (carry p (i + 1) + carry p i) =
      p i + p (i - 1) + carry p i + carry p (i + 1) := by
  have he := next_column_overflow_interior p N i hi0 hi hp.2.2.2.1 hc
  have hprev := ports (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega,
    show N - (i - 1) = N - i + 1 by omega] at hprev
  rw [← hprev,← ports i hi] at he
  exact he

private theorem twelve_three_edges
    (s t u : Phase)
    (a0 a1 a2 a3 q1 q2 p1 p2 b1 b2 h1 h2 w0 w1 w2 : Nat)
    (ha0 : a0 ≤ 1)
    (ha1 : a1 = (5 + a0) / 10)
    (ha2 : a2 = (p1 + a1) / 10)
    (ha3 : a3 = (p2 + a2) / 10)
    (hp1 : p1 = 0 ∨ p1 = 5 ∨ p1 = 9 ∨ p1 = 14)
    (hp2 : p2 = 0 ∨ p2 = 5 ∨ p2 = 9 ∨ p2 = 14)
    (hq1 : q1 ≤ 18) (hq2 : q2 ≤ 18)
    (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1)
    (hb1 : b1 = (q1 + 1) / 10)
    (hr1 : 1 = (q1 + h1) / 10)
    (heq1 : p1 + 10 * (b1 + 1) = 2 * q1 + 1 + h1)
    (hb2 : b2 = (q2 + b1) / 10)
    (hr2 : h1 = (q2 + h2) / 10)
    (heq2 : p2 + 10 * (b2 + h1) = 2 * q2 + b1 + h2)
    (hem0 : w0 + 10 * (a1 + a0) = 5 + 9 + a0 + a1)
    (hem1 : w1 + 10 * (a2 + a1) = p1 + 5 + a1 + a2)
    (hem2 : w2 + 10 * (a3 + a2) = p2 + p1 + a2 + a3)
    (e0 : Edge Phase.quiet w0 s)
    (e1 : Edge s w1 t) (e2 : Edge t w2 u) :
    u = Phase.quiet ∧ q1 = 16 ∧ p1 = 14 ∧ b1 = 1 ∧ h1 = 1 ∧
      ((q2 = 9 ∧ p2 = 0 ∧ b2 = 1 ∧ h2 = 1) ∨
        (q2 = 14 ∧ p2 = 9 ∧ b2 = 1 ∧ h2 = 0)) := by
  have ha10 : a1 = 0 := by
    clear ha2 ha3 hp1 hp2 hq1 hq2 hh1 hh2
    clear hb1 hr1 heq1 hb2 hr2 heq2 hem0 hem1
    clear hem2 e0 e1 e2
    omega
  have hb1le : b1 ≤ 1 := by
    clear ha0 ha1 ha2 ha3 hp1 hp2 hq2 hh1
    clear hh2 hr1 heq1 hb2 hr2 heq2 hem0 hem1
    clear hem2 e0 e1 e2 ha10
    rw [hb1]
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega))
  have hb2le : b2 ≤ 1 := by
    clear ha0 ha1 ha2 ha3 hp1 hp2 hq1 hh1
    clear hh2 hb1 hr1 heq1 hr2 heq2 hem0 hem1
    clear hem2 e0 e1 e2 ha10
    rw [hb2]
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega))
  cases e0 with
  | quiet_zero =>
      clear ha1 ha2 ha3 hp1 hp2 hq1 hq2 hh1
      clear hh2 hb1 hr1 heq1 hb2 hr2 heq2 hem1
      clear hem2 hb1le hb2le e1 e2
      omega
  | quiet_five =>
      cases e1 with
      | rise_fifteen =>
          clear ha0 ha1 ha3 hp2 hq1 hq2 hh1 hh2
          clear hb1 hr1 heq1 hb2 hr2 heq2 hem0 hem2
          clear hb1le hb2le e2
          omega
      | rise_ten =>
          cases e2 with
          | fall_five =>
              have hchoices : (p1 = 5 ∧ a2 = 0) ∨ (p1 = 14 ∧ a2 = 1) := by
                clear ha0 ha1 ha2 ha3 hp2 hq1 hq2 hh1
                clear hh2 hb1 hr1 heq1 hb2 hr2 heq2 hem0
                clear hem2 hb1le hb2le
                omega
              rcases hchoices with ⟨hp15,ha20⟩ | ⟨hp114,ha21⟩
              · have hp20 : p2 = 0 := by
                  clear ha0 ha1 ha2 hp1 hq1 hq2 hh1 hh2
                  clear hb1 hr1 heq1 hb2 hr2 heq2 hem0 hem1
                  clear ha10 hb1le hb2le
                  omega
                have hfirst : q1 = 12 ∧ b1 = 1 ∧ h1 = 0 := by
                  clear ha0 ha1 ha2 ha3 hp1 hp2 hq2 hh2
                  clear hb2 hr2 heq2 hem0 hem1 hem2 ha10 hb2le
                  clear ha20 hp20
                  omega
                rcases hfirst with ⟨hq112,hb11,hh10⟩
                exfalso
                clear ha0 ha1 ha2 ha3 hp1 hp2 hq1 hh1
                clear hb1 hr1 heq1 hem0 hem1 hem2 ha10 hb1le
                clear hp15 ha20 hq112
                omega
              · have hfirst : q1 = 16 ∧ b1 = 1 ∧ h1 = 1 := by
                  clear ha0 ha1 ha2 ha3 hp1 hp2 hq2 hh2
                  clear hb2 hr2 heq2 hem0 hem1 hem2 ha10 hb2le
                  clear ha21
                  omega
                rcases hfirst with ⟨hq116,hb11,hh11⟩
                have hp2cases : p2 = 0 ∨ p2 = 9 := by
                  clear ha0 ha1 ha2 ha3 hp1 hq1 hq2 hh1
                  clear hh2 hb1 hr1 heq1 hb2 hr2 heq2 hem0
                  clear hem1 ha10 hb1le hb2le hq116 hb11 hh11
                  omega
                refine ⟨rfl,hq116,hp114,hb11,hh11,?_⟩
                rcases hp2cases with hp20 | hp29
                · left
                  have hsecond : q2 = 9 ∧ b2 = 1 ∧ h2 = 1 := by
                    clear ha0 ha1 ha2 ha3 hp1 hp2 hq1 hh1
                    clear hb1 hr1 heq1 hem0 hem1 hem2 ha10 hb1le
                    clear hp114 ha21 hq116
                    omega
                  exact ⟨hsecond.1,hp20,hsecond.2.1,hsecond.2.2⟩
                · right
                  have hsecond : q2 = 14 ∧ b2 = 1 ∧ h2 = 0 := by
                    clear ha0 ha1 ha2 ha3 hp1 hp2 hq1 hh1
                    clear hb1 hr1 heq1 hem0 hem1 hem2 ha10 hb1le
                    clear hp114 ha21 hq116
                    omega
                  exact ⟨hsecond.1,hp29,hsecond.2.1,hsecond.2.2⟩

/-- Same-row onset-twelve continuation, including the real low and
reflected carry bits. The three edges are consecutive edges of the
computed source word, with no independently selected local rows. -/
theorem twelve_onset_forces_sixteen
    (p q : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hqp : ∀ k, k < N → nextColumns q N k = p k)
    (hports : ∀ k, k < N → carry p (k + 1) = carry p (N - k))
    (halphabet : ∀ k, k < N → p k = 0 ∨ p k = 5 ∨ p k = 9 ∨ p k = 14)
    (hj0 : 0 < j) (hj : j + 2 < N)
    (hprev : p (j - 1) = 9) (hpj : p j = 5) (hqj : q j = 12)
    (hql : carry q j = 0) (hqh : carry q (N - j) = 1)
    (s t u : Phase)
    (e0 : Edge Phase.quiet (nextColumns p N j) s)
    (e1 : Edge s (nextColumns p N (j + 1)) t)
    (e2 : Edge t (nextColumns p N (j + 2)) u) :
    u = Phase.quiet ∧ q (j + 1) = 16 ∧ p (j + 1) = 14 ∧
      carry q (j + 2) = 1 ∧ carry q (N - 1 - (j + 1)) = 1 ∧
      ((q (j + 2) = 9 ∧ p (j + 2) = 0 ∧
          carry q (j + 3) = 1 ∧ carry q (N - 1 - (j + 2)) = 1) ∨
        (q (j + 2) = 14 ∧ p (j + 2) = 9 ∧
          carry q (j + 3) = 1 ∧ carry q (N - 1 - (j + 2)) = 0)) := by
  have hjN : j < N := by omega
  have hj1 : j + 1 < N := by omega
  have hqlo : carry q (j + 1) = 1 := by
    change (q j + carry q j) / 10 = 1
    rw [hqj,hql]
  have hqbal := next_column_no_overflow q N j hjN hq.2.2.2.1 hqc
  rw [hqp j hjN,hpj,hqj,hql,hqh,hqlo] at hqbal
  have hqhi : carry q (N - 1 - j) = 1 := by omega
  have qstep1 := folded_carry_transition q N (j + 1) hj1 hq.2.2.2.1
  rw [hqlo,show N - (j + 1) = N - 1 - j by omega,hqhi] at qstep1
  have qbal1 := next_column_no_overflow q N (j + 1) hj1 hq.2.2.2.1 hqc
  rw [hqp (j + 1) hj1,hqlo,
    show N - (j + 1) = N - 1 - j by omega,hqhi] at qbal1
  have qstep2 := folded_carry_transition q N (j + 2) hj hq.2.2.2.1
  rw [show N - (j + 2) = N - 1 - (j + 1) by omega] at qstep2
  have qbal2 := next_column_no_overflow q N (j + 2) hj hq.2.2.2.1 hqc
  rw [hqp (j + 2) hj,
    show N - (j + 2) = N - 1 - (j + 1) by omega] at qbal2
  have pstep0 : carry p (j + 1) = (5 + carry p j) / 10 := by
    change (p j + carry p j) / 10 = (5 + carry p j) / 10
    rw [hpj]
  have pstep1 : carry p (j + 2) =
      (p (j + 1) + carry p (j + 1)) / 10 := rfl
  have pstep2 : carry p (j + 3) =
      (p (j + 2) + carry p (j + 2)) / 10 := rfl
  have pem0 := source_emission p N j hp hpc hj0 hjN hports
  rw [hpj,hprev] at pem0
  have pem1 := source_emission p N (j + 1) hp hpc (by omega) hj1 hports
  rw [show j + 1 - 1 = j by omega,hpj] at pem1
  have pem2 := source_emission p N (j + 2) hp hpc (by omega) hj hports
  rw [show j + 2 - 1 = j + 1 by omega] at pem2
  exact twelve_three_edges (ha0 := carry_bounded p N hp.2.2.1 j (by omega))
    (ha1 := pstep0) (ha2 := pstep1) (ha3 := pstep2)
    (hp1 := halphabet (j + 1) hj1) (hp2 := halphabet (j + 2) hj)
    (hq1 := hq.2.2.1 (j + 1) hj1) (hq2 := hq.2.2.1 (j + 2) hj)
    (hh1 := carry_bounded q N hq.2.2.1 (N - 1 - (j + 1)) (by omega))
    (hh2 := carry_bounded q N hq.2.2.1 (N - 1 - (j + 2)) (by omega))
    (hb1 := qstep1.1) (hr1 := qstep1.2) (heq1 := qbal1)
    (hb2 := qstep2.1) (hr2 := qstep2.2) (heq2 := qbal2)
    (hem0 := pem0) (hem1 := pem1) (hem2 := pem2)
    (e0 := e0) (e1 := e1) (e2 := e2)

#print axioms twelve_onset_forces_sixteen

/-- The same restriction obtained from an actual suffix of the grammar
walk. Its remaining quiet suffix is retained for subsequent propagation. -/
theorem twelve_onset_walk_continuation
    (p q : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hqp : ∀ k, k < N → nextColumns q N k = p k)
    (hports : ∀ k, k < N → carry p (k + 1) = carry p (N - k))
    (halphabet : ∀ k, k < N → p k = 0 ∨ p k = 5 ∨ p k = 9 ∨ p k = 14)
    (hj0 : 0 < j) (hj : j + 2 < N)
    (hprev : p (j - 1) = 9) (hpj : p j = 5) (hqj : q j = 12)
    (hql : carry q j = 0) (hqh : carry q (N - j) = 1)
    (hwalk : Walk Phase.quiet
      (word (nextColumns p N) j (N + 1 - j)) Phase.quiet) :
    q (j + 1) = 16 ∧ p (j + 1) = 14 ∧
      carry q (j + 2) = 1 ∧ carry q (N - 1 - (j + 1)) = 1 ∧
      ((q (j + 2) = 9 ∧ p (j + 2) = 0 ∧
          carry q (j + 3) = 1 ∧ carry q (N - 1 - (j + 2)) = 1) ∨
        (q (j + 2) = 14 ∧ p (j + 2) = 9 ∧
          carry q (j + 3) = 1 ∧ carry q (N - 1 - (j + 2)) = 0)) ∧
      Walk Phase.quiet
        (word (nextColumns p N) (j + 3) (N + 1 - (j + 3))) Phase.quiet := by
  rw [show N + 1 - j = (N + 1 - (j + 1)) + 1 by omega] at hwalk
  change Walk Phase.quiet
    (nextColumns p N j ::
      word (nextColumns p N) (j + 1) (N + 1 - (j + 1)))
    Phase.quiet at hwalk
  cases hwalk with
  | cons e0 tail1 =>
      rw [show N + 1 - (j + 1) = (N + 1 - (j + 2)) + 1 by omega] at tail1
      change Walk _
        (nextColumns p N (j + 1) ::
          word (nextColumns p N) (j + 2) (N + 1 - (j + 2)))
        Phase.quiet at tail1
      cases tail1 with
      | cons e1 tail2 =>
          rw [show N + 1 - (j + 2) = (N + 1 - (j + 3)) + 1 by omega] at tail2
          change Walk _
            (nextColumns p N (j + 2) ::
              word (nextColumns p N) (j + 3) (N + 1 - (j + 3)))
            Phase.quiet at tail2
          cases tail2 with
          | cons e2 tail3 =>
              obtain ⟨hphase,hq1,hp1,hlo,hhi,hnext⟩ :=
                twelve_onset_forces_sixteen p q N j hp hq hpc hqc hqp
                  hports halphabet hj0 hj hprev hpj hqj hql hqh _ _ _
                  e0 e1 e2
              rw [hphase] at tail3
              exact ⟨hq1,hp1,hlo,hhi,hnext,tail3⟩

#print axioms twelve_onset_walk_continuation

end Actual196AZeroTwelveOnset
