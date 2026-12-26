import P196.Actual196AZeroInterior
import P196.Actual196OverflowSkewNine

/-!
# The first actual A0 interior defect is nine, not five

The complete short-block source word is followed through the same
actual fourth predecessor. An initial odd coefficient5 would force
a mixed nine-port, which cannot reach the true row boundary.
The coefficient9 branch remains open.
-/

namespace Actual196AZeroFirstOddNine

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

private def OverflowStep (v a b x c d z y : Nat) : Prop :=
  c = (x + a) / 10 ∧ b = (v + d) / 10 ∧
    d = (x + z) / 10 ∧ y + 10 * (c + b) = x + v + a + d

private theorem physical_step (r : Nat → Nat) (M i : Nat)
    (hr : Admissible M r) (hc : carry r M = 1)
    (hi0 : 0 < i) (hi : i < M) :
    OverflowStep (r (i - 1)) (carry r i) (carry r (M - i + 1))
      (r i) (carry r (i + 1)) (carry r (M - i))
      (carry r (M - 1 - i)) (nextColumns r M i) := by
  have hp := folded_carry_transition r M i hi hr.2.2.2.1
  have hprev := (folded_carry_transition r M (i - 1)
    (by omega) hr.2.2.2.1).2
  rw [show M - (i - 1) = M - i + 1 by omega,
    show M - 1 - (i - 1) = M - i by omega] at hprev
  exact ⟨hp.1,hprev,hp.2,
    next_column_overflow_interior r M i hi0 hi hr.2.2.2.1 hc⟩

private def EvenPort (s : Phase) (p a v b c : Nat) : Prop :=
  match s with
  | Phase.quiet =>
      p = 0 ∧ a = 0 ∧
        ((v = 0 ∧ b = 0 ∧ c = 0) ∨ (v = 9 ∧ b = 1 ∧ c = 1))
  | Phase.rise =>
      p = 14 ∧ a = 1 ∧
        ((v = 7 ∧ b = 0 ∧ c = 0) ∨ (v = 16 ∧ b = 1 ∧ c = 1))
  | Phase.fall =>
      p = 14 ∧ a = 1 ∧
        ((v = 0 ∧ b = 0 ∧ c = 0) ∨ (v = 9 ∧ b = 1 ∧ c = 1))
  | Phase.hold => False

private theorem even_scalar
    (s t : Phase) (w p a v b c x d y z e f u : Nat)
    (hp : EvenPort s p a v b c) (he : Edge s w t)
    (hx : x = 0 ∨ x = 14) (hd : d = (x + a) / 10)
    (hw : w + 10 * (d + a) = x + p + a + d)
    (hhalf : x = 2 * y) (hz : z ≤ 18) (hu : u ≤ 1)
    (hr : OverflowStep v b c z e f u y) :
    EvenPort t x d z e f := by
  rcases hr with ⟨hrl,hrprev,hrh,hrout⟩
  have hleftLow : e * 10 ≤ z + b := by
    rw [hrl]
    exact Nat.div_mul_le_self _ _
  have hleftHigh : z + b < (e + 1) * 10 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).1
    rw [← hrl]
    omega
  have hrightLow : f * 10 ≤ z + u := by
    rw [hrh]
    exact Nat.div_mul_le_self _ _
  have hrightHigh : z + u < (f + 1) * 10 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).1
    rw [← hrh]
    omega
  clear hrl hrprev hrh
  cases he <;> simp only [EvenPort] at hp ⊢
  all_goals
    first
    | exact False.elim hp
    | rcases hp with ⟨rfl,rfl,hport⟩
      rcases hport with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      all_goals
        have hleftCases : e = 0 ∨ e = 1 := by omega
        have hrightCases : f = 0 ∨ f = 1 := by omega
        rcases hleftCases with rfl | rfl <;>
          rcases hrightCases with rfl | rfl <;>
          rcases hx with rfl | rfl <;>
          simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] at hd <;>
          omega

private theorem first_five_scalar
    (s t : Phase) (w p a v b c z e f u : Nat)
    (hp : EvenPort s p a v b c) (he : Edge s w t)
    (hw : w + 10 * a = 5 + p + a)
    (hz : z ≤ 18) (hu : u ≤ 1)
    (hr : OverflowStep v b c z e f u 2) :
    t = Phase.rise ∧
      ((z = 2 ∧ e = 0 ∧ f = 0) ∨ (z = 11 ∧ e = 1 ∧ f = 1)) := by
  rcases hr with ⟨hrl,hrprev,hrh,hrout⟩
  have hrightBound : f < 2 := by
    rw [hrh]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega)
  cases he with
  | quiet_zero => simp only [EvenPort] at hp; omega
  | quiet_five =>
      refine ⟨rfl,?_⟩
      simp only [EvenPort] at hp
      have hleftBound : e < 2 := by
        rw [hrl]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega)
      have hleftCases : e = 0 ∨ e = 1 := by omega
      have hrightCases : f = 0 ∨ f = 1 := by omega
      rcases hleftCases with rfl | rfl <;>
        rcases hrightCases with rfl | rfl <;>
        omega
  | rise_ten => simp only [EvenPort] at hp; omega
  | rise_fifteen => simp only [EvenPort] at hp; omega
  | hold_nine => exact False.elim hp
  | hold_fifteen => exact False.elim hp
  | fall_five => simp only [EvenPort] at hp; omega

private theorem five_next_scalar
    (t : Phase) (w x d y ql qr v a b z rl rr u : Nat)
    (he : Edge Phase.rise w t)
    (hx : x = 0 ∨ x = 5 ∨ x = 9 ∨ x = 14)
    (hd : d = x / 10)
    (hw : w + 10 * d = x + 5 + d)
    (hy : y ≤ 18) (hqr : qr ≤ 1)
    (hql : ql = y / 10) (hqh : 1 = (y + qr) / 10)
    (hout : x + 10 * (ql + 1) = 2 * y + qr)
    (hv : (v = 2 ∧ a = 0 ∧ b = 0) ∨
      (v = 11 ∧ a = 1 ∧ b = 1))
    (hz : z ≤ 18) (hu : u ≤ 1)
    (hr : OverflowStep v a b z rl rr u y) :
    t = Phase.fall ∧ x = 5 ∧ y = 12 ∧ ql = 1 ∧ qr = 1 ∧
      z = 9 ∧ rl = 0 ∧ rr = 1 := by
  rcases hr with ⟨hrl,hrprev,hrh,hrout⟩
  have hrightBound : rr < 2 := by
    rw [hrh]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega)
  cases he with
  | rise_ten =>
      refine ⟨rfl,?_⟩
      omega
  | rise_fifteen => omega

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

private theorem short_walk (xs : List Nat) (hs : ShortBlocks xs) :
    Walk Phase.quiet xs Phase.quiet := by
  induction hs with
  | nil => exact Walk.nil _
  | zero _ ih => exact Walk.cons Edge.quiet_zero ih
  | short _ ih =>
      exact Walk.cons Edge.quiet_five
        (Walk.cons Edge.rise_ten (Walk.cons Edge.fall_five ih))

private theorem even_prefix_walk
    (p q r : Nat → Nat) (N k : Nat)
    (hp : Admissible N p) (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hrc : carry r (N - 1) = 1)
    (hrq : ∀ j, j < N → nextColumns r (N - 1) j = q j)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hports : ∀ j, j < N → carry p (j + 1) = carry p (N - j))
    (hhead : p 0 = 14) (hk0 : 0 < k) (hk : k < N - 1)
    (heven : ∀ j, j < k → p j = 0 ∨ p j = 14)
    (hhalf : ∀ j, j < k → p j = 2 * q j) :
    ∀ j, j < k → ∃ s : Phase,
      EvenPort s (p j) (carry p (j + 1))
        (r j) (carry r (j + 1)) (carry r (N - 1 - j)) ∧
      Walk s (word (nextColumns p N) (j + 1) (N - j)) Phase.quiet := by
  have hq0 : q 0 = 7 := by
    have he := hhalf 0 hk0
    rw [hhead] at he
    omega
  have hrout := next_column_overflow_outer r (N - 1) hr.1 hrc
  rw [hrq 0 (by omega),hq0] at hrout
  have hr0 : r 0 = 16 := by
    have hb := hr.2.2.1 0 hr.1
    have hc := carry_bounded r (N - 1) hr.2.2.1 1 (by omega)
    have hlarge : ¬ r 0 ≤ 8 := by
      intro hs
      have hz := outer_small_no_overflow r (N - 1) hr hs
      omega
    omega
  have hr1 : carry r 1 = 1 := by omega
  have hp1 : carry p 1 = 1 := by
    change (p 0 + carry p 0) / 10 = 1
    rw [hhead,show carry p 0 = 0 by rfl]
  have hpout := next_column_overflow_outer p N hp.1 hpc
  rw [hhead,hp1] at hpout
  have hroot : nextColumns p N 0 = 5 := by omega
  have hwalk := short_walk _ hshort
  change Walk Phase.quiet
    (nextColumns p N 0 :: word (nextColumns p N) 1 N) Phase.quiet at hwalk
  rw [hroot] at hwalk
  have hstart : Walk Phase.rise (word (nextColumns p N) 1 N)
      Phase.quiet := by
    cases hwalk with
    | cons he ht =>
        cases he
        exact ht
  have hport : EvenPort Phase.rise (p 0) (carry p 1)
      (r 0) (carry r 1) (carry r (N - 1)) := by
    exact ⟨hhead,hp1,Or.inr ⟨hr0,hr1,hrc⟩⟩
  intro j
  induction j with
  | zero =>
      intro _hj
      exact ⟨Phase.rise,by simpa only [Nat.zero_add,Nat.sub_zero] using hport,
        by simpa only [Nat.zero_add,Nat.sub_zero] using hstart⟩
  | succ j ih =>
      intro hj
      obtain ⟨s,hprev,hw⟩ := ih (by omega)
      have hlength : N - j = (N - (j + 1)) + 1 := by omega
      rw [hlength] at hw
      change Walk s
        (nextColumns p N (j + 1) ::
          word (nextColumns p N) (j + 1 + 1) (N - (j + 1)))
        Phase.quiet at hw
      cases hw with
      | cons he ht =>
          refine ⟨_,?_,ht⟩
          have hjN : j + 1 < N := by omega
          have hjM : j + 1 < N - 1 := by omega
          have hd : carry p (j + 1 + 1) =
              (p (j + 1) + carry p (j + 1)) / 10 := rfl
          have hem := source_emission p N (j + 1) hp hpc
            (by omega) hjN hports
          rw [show j + 1 - 1 = j by omega] at hem
          have hrs := physical_step r (N - 1) (j + 1) hr hrc
            (by omega) hjM
          rw [show j + 1 - 1 = j by omega,
            show N - 1 - (j + 1) + 1 = N - 1 - j by omega,
            hrq (j + 1) hjN] at hrs
          exact even_scalar (hp := hprev) (he := he)
            (hx := heven (j + 1) hj) (hd := hd) (hw := hem)
            (hhalf := hhalf (j + 1) hj)
            (hz := hr.2.2.1 (j + 1) hjM)
            (hu := carry_bounded r (N - 1) hr.2.2.1
              (N - 1 - 1 - (j + 1)) (by omega))
            (hr := hrs)

private theorem first_five_impossible
    (p q r : Nat → Nat) (N i : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ j, j < N → nextColumns q N j = p j)
    (hrq : ∀ j, j < N → nextColumns r (N - 1) j = q j)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi0 : 0 < i) (hiM : i + 1 < N - 1)
    (hbefore : ∀ j, j < i → p j % 2 = 0)
    (hqpref : ∀ n, n ≤ i → carry q n = 0 ∧ carry q (N - n) = 0)
    (hfive : p i = 5) (htwo : q i = 2)
    (hql : carry q (i + 1) = 0)
    (hqh : carry q (N - 1 - i) = 1) : False := by
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hports : ∀ j, j < N → carry p (j + 1) = carry p (N - j) :=
    fun j hj => (hpp j hj).2
  have heven : ∀ j, j < i → p j = 0 ∨ p j = 14 := by
    intro j hj
    have ha := (hpp j (by omega)).1
    have he := hbefore j hj
    omega
  have hhalf : ∀ j, j < i → p j = 2 * q j := by
    intro j hj
    have he := next_column_no_overflow q N j (by omega) hq.2.2.2.1 hqc
    rw [hqp j (by omega)] at he
    have h0 := hqpref j (by omega)
    have h1 := hqpref (j + 1) (by omega)
    rw [show N - (j + 1) = N - 1 - j by omega] at h1
    omega
  obtain ⟨s,hprev,hw⟩ := even_prefix_walk p q r N i hp hr hpc hrc hrq
    hshort hports hhead hi0 (by omega) heven hhalf (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega,
    show N - 1 - (i - 1) = N - 1 - i + 1 by omega] at hprev
  rw [show i - 1 + 1 = i by omega,
    show N - (i - 1) = (N - i) + 1 by omega] at hw
  change Walk s
    (nextColumns p N i :: word (nextColumns p N) (i + 1) (N - i))
    Phase.quiet at hw
  cases hw with
  | cons he ht =>
      have hiN : i < N := by omega
      have hpi := carry_bounded p N hp.2.2.1 i (by omega)
      have hstep : carry p (i + 1) = (p i + carry p i) / 10 := rfl
      rw [hfive] at hstep
      have hpcnext : carry p (i + 1) = 0 := by omega
      have hem := source_emission p N i hp hpc hi0 hiN hports
      rw [hfive,hpcnext] at hem
      have hbal : nextColumns p N i + 10 * carry p i =
          5 + p (i - 1) + carry p i := by omega
      have hrs := physical_step r (N - 1) i hr hrc hi0 (by omega)
      rw [hrq i hiN,htwo] at hrs
      obtain ⟨hphase,hrport⟩ := first_five_scalar
        (hp := hprev) (he := he) (hw := hbal)
        (hz := hr.2.2.1 i (by omega))
        (hu := carry_bounded r (N - 1) hr.2.2.1
          (N - 1 - 1 - i) (by omega))
        (hr := hrs)
      rw [hphase] at ht
      rw [show N - i = (N - (i + 1)) + 1 by omega] at ht
      change Walk Phase.rise
        (nextColumns p N (i + 1) ::
          word (nextColumns p N) (i + 1 + 1) (N - (i + 1)))
        Phase.quiet at ht
      cases ht with
      | cons he' _ht' =>
          have hinext : i + 1 < N := by omega
          have hd : carry p (i + 1 + 1) = p (i + 1) / 10 := by
            change (p (i + 1) + carry p (i + 1)) / 10 = p (i + 1) / 10
            rw [hpcnext, Nat.add_zero]
          have hem' := source_emission p N (i + 1) hp hpc
            (by omega) hinext hports
          rw [show i + 1 - 1 = i by omega,hfive,hpcnext] at hem'
          have hbal' : nextColumns p N (i + 1) +
              10 * carry p (i + 1 + 1) =
              p (i + 1) + 5 + carry p (i + 1 + 1) := by omega
          have hqt := folded_carry_transition q N (i + 1)
            hinext hq.2.2.2.1
          rw [hql,show N - (i + 1) = N - 1 - i by omega,hqh] at hqt
          have hqe := next_column_no_overflow q N (i + 1)
            hinext hq.2.2.2.1 hqc
          rw [hqp (i + 1) hinext,hql,
            show N - (i + 1) = N - 1 - i by omega,hqh] at hqe
          have hrs' := physical_step r (N - 1) (i + 1)
            hr hrc (by omega) hiM
          rw [show i + 1 - 1 = i by omega,
            show N - 1 - (i + 1) + 1 = N - 1 - i by omega,
            hrq (i + 1) hinext] at hrs'
          obtain ⟨_hphase',_hpnext,_hqnext,hqlo,hqhi,hrnine,hrlo,hrhi⟩ :=
            five_next_scalar (he := he') (hx := (hpp (i + 1) hinext).1)
              (hd := hd) (hw := hbal')
              (hy := hq.2.2.1 (i + 1) hinext)
              (hqr := carry_bounded q N hq.2.2.1
                (N - 1 - (i + 1)) (by omega))
              (hql := by simpa only [Nat.add_zero] using hqt.1)
              (hqh := hqt.2)
              (hout := by simpa only [Nat.add_zero] using hqe)
              (hv := hrport) (hz := hr.2.2.1 (i + 1) hiM)
              (hu := carry_bounded r (N - 1) hr.2.2.1
                (N - 1 - 1 - (i + 1)) (by omega))
              (hr := hrs')
          have hwidth : N - 1 + 1 = N := by omega
          have hq' : Admissible (N - 1 + 1) q := by
            simpa only [hwidth] using hq
          have hrq' : ∀ j, j < N - 1 + 1 →
              nextColumns r (N - 1) j = q j := by
            intro j hj
            exact hrq j (by omega)
          exact Actual196OverflowSkewNine.skew_nine_impossible r q (N - 1)
            (i + 1) hr hq' hrc hrq' hiM hrnine hrlo hrhi hqlo hqhi

private theorem first_nine_scalar
    (s t : Phase) (w p a v b c d z e f u : Nat)
    (hp : EvenPort s p a v b c) (he : Edge s w t)
    (hd : d = (9 + a) / 10)
    (hw : w + 10 * (d + a) = 9 + p + a + d)
    (hz : z ≤ 18) (hu : u ≤ 1)
    (hr : OverflowStep v b c z e f u 4) :
    t = Phase.quiet ∧
      ((z = 4 ∧ e = 0 ∧ f = 0) ∨ (z = 13 ∧ e = 1 ∧ f = 1)) := by
  rcases hr with ⟨hrl,hrprev,hrh,hrout⟩
  have hrightBound : f < 2 := by
    rw [hrh]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega)
  cases he with
  | quiet_zero => simp only [EvenPort] at hp; omega
  | quiet_five => simp only [EvenPort] at hp; omega
  | rise_ten => simp only [EvenPort] at hp; omega
  | rise_fifteen => simp only [EvenPort] at hp; omega
  | hold_nine => exact False.elim hp
  | hold_fifteen => exact False.elim hp
  | fall_five =>
      refine ⟨rfl,?_⟩
      simp only [EvenPort] at hp
      have hleftBound : e < 2 := by
        rw [hrl]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by omega)
      have hleftCases : e = 0 ∨ e = 1 := by omega
      have hrightCases : f = 0 ∨ f = 1 := by omega
      rcases hleftCases with rfl | rfl <;>
        rcases hrightCases with rfl | rfl <;>
        omega

/-- Public interface to the existing whole-word even-prefix walk.
At the first coefficient-nine defect, the same overflow predecessor
has coefficient4 with both shifted ports0, or13 with both ports1. -/
theorem first_nine_fourth_port
    (p q r : Nat → Nat) (N i : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ j, j < N → nextColumns q N j = p j)
    (hrq : ∀ j, j < N → nextColumns r (N - 1) j = q j)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi0 : 0 < i) (hiM : i < N - 1)
    (hbefore : ∀ j, j < i → p j % 2 = 0)
    (hqpref : ∀ n, n ≤ i → carry q n = 0 ∧ carry q (N - n) = 0)
    (hnine : p i = 9) (hfour : q i = 4) :
    (r i = 4 ∧ carry r (i + 1) = 0 ∧ carry r (N - 1 - i) = 0) ∨
    (r i = 13 ∧ carry r (i + 1) = 1 ∧ carry r (N - 1 - i) = 1) := by
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hports : ∀ j, j < N → carry p (j + 1) = carry p (N - j) :=
    fun j hj => (hpp j hj).2
  have heven : ∀ j, j < i → p j = 0 ∨ p j = 14 := by
    intro j hj
    have ha := (hpp j (by omega)).1
    have he := hbefore j hj
    omega
  have hhalf : ∀ j, j < i → p j = 2 * q j := by
    intro j hj
    have he := next_column_no_overflow q N j (by omega) hq.2.2.2.1 hqc
    rw [hqp j (by omega)] at he
    have h0 := hqpref j (by omega)
    have h1 := hqpref (j + 1) (by omega)
    rw [show N - (j + 1) = N - 1 - j by omega] at h1
    omega
  obtain ⟨s,hprev,hw⟩ := even_prefix_walk p q r N i hp hr hpc hrc hrq
    hshort hports hhead hi0 hiM heven hhalf (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega,
    show N - 1 - (i - 1) = N - 1 - i + 1 by omega] at hprev
  rw [show i - 1 + 1 = i by omega,
    show N - (i - 1) = (N - i) + 1 by omega] at hw
  change Walk s
    (nextColumns p N i :: word (nextColumns p N) (i + 1) (N - i))
    Phase.quiet at hw
  cases hw with
  | cons he _ht =>
      have hiN : i < N := by omega
      have hd : carry p (i + 1) = (9 + carry p i) / 10 := by
        change (p i + carry p i) / 10 = (9 + carry p i) / 10
        rw [hnine]
      have hem := source_emission p N i hp hpc hi0 hiN hports
      rw [hnine] at hem
      have hrs := physical_step r (N - 1) i hr hrc hi0 hiM
      rw [hrq i hiN,hfour] at hrs
      exact (first_nine_scalar (hp := hprev) (he := he) (hd := hd)
        (hw := hem) (hz := hr.2.2.1 i hiM)
        (hu := carry_bounded r (N - 1) hr.2.2.1
          (N - 1 - 1 - i) (by omega)) (hr := hrs)).2

#print axioms first_nine_fourth_port

/-- The same even-prefix walk used by first_nine_fourth_port is quiet
immediately after the first coefficient-nine defect. This exposes its
actual carry and exact remaining word; it does not choose a new walk. -/
theorem first_nine_quiet_walk
    (p q r : Nat → Nat) (N i : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ j, j < N → nextColumns q N j = p j)
    (hrq : ∀ j, j < N → nextColumns r (N - 1) j = q j)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi0 : 0 < i) (hiM : i < N - 1)
    (hbefore : ∀ j, j < i → p j % 2 = 0)
    (hqpref : ∀ n, n ≤ i → carry q n = 0 ∧ carry q (N - n) = 0)
    (hnine : p i = 9) (hfour : q i = 4) :
    carry p (i + 1) = 1 ∧
      Walk Phase.quiet
        (word (nextColumns p N) (i + 1) (N - i)) Phase.quiet := by
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hports : ∀ j, j < N → carry p (j + 1) = carry p (N - j) :=
    fun j hj => (hpp j hj).2
  have heven : ∀ j, j < i → p j = 0 ∨ p j = 14 := by
    intro j hj
    have ha := (hpp j (by omega)).1
    have he := hbefore j hj
    omega
  have hhalf : ∀ j, j < i → p j = 2 * q j := by
    intro j hj
    have he := next_column_no_overflow q N j (by omega) hq.2.2.2.1 hqc
    rw [hqp j (by omega)] at he
    have h0 := hqpref j (by omega)
    have h1 := hqpref (j + 1) (by omega)
    rw [show N - (j + 1) = N - 1 - j by omega] at h1
    omega
  obtain ⟨s,hprev,hw⟩ := even_prefix_walk p q r N i hp hr hpc hrc hrq
    hshort hports hhead hi0 hiM heven hhalf (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega,
    show N - 1 - (i - 1) = N - 1 - i + 1 by omega] at hprev
  rw [show i - 1 + 1 = i by omega,
    show N - (i - 1) = (N - i) + 1 by omega] at hw
  change Walk s
    (nextColumns p N i :: word (nextColumns p N) (i + 1) (N - i))
    Phase.quiet at hw
  cases hw with
  | cons he ht =>
      have hiN : i < N := by omega
      have hd : carry p (i + 1) = (9 + carry p i) / 10 := by
        change (p i + carry p i) / 10 = (9 + carry p i) / 10
        rw [hnine]
      have hem := source_emission p N i hp hpc hi0 hiN hports
      rw [hnine] at hem
      have hrs := physical_step r (N - 1) i hr hrc hi0 hiM
      rw [hrq i hiN,hfour] at hrs
      have hphase := (first_nine_scalar (hp := hprev) (he := he) (hd := hd)
        (hw := hem) (hz := hr.2.2.1 i hiM)
        (hu := carry_bounded r (N - 1) hr.2.2.1
          (N - 1 - 1 - i) (by omega)) (hr := hrs)).1
      have hcarry : carry p (i + 1) = 1 := by
        generalize houtput : nextColumns p N i = wout at he
        cases he <;> simp only [EvenPort] at hprev <;> omega
      exact ⟨hcarry,by simpa only [hphase] using ht⟩


#print axioms first_nine_quiet_walk

private theorem word_agrees (p q : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → p i = q i) :
    ∀ n i, i + n ≤ L → word p i n = word q i n := by
  intro n
  induction n with
  | zero =>
      intro i _hi
      rfl
  | succ n ih =>
      intro i hi
      simp only [word]
      rw [h i (by omega),ih (i + 1) (by omega)]

/-- The first unequal mirrored digits in the actual second predecessor
are4 and5. The alternative2 and3 would force a skew nine-port in the
same actual fourth predecessor, contradicting its terminal overflow.

Every canonical witness, ordinary time, whole short-block word and
computed row link comes from the existing interior theorem. The four
later low-carry onset alternatives remain unresolved. -/
theorem actual_A0_first_odd_nine
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ e f g h : Nat → Nat, ∃ i j : Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      carry (columnSum e L) L = 0 ∧
      carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      ShortBlocks (word (columnSum e L) 0 L) ∧
      Actual196AZeroInterior.CarryIsland
        (columnSum f (L - 1)) (columnSum g (L - 1))
        (L - 1) (m + 5) i j ∧
      columnSum f (L - 1) i = 9 ∧ columnSum g (L - 1) i = 4 ∧
      f i = 4 ∧ f (L - 1 - 1 - i) = 5 ∧
      (∀ r, r < i → f r = f (L - 1 - 1 - r)) ∧
      (∀ r, r < L →
        nextColumns (columnSum e L) L r = columnSum d L r) ∧
      (∀ r, r < L →
        nextColumns (columnSum f (L - 1)) (L - 1) r = columnSum e L r) ∧
      (∀ r, r < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) r =
          columnSum f (L - 1) r) ∧
      (∀ r, r < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) r =
          columnSum g (L - 1) r) ∧
      2 * m + 14 ≤ L := by
  obtain ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,
      hshortE,hIsland,hdigitPair,hsame,hed,hfe,hgf,hhg,hlarge⟩ :=
    Actual196AZeroInterior.actual_A0_interior_carry_island
      t L m d ht hm hwide hcan hp hc hfirst hpal
  let N := L - 1
  let p := columnSum f N
  let q := columnSum g N
  let r := columnSum h (N - 1)
  have hpA : Admissible N p := canonical_admissible _ _ _ hf
  have hqA : Admissible N q := canonical_admissible _ _ _ hg
  have hNM : N - 1 = L - 2 := by dsimp only [N]; omega
  have hh' : Canonical (orbit 196 (t - 4)) h (N - 1) := by
    rw [hNM]
    exact hh
  have hrA : Admissible (N - 1) r := canonical_admissible _ _ _ hh'
  have hrc : carry r (N - 1) = 1 := by
    change carry (columnSum h (N - 1)) (N - 1) = 1
    rw [hNM]
    exact hch
  have hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a := by
    intro a ha
    change nextColumns (columnSum h (N - 1)) (N - 1) a = columnSum g N a
    rw [hNM]
    exact hhg a ha
  have hNL : N + 1 = L := by dsimp only [N]; omega
  have hword : word (nextColumns p N) 0 (N + 1) =
      word (columnSum e L) 0 L := by
    rw [hNL]
    exact word_agrees _ _ L hfe L 0 (by omega)
  have hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)) := by
    rw [hword]
    exact hshortE
  have hpHead : p 0 = 14 := by
    simpa only [Actual196AZeroNineRun.middleRow] using
      ZeroGapBWhole.prefix_value p (m + 5)
        (Actual196AZeroNineRun.middleRow m 14 14) hrow 0 (by omega)
  have hsave := hIsland
  change Actual196AZeroInterior.CarryIsland p q N (m + 5) i j at hIsland
  rcases hIsland with ⟨hki,hjlow,hjhigh,hentry,_hpeak,hbefore,hports,
    hql,hqh,_hjzero,_hjone⟩
  have hi0 : 0 < i := by omega
  have hiM : i + 1 < N - 1 := by omega
  have hnine : p i = 9 ∧ q i = 4 := by
    rcases hentry with hfive | hnine
    · exact False.elim
        (first_five_impossible p q r N i hpA hqA hrA hcf hcg hrc hgf hrq
          hshort hpHead hi0 hiM hbefore hports hfive.1 hfive.2 hql hqh)
    · exact hnine
  change (f i = 2 ∧ f (N - 1 - i) = 3) ∨
    (f i = 4 ∧ f (N - 1 - i) = 5) at hdigitPair
  have hdigits : f i = 4 ∧ f (N - 1 - i) = 5 := by
    rcases hdigitPair with htwo | hfour
    · have hsum : p i = f i + f (N - 1 - i) := rfl
      omega
    · exact hfour
  exact ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,
    hshortE,hsave,hnine.1,hnine.2,hdigits.1,hdigits.2,hsame,
    hed,hfe,hgf,hhg,hlarge⟩

#print axioms actual_A0_first_odd_nine

end Actual196AZeroFirstOddNine
