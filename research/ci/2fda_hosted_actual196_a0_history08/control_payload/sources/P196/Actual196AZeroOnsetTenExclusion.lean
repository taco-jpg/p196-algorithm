import P196.Actual196AZeroAlternatingRise

/-!
# The earliest actual A0 carry rise cannot have coefficient ten

The exact quiet tail of the existing whole-word walk is retained through
the coefficient-nine holding interval. At a ten onset, the same fourth
predecessor forces the next actual pair to be(q,p)=(6,14), with normalized
fourth-predecessor coefficient0 or1. The following grammar row requires
a third-predecessor coefficient at least12, while its actual overflow
predecessor can produce at most11.

All row indices and canonical orbit witnesses are preserved. This removes
only onset10; onset12 and onset14 remain unresolved. Source only.
-/

namespace Actual196AZeroOnsetTenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor
open Actual196AZeroAlternatingRise

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A bounded carry-normalized coefficient with equal shifted ports. -/
private def BandPort (lo hi v a b : Nat) : Prop :=
  a = b ∧ a ≤ 1 ∧ lo + 9 * a ≤ v ∧ v ≤ hi + 9 * a

-- The same physical balance used in AlternatingRise, with no new row.
private theorem overflow_balance (r : Nat → Nat) (M i : Nat)
    (hr : Admissible M r) (hc : carry r M = 1)
    (hi0 : 0 < i) (hi : i < M) :
    carry r (i + 1) = (r i + carry r i) / 10 ∧
    carry r (M - i + 1) = (r (i - 1) + carry r (M - i)) / 10 ∧
    carry r (M - i) = (r i + carry r (M - 1 - i)) / 10 ∧
    nextColumns r M i +
        10 * (carry r (i + 1) + carry r (M - i + 1)) =
      r i + r (i - 1) + carry r i + carry r (M - i) := by
  have hp := folded_carry_transition r M i hi hr.2.2.2.1
  have hprev := (folded_carry_transition r M (i - 1)
    (by omega) hr.2.2.2.1).2
  rw [show M - (i - 1) = M - i + 1 by omega,
    show M - 1 - (i - 1) = M - i by omega] at hprev
  exact ⟨hp.1,hprev,hp.2,
    next_column_overflow_interior r M i hi0 hi hr.2.2.2.1 hc⟩

-- This is the existing FirstOddNine source-emission identity.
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

private theorem ten_band
    (s v a b x c d z : Nat)
    (hp : AlternatingPort s v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : 10 + 10 * (c + b) = x + v + a + d) :
    BandPort 5 6 x c d := by
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  simp only [AlternatingPort,BandPort] at hp ⊢
  omega

private theorem quiet_next_options
    (t : Phase) (w x d y ql qr : Nat)
    (he : Edge Phase.quiet w t)
    (hx : x = 0 ∨ x = 5 ∨ x = 9 ∨ x = 14)
    (hd : d = x / 10) (hw : w + 10 * d = x + d)
    (hy : y ≤ 18) (hqr : qr ≤ 1)
    (hlo : ql = (y + 1) / 10) (hhi : 0 = (y + qr) / 10)
    (hout : x + 10 * ql = 2 * y + 1 + qr) :
    t = Phase.rise ∧
      ((x = 5 ∧ d = 0 ∧ y = 2 ∧ ql = 0 ∧ qr = 0) ∨
        (x = 14 ∧ d = 1 ∧ y = 6 ∧ ql = 0 ∧ qr = 1)) := by
  cases he with
  | quiet_zero => omega
  | quiet_five =>
      refine ⟨rfl,?_⟩
      omega

private theorem after_ten_band
    (v a b x c d z y : Nat)
    (hp : BandPort 5 6 v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : y + 10 * (c + b) = x + v + a + d)
    (hy : y = 2 ∨ y = 6) :
    y = 6 ∧ BandPort 0 1 x c d := by
  simp only [BandPort] at hp ⊢
  omega

private theorem small_band_output_bound
    (v a b x c d z y : Nat)
    (hp : BandPort 0 1 v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : y + 10 * (c + b) = x + v + a + d) :
    y ≤ 11 := by
  simp only [BandPort] at hp
  omega

private theorem rise_next_large
    (t : Phase) (w x d y ql qr : Nat)
    (he : Edge Phase.rise w t)
    (hx : x = 0 ∨ x = 5 ∨ x = 9 ∨ x = 14)
    (hd : d = (x + 1) / 10)
    (hw : w + 10 * (d + 1) = x + 14 + 1 + d)
    (hy : y ≤ 18) (hqr : qr ≤ 1)
    (hlo : ql = y / 10) (hhi : 1 = (y + qr) / 10)
    (hout : x + 10 * (ql + 1) = 2 * y + qr) :
    12 ≤ y := by
  cases he <;> omega

private theorem quiet_nine_run
    (p : Nat → Nat) (N i j : Nat) (hp : Admissible N p)
    (hpc : carry p N = 1) (_hij : i < j) (hj : j < N)
    (hports : ∀ a, a < N → carry p (a + 1) = carry p (N - a))
    (hnines : ∀ a, i ≤ a → a < j → p a = 9)
    (hcarry : carry p (i + 1) = 1)
    (hwalk : Walk Phase.quiet
      (word (nextColumns p N) (i + 1) (N - i)) Phase.quiet) :
    ∀ s, i + s < j →
      carry p (i + s + 1) = 1 ∧
      Walk Phase.quiet
        (word (nextColumns p N) (i + s + 1) (N - (i + s)))
        Phase.quiet := by
  intro s
  induction s with
  | zero =>
      intro _hs
      exact ⟨by simpa only [Nat.add_zero] using hcarry,
        by simpa only [Nat.add_zero] using hwalk⟩
  | succ s ih =>
      intro hs
      obtain ⟨hc,hw⟩ := ih (by omega)
      have hk : i + (s + 1) < N := by omega
      have hprev : p (i + s) = 9 := hnines _ (by omega) (by omega)
      have hcurrent : p (i + (s + 1)) = 9 := hnines _ (by omega) hs
      have hcs : carry p (i + (s + 1)) = 1 := by
        simpa only [Nat.add_assoc] using hc
      have hn : carry p (i + (s + 1) + 1) = 1 := by
        change (p (i + (s + 1)) + carry p (i + (s + 1))) / 10 = 1
        rw [hcurrent,hcs]
      have hem := source_emission p N (i + (s + 1)) hp hpc
        (by omega) hk hports
      rw [show i + (s + 1) - 1 = i + s by omega,
        hprev,hcurrent,hcs,hn] at hem
      have hz : nextColumns p N (i + (s + 1)) = 0 := by omega
      rw [show N - (i + s) = (N - (i + (s + 1))) + 1 by omega] at hw
      change Walk Phase.quiet
        (nextColumns p N (i + (s + 1)) ::
          word (nextColumns p N) (i + (s + 1) + 1)
            (N - (i + (s + 1)))) Phase.quiet at hw
      rw [hz] at hw
      cases hw with
      | cons he ht =>
          cases he
          exact ⟨hn,ht⟩

/-- The walk is the exact tail of the original ShortBlocks word.
It is quiet before the earliest low-carry rise, with the preceding
actual source coefficient9 and its genuine outgoing carry1. -/
theorem nine_holding_quiet_before_rise
    (p q r : Nat → Nat) (N k i j : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ a, a < N → nextColumns q N a = p a)
    (hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi0 : 0 < i)
    (hisland : NineHoldingIsland p q r N k i j) :
    p (j - 1) = 9 ∧ carry p j = 1 ∧
      Walk Phase.quiet
        (word (nextColumns p N) j (N + 1 - j)) Phase.quiet := by
  rcases hisland with ⟨hIsland,hnine,hfour,_hzero,hrun,_hpeak,_h14⟩
  rcases hIsland with ⟨_hki,hij,hj,_hentry,_hpeak4,hbefore,hqpref,
    _hql,_hqh,_hjzero,_hjone⟩
  have hstart := Actual196AZeroFirstOddNine.first_nine_quiet_walk
    p q r N i hp hq hr hpc hqc hrc hqp hrq hshort hhead
    hi0 (by omega) hbefore hqpref hnine hfour
  have hnines : ∀ a, i ≤ a → a < j → p a = 9 := by
    intro a ha haj
    by_cases hai : a = i
    · simpa only [hai] using hnine
    · have h := (hrun (a - i) (by omega)).2.2.2 (by omega)
      simpa only [show i + (a - i) = a by omega] using h.2
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hwalk := quiet_nine_run p N i j hp hpc (by omega) (by omega)
    (fun a ha => (hpp a ha).2) hnines hstart.1 hstart.2
    (j - 1 - i) (by omega)
  rw [show i + (j - 1 - i) = j - 1 by omega,
    show j - 1 + 1 = j by omega,
    show N - (j - 1) = N + 1 - j by omega] at hwalk
  exact ⟨hnines (j - 1) (by omega) (by omega),hwalk.1,hwalk.2⟩

/-- The ten branch is incompatible with the next two genuine columns
of the same fourth predecessor. The short-block walk is never restarted. -/
theorem nine_holding_onset_ten_impossible
    (p q r : Nat → Nat) (N k i j : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ a, a < N → nextColumns q N a = p a)
    (hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi2 : 2 ≤ i)
    (hisland : NineHoldingIsland p q r N k i j) :
    q j ≠ 10 := by
  intro hten
  have hquiet := nine_holding_quiet_before_rise p q r N k i j
    hp hq hr hpc hqc hrc hqp hrq hshort hhead (by omega) hisland
  rcases hisland with ⟨hIsland,_hnine,_hfour,_hzero,hrun,hpeak,_h14⟩
  rcases hIsland with ⟨_hki,hij,hjhigh,_hentry,_hpeak4,_hbefore,_hqpref,
    _hql,_hqh,hjzero,hjone⟩
  have hjN : j < N := by omega
  have hjM : j < N - 1 := by omega
  have hj2 : j + 2 < N - 1 := by omega
  have hpj : p j = 0 := by omega
  have hlast := hrun (j - 1 - i) (by omega)
  rw [show i + (j - 1 - i) = j - 1 by omega,
    show j - 1 + 1 = j by omega,
    show N - 1 - (j - 1) = N - 1 - j + 1 by omega] at hlast
  have hqouter : carry q (N - j) = 1 := by
    rw [show N - j = N - 1 - j + 1 by omega]
    exact hlast.1
  have hqe := next_column_no_overflow q N j hjN hq.2.2.2.1 hqc
  rw [hqp j hjN,hten,hpj,hjzero,hjone,hqouter] at hqe
  have hqreverse : carry q (N - 1 - j) = 0 := by omega
  have hrs := overflow_balance r (N - 1) j hr hrc (by omega) hjM
  rw [hrq j hjN,hten] at hrs
  obtain ⟨hrlo,hrprev,hrhi,hrem⟩ := hrs
  have htenBand := ten_band (hp := hlast.2.1)
    (hx := hr.2.2.1 j hjM)
    (hz := carry_bounded r (N - 1) hr.2.2.1
      (N - 1 - 1 - j) (by omega))
    (hlo := hrlo) (hprev := hrprev) (hhi := hrhi) (hout := hrem)
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hports : ∀ a, a < N → carry p (a + 1) = carry p (N - a) :=
    fun a ha => (hpp a ha).2
  have hpcj : carry p (j + 1) = 0 := by
    change (p j + carry p j) / 10 = 0
    rw [hpj,hquiet.2.1]
  have hem := source_emission p N j hp hpc (by omega) hjN hports
  rw [hpj,hquiet.1,hquiet.2.1,hpcj] at hem
  have hwordzero : nextColumns p N j = 0 := by omega
  have hafter : Walk Phase.quiet
      (word (nextColumns p N) (j + 1) (N - j)) Phase.quiet := by
    have hw := hquiet.2.2
    rw [show N + 1 - j = (N - j) + 1 by omega] at hw
    change Walk Phase.quiet
      (nextColumns p N j :: word (nextColumns p N) (j + 1) (N - j))
      Phase.quiet at hw
    rw [hwordzero] at hw
    cases hw with
    | cons he ht =>
        cases he
        exact ht
  rw [show N - j = (N - (j + 1)) + 1 by omega] at hafter
  change Walk Phase.quiet
    (nextColumns p N (j + 1) ::
      word (nextColumns p N) (j + 1 + 1) (N - (j + 1)))
    Phase.quiet at hafter
  cases hafter with
  | cons he htail =>
      have hkN : j + 1 < N := by omega
      have hkM : j + 1 < N - 1 := by omega
      have hd : carry p (j + 1 + 1) = p (j + 1) / 10 := by
        change (p (j + 1) + carry p (j + 1)) / 10 = p (j + 1) / 10
        rw [hpcj, Nat.add_zero]
      have hepk := source_emission p N (j + 1) hp hpc
        (by omega) hkN hports
      rw [show j + 1 - 1 = j by omega,hpj,hpcj] at hepk
      have hepk' : nextColumns p N (j + 1) +
          10 * carry p (j + 1 + 1) =
          p (j + 1) + carry p (j + 1 + 1) := by omega
      have htq := folded_carry_transition q N (j + 1) hkN hq.2.2.2.1
      rw [hjone,show N - (j + 1) = N - 1 - j by omega,hqreverse] at htq
      have heq := next_column_no_overflow q N (j + 1) hkN hq.2.2.2.1 hqc
      rw [hqp (j + 1) hkN,hjone,
        show N - (j + 1) = N - 1 - j by omega,hqreverse] at heq
      have hoptions := quiet_next_options (he := he)
        (hx := (hpp (j + 1) hkN).1) (hd := hd) (hw := hepk')
        (hy := hq.2.2.1 (j + 1) hkN)
        (hqr := carry_bounded q N hq.2.2.1 (N - 1 - (j + 1)) (by omega))
        (hlo := htq.1) (hhi := htq.2)
        (hout := by simpa only [Nat.add_zero] using heq)
      have hrs1 := overflow_balance r (N - 1) (j + 1) hr hrc
        (by omega) hkM
      rw [show j + 1 - 1 = j by omega,
        show N - 1 - (j + 1) + 1 = N - 1 - j by omega,
        hrq (j + 1) hkN] at hrs1
      obtain ⟨hrlo1,hrprev1,hrhi1,hrem1⟩ := hrs1
      have hsmall := after_ten_band (hp := htenBand)
        (hx := hr.2.2.1 (j + 1) hkM)
        (hz := carry_bounded r (N - 1) hr.2.2.1
          (N - 1 - 1 - (j + 1)) (by omega))
        (hlo := hrlo1) (hprev := hrprev1) (hhi := hrhi1) (hout := hrem1)
        (hy := by rcases hoptions.2 with h | h <;> omega)
      have hnext : p (j + 1) = 14 ∧ carry p (j + 1 + 1) = 1 ∧
          carry q (j + 1 + 1) = 0 ∧ carry q (N - 1 - (j + 1)) = 1 := by
        rcases hoptions.2 with h | h <;> omega
      rw [hoptions.1] at htail
      rw [show N - (j + 1) = (N - (j + 1 + 1)) + 1 by omega] at htail
      change Walk Phase.rise
        (nextColumns p N (j + 1 + 1) ::
          word (nextColumns p N) (j + 1 + 1 + 1) (N - (j + 1 + 1)))
        Phase.quiet at htail
      cases htail with
      | cons he2 _htail2 =>
          have hk2N : j + 1 + 1 < N := by omega
          have hk2M : j + 1 + 1 < N - 1 := by omega
          have hd2 : carry p (j + 1 + 1 + 1) =
              (p (j + 1 + 1) + 1) / 10 := by
            change (p (j + 1 + 1) + carry p (j + 1 + 1)) / 10 =
              (p (j + 1 + 1) + 1) / 10
            rw [hnext.2.1]
          have hep2 := source_emission p N (j + 1 + 1) hp hpc
            (by omega) hk2N hports
          rw [show j + 1 + 1 - 1 = j + 1 by omega,
            hnext.1,hnext.2.1] at hep2
          have htq2 := folded_carry_transition q N (j + 1 + 1)
            hk2N hq.2.2.2.1
          rw [hnext.2.2.1,
            show N - (j + 1 + 1) = N - 1 - (j + 1) by omega,
            hnext.2.2.2] at htq2
          have heq2 := next_column_no_overflow q N (j + 1 + 1)
            hk2N hq.2.2.2.1 hqc
          rw [hqp (j + 1 + 1) hk2N,hnext.2.2.1,
            show N - (j + 1 + 1) = N - 1 - (j + 1) by omega,
            hnext.2.2.2] at heq2
          have hlarge := rise_next_large (he := he2)
            (hx := (hpp (j + 1 + 1) hk2N).1) (hd := hd2) (hw := hep2)
            (hy := hq.2.2.1 (j + 1 + 1) hk2N)
            (hqr := carry_bounded q N hq.2.2.1
              (N - 1 - (j + 1 + 1)) (by omega))
            (hlo := by simpa only [Nat.add_zero] using htq2.1)
            (hhi := htq2.2)
            (hout := by simpa only [Nat.add_zero] using heq2)
          have hrs2 := overflow_balance r (N - 1) (j + 1 + 1)
            hr hrc (by omega) hk2M
          rw [show j + 1 + 1 - 1 = j + 1 by omega,
            show N - 1 - (j + 1 + 1) + 1 = N - 1 - (j + 1) by omega,
            hrq (j + 1 + 1) hk2N] at hrs2
          obtain ⟨hrlo2,hrprev2,hrhi2,hrem2⟩ := hrs2
          have hbound := small_band_output_bound (hp := hsmall.2)
            (hx := hr.2.2.1 (j + 1 + 1) hk2M)
            (hz := carry_bounded r (N - 1) hr.2.2.1
              (N - 1 - 1 - (j + 1 + 1)) (by omega))
            (hlo := hrlo2) (hprev := hrprev2) (hhi := hrhi2) (hout := hrem2)
          omega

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

/-- A genuine A0 first-hit candidate retains exactly the same four
canonical predecessors and whole source word, but its earliest low
carry rise can only be12/5 or14/9. The10/0 alternative contradicts
two subsequent actual columns. Neither remaining branch is excluded. -/
theorem actual_A0_onset_twelve_or_fourteen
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
      NineHoldingIsland (columnSum f (L - 1)) (columnSum g (L - 1))
        (columnSum h (L - 2)) (L - 1) (m + 5) i j ∧
      ((columnSum g (L - 1) j = 12 ∧ columnSum f (L - 1) j = 5) ∨
        (columnSum g (L - 1) j = 14 ∧ columnSum f (L - 1) j = 9)) ∧
      f i = 4 ∧ f (L - 1 - 1 - i) = 5 ∧
      (∀ a, a < i → f a = f (L - 1 - 1 - a)) ∧
      (∀ a, a < L →
        nextColumns (columnSum e L) L a = columnSum d L a) ∧
      (∀ a, a < L →
        nextColumns (columnSum f (L - 1)) (L - 1) a = columnSum e L a) ∧
      (∀ a, a < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) a =
          columnSum f (L - 1) a) ∧
      (∀ a, a < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) a =
          columnSum g (L - 1) a) ∧
      2 * m + 14 ≤ L := by

  obtain ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,
      hshortE,hIsland,hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩ :=
    actual_A0_alternating_first_rise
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
  have hIsland' : NineHoldingIsland p q r N (m + 5) i j := by
    change NineHoldingIsland p q (columnSum h (N - 1)) N (m + 5) i j
    rw [hNM]
    exact hIsland
  have hi2 : 2 ≤ i := by
    have hki := hIsland'.1.1
    omega
  have hnot := nine_holding_onset_ten_impossible p q r N (m + 5) i j
    hpA hqA hrA hcf hcg hrc hgf hrq hshort hpHead hi2 hIsland'
  have hpeak := hIsland'.2.2.2.2.2.1
  have hremaining :
      (q j = 12 ∧ p j = 5) ∨ (q j = 14 ∧ p j = 9) := by
    rcases hpeak with hten | htwelve | hfourteen
    · exact False.elim (hnot hten.1)
    · exact Or.inl htwelve
    · exact Or.inr hfourteen
  exact ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,hshortE,
    hIsland,hremaining,hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩

#print axioms nine_holding_quiet_before_rise
#print axioms nine_holding_onset_ten_impossible
#print axioms actual_A0_onset_twelve_or_fourteen

end Actual196AZeroOnsetTenExclusion
