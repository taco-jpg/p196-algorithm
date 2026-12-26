import P196.Actual196AZeroFirstOddNine

/-!
# Alternating fourth-predecessor ports before the first carry rise

The same actual fourth predecessor is followed from the first
coefficient-nine defect to the earliest low-carry rise. Its normalized
coefficients alternate4 and5 on the entire intervening interval.
The previously possible onset17 is excluded; onset14 requires even
distance and equal shifted fourth-predecessor ports.

The selection of an earliest index reuses the finite-minimum argument
from Actual196AZeroInterior. No local digit realization is substituted
for a canonical orbit witness. All source remains strict pending.
-/

namespace Actual196AZeroAlternatingRise

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

/-- The carry-normalized fourth-predecessor coefficient is4 or5
according to the actual distance from the first odd coefficient. -/
def AlternatingPort (s v a b : Nat) : Prop :=
  (v = 4 + s % 2 ∧ a = 0 ∧ b = 0) ∨
  (v = 13 + s % 2 ∧ a = 1 ∧ b = 1)

private theorem alternating_normalized (s v a b : Nat)
    (h : AlternatingPort s v a b) :
    v - 9 * a = 4 + s % 2 ∧ a = b := by
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  rcases h with h | h <;> omega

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

private theorem alternating_step
    (s v a b x c d z : Nat)
    (hp : AlternatingPort s v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : 9 + 10 * (c + b) = x + v + a + d) :
    AlternatingPort (s + 1) x c d := by
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  have hs' := Nat.mod_lt (s + 1) (by decide : 0 < 2)
  have ha : a ≤ 1 := by
    rcases hp with h | h <;> omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 1 := by omega
  have hcs : c = 0 ∨ c = 1 := by omega
  have hds : d = 0 ∨ d = 1 := by omega
  have hss : s % 2 = 0 ∨ s % 2 = 1 := by omega
  have hparity : (s % 2 = 0 ∧ (s + 1) % 2 = 1) ∨
      (s % 2 = 1 ∧ (s + 1) % 2 = 0) := by
    rcases hss with h | h
    · exact Or.inl ⟨h,by simp [Nat.add_mod,h]⟩
    · exact Or.inr ⟨h,by simp [Nat.add_mod,h]⟩
  simp only [AlternatingPort] at hp ⊢
  rcases hparity with hparity | hparity <;>
    rcases hp with h | h <;>
    rcases hcs with hcs | hcs <;>
    rcases hds with hds | hds <;> omega

private theorem onset_bound
    (s v a b x c d z y : Nat)
    (hp : AlternatingPort s v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : y + 10 * (c + b) = x + v + a + d) :
    y ≤ 15 := by
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  simp only [AlternatingPort] at hp
  omega

private theorem fourteen_onset
    (s v a b x c d z : Nat)
    (hp : AlternatingPort s v a b) (hx : x ≤ 18) (hz : z ≤ 1)
    (hlo : c = (x + a) / 10) (hprev : b = (v + d) / 10)
    (hhi : d = (x + z) / 10)
    (hout : 14 + 10 * (c + b) = x + v + a + d)
    (hnot : ¬ (x = 9 ∧ c = 0 ∧ d = 1)) :
    s % 2 = 1 ∧
      ((x = 9 ∧ c = 0 ∧ d = 0) ∨ (x = 18 ∧ c = 1 ∧ d = 1)) := by
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  have ha : a ≤ 1 := by
    rcases hp with h | h <;> omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 1 := by omega
  have hcs : c = 0 ∨ c = 1 := by omega
  have hds : d = 0 ∨ d = 1 := by omega
  have hss : s % 2 = 0 ∨ s % 2 = 1 := by omega
  simp only [AlternatingPort] at hp
  rcases hss with hss | hss <;>
    rcases hp with h | h <;>
    rcases hcs with hcs | hcs <;>
    rcases hds with hds | hds <;> omega

private theorem zero_carry_holding
    (p q : Nat → Nat) (N k : Nat)
    (hq : Admissible N q) (hc : carry q N = 0)
    (hout : ∀ j, j < N → nextColumns q N j = p j)
    (hk : k < N) (hl : carry q k = 0)
    (hl' : carry q (k + 1) = 0) (hh : carry q (N - k) = 1) :
    q k = 9 ∧ p k = 9 ∧ carry q (N - 1 - k) = 1 := by
  have ht := folded_carry_transition q N k hk hq.2.2.2.1
  have he := next_column_no_overflow q N k hk hq.2.2.2.1 hc
  have hb := carry_bounded q N hq.2.2.1 (N - 1 - k) (by omega)
  rw [hl,hl',hh] at ht he
  rw [hout k hk] at he
  omega

private theorem holding_run
    (p q r : Nat → Nat) (N i j : Nat)
    (hq : Admissible N q) (hr : Admissible (N - 1) r)
    (hqc : carry q N = 0) (hrc : carry r (N - 1) = 1)
    (hqp : ∀ k, k < N → nextColumns q N k = p k)
    (hrq : ∀ k, k < N → nextColumns r (N - 1) k = q k)
    (_hi0 : 0 < i) (_hij : i < j) (hj : j < N - 1)
    (hzero : ∀ n, n ≤ j → carry q n = 0)
    (hhigh : carry q (N - 1 - i) = 1)
    (hstart : (r i = 4 ∧ carry r (i + 1) = 0 ∧
        carry r (N - 1 - i) = 0) ∨
      (r i = 13 ∧ carry r (i + 1) = 1 ∧
        carry r (N - 1 - i) = 1)) :
    ∀ s, i + s < j →
      carry q (N - 1 - (i + s)) = 1 ∧
      AlternatingPort s (r (i + s)) (carry r (i + s + 1))
        (carry r (N - 1 - (i + s))) ∧
      (0 < s → q (i + s) = 9 ∧ p (i + s) = 9) := by
  intro s
  induction s with
  | zero =>
      intro _hs
      refine ⟨by simpa only [Nat.add_zero] using hhigh,?_,?_⟩
      · simpa only [AlternatingPort,Nat.zero_mod,Nat.add_zero] using hstart
      · intro hs
        omega
  | succ s ih =>
      intro hs
      obtain ⟨hprevq,hprevr,_hprevvalues⟩ := ih (by omega)
      have hkN : i + (s + 1) < N := by omega
      have hkM : i + (s + 1) < N - 1 := by omega
      have houter : carry q (N - (i + (s + 1))) = 1 := by
        rw [show N - (i + (s + 1)) = N - 1 - (i + s) by omega]
        exact hprevq
      have hv := zero_carry_holding p q N (i + (s + 1)) hq hqc hqp
        hkN (hzero _ (by omega)) (hzero _ (by omega)) houter
      have hrs := overflow_balance r (N - 1) (i + (s + 1))
        hr hrc (by omega) hkM
      rw [show i + (s + 1) - 1 = i + s by omega,
        show i + (s + 1) = i + s + 1 by omega,
        show N - 1 - (i + s + 1) + 1 = N - 1 - (i + s) by omega,
        hrq (i + s + 1) (by omega)] at hrs
      have hqvalue : q (i + s + 1) = 9 := by
        simpa only [Nat.add_assoc] using hv.1
      rw [hqvalue] at hrs
      rcases hrs with ⟨hlo,hprevious,hhi,hem⟩
      refine ⟨hv.2.2,?_,fun _ => ⟨hv.1,hv.2.1⟩⟩
      exact alternating_step (hp := hprevr)
        (hx := hr.2.2.1 (i + (s + 1)) hkM)
        (hz := carry_bounded r (N - 1) hr.2.2.1
          (N - 1 - 1 - (i + (s + 1))) (by omega))
        (hlo := hlo) (hprev := hprevious) (hhi := hhi) (hout := hem)

-- This finite-minimum proof is reused from Actual196AZeroInterior.
private theorem first_in_range (P : Nat → Prop) :
    ∀ N, (∃ i, i < N ∧ P i) →
      ∃ i, i < N ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  intro N
  induction N with
  | zero =>
      rintro ⟨i,hi,_hP⟩
      omega
  | succ N ih =>
      intro h
      by_cases hearly : ∃ i, i < N ∧ P i
      · obtain ⟨i,hi,hP,hfirst⟩ := ih hearly
        exact ⟨i,by omega,hP,hfirst⟩
      · obtain ⟨i,hi,hP⟩ := h
        have hiN : i = N := by
          by_cases hi' : i < N
          · exact False.elim (hearly ⟨i,hi',hP⟩)
          · omega
        refine ⟨i,hi,hP,?_⟩
        intro j hj hPj
        exact hearly ⟨j,by omega,hPj⟩

/-- The fourth-predecessor ports and the earliest low-carry rise are
indexed in the same rows as the original actual carry island. -/
def NineHoldingIsland (p q r : Nat → Nat) (N k i j : Nat) : Prop :=
  Actual196AZeroInterior.CarryIsland p q N k i j ∧
  p i = 9 ∧ q i = 4 ∧
  (∀ n, n ≤ j → carry q n = 0) ∧
  (∀ s, i + s < j →
    carry q (N - 1 - (i + s)) = 1 ∧
    AlternatingPort s (r (i + s)) (carry r (i + s + 1))
      (carry r (N - 1 - (i + s))) ∧
    r (i + s) - 9 * carry r (i + s + 1) = 4 + s % 2 ∧
    (0 < s → q (i + s) = 9 ∧ p (i + s) = 9)) ∧
  ((q j = 10 ∧ p j = 0) ∨ (q j = 12 ∧ p j = 5) ∨
    (q j = 14 ∧ p j = 9)) ∧
  (q j = 14 →
    (j - i) % 2 = 0 ∧
    ((r j = 9 ∧ carry r (j + 1) = 0 ∧ carry r (N - 1 - j) = 0) ∨
      (r j = 18 ∧ carry r (j + 1) = 1 ∧ carry r (N - 1 - j) = 1)))

private theorem refine_nine_island
    (p q r : Nat → Nat) (N k i oldj : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ a, a < N → nextColumns q N a = p a)
    (hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi0 : 0 < i)
    (hIsland : Actual196AZeroInterior.CarryIsland p q N k i oldj)
    (hnine : p i = 9) (hfour : q i = 4) :
    ∃ j, NineHoldingIsland p q r N k i j := by
  rcases hIsland with ⟨hki,holdlow,holdhigh,_hentry,_holdpeak,hbefore,hports,
    hql,hqh,_holdzero,holdone⟩
  have hex : ∃ b, b < oldj + 2 ∧ carry q b = 1 :=
    ⟨oldj + 1,by omega,holdone⟩
  obtain ⟨b,hb,hb1,hfirst⟩ :=
    first_in_range (fun b => carry q b = 1) (oldj + 2) hex
  have hib : i + 1 < b := by
    by_cases hbi : b ≤ i
    · have hz := (hports b hbi).1
      omega
    · by_cases hbi1 : b = i + 1
      · rw [hbi1,hql] at hb1
        omega
      · omega
  let j := b - 1
  have hjlow : i + 1 ≤ j := by dsimp only [j]; omega
  have hjold : j ≤ oldj := by dsimp only [j]; omega
  have hjhigh : j < N - 1 - i := by omega
  have hjM : j < N - 1 := by omega
  have hjN : j < N := by omega
  have hjnext : j + 1 = b := by dsimp only [j]; omega
  have hzero : ∀ n, n ≤ j → carry q n = 0 := by
    intro n hn
    have hnot := hfirst n (by dsimp only [j] at hn; omega)
    have hbound := carry_bounded q N hq.2.2.1 n (by omega)
    omega
  have hjone : carry q (j + 1) = 1 := by rw [hjnext]; exact hb1
  have hstart := Actual196AZeroFirstOddNine.first_nine_fourth_port
    p q r N i hp hq hr hpc hqc hrc hqp hrq hshort hhead hi0 (by omega)
    hbefore hports hnine hfour
  have hrun := holding_run p q r N i j hq hr hqc hrc hqp hrq
    hi0 (by omega) hjM hzero hqh hstart
  have hlast := hrun (j - 1 - i) (by omega)
  rw [show i + (j - 1 - i) = j - 1 by omega,
    show j - 1 + 1 = j by omega,
    show N - 1 - (j - 1) = N - 1 - j + 1 by omega] at hlast
  have houter : carry q (N - j) = 1 := by
    rw [show N - j = N - 1 - j + 1 by omega]
    exact hlast.1
  have ht := folded_carry_transition q N j hjN hq.2.2.2.1
  have he := next_column_no_overflow q N j hjN hq.2.2.2.1 hqc
  rw [hzero j (Nat.le_refl j),hjone,houter] at ht he
  rw [hqp j hjN] at he
  have hqbound := hq.2.2.1 j hjN
  have hreverse := carry_bounded q N hq.2.2.1 (N - 1 - j) (by omega)
  have hpvalue := (overflow_short_blocks_source_ports p N hp hpc hshort j hjN).1
  have hpeak4 :
      (q j = 10 ∧ p j = 0) ∨ (q j = 12 ∧ p j = 5) ∨
      (q j = 14 ∧ p j = 9) ∨ (q j = 17 ∧ p j = 14) := by
    omega
  have hrs := overflow_balance r (N - 1) j hr hrc (by omega) hjM
  rw [hrq j hjN] at hrs
  rcases hrs with ⟨hrlo,hrprev,hrhi,hrem⟩
  have hsmall := onset_bound (hp := hlast.2.1)
    (hx := hr.2.2.1 j hjM)
    (hz := carry_bounded r (N - 1) hr.2.2.1
      (N - 1 - 1 - j) (by omega))
    (hlo := hrlo) (hprev := hrprev) (hhi := hrhi) (hout := hrem)
  have hpeak :
      (q j = 10 ∧ p j = 0) ∨ (q j = 12 ∧ p j = 5) ∨
      (q j = 14 ∧ p j = 9) := by omega
  have h14 : q j = 14 →
      (j - i) % 2 = 0 ∧
      ((r j = 9 ∧ carry r (j + 1) = 0 ∧ carry r (N - 1 - j) = 0) ∨
        (r j = 18 ∧ carry r (j + 1) = 1 ∧ carry r (N - 1 - j) = 1)) := by
    intro hy
    have hqrev : carry q (N - 1 - j) = 1 := by omega
    have hnot : ¬ (r j = 9 ∧ carry r (j + 1) = 0 ∧
        carry r (N - 1 - j) = 1) := by
      rintro ⟨hn,hl,hh⟩
      have hwidth : N - 1 + 1 = N := by omega
      have hq' : Admissible (N - 1 + 1) q := by
        simpa only [hwidth] using hq
      have hrq' : ∀ a, a < N - 1 + 1 →
          nextColumns r (N - 1) a = q a := by
        intro a ha
        exact hrq a (by omega)
      exact Actual196OverflowSkewNine.skew_nine_impossible r q (N - 1)
        j hr hq' hrc hrq' hjM hn hl hh hjone hqrev
    have hem14 : 14 + 10 * (carry r (j + 1) +
        carry r (N - 1 - j + 1)) =
        r j + r (j - 1) + carry r j + carry r (N - 1 - j) := by
      simpa only [hy] using hrem
    have hv := fourteen_onset (hp := hlast.2.1)
      (hx := hr.2.2.1 j hjM)
      (hz := carry_bounded r (N - 1) hr.2.2.1
        (N - 1 - 1 - j) (by omega))
      (hlo := hrlo) (hprev := hrprev) (hhi := hrhi)
      (hout := hem14) (hnot := hnot)
    refine ⟨?_,hv.2⟩
    have hshift : j - i = (j - 1 - i) + 1 := by omega
    rw [hshift]
    omega
  have hnewIsland : Actual196AZeroInterior.CarryIsland p q N k i j :=
    ⟨hki,hjlow,hjhigh,Or.inr ⟨hnine,hfour⟩,hpeak4,hbefore,hports,
      hql,hqh,hzero j (Nat.le_refl j),hjone⟩
  refine ⟨j,hnewIsland,hnine,hfour,hzero,?_,hpeak,h14⟩
  intro s hs
  obtain ⟨hqh',hrp,hv⟩ := hrun s hs
  exact ⟨hqh',hrp,(alternating_normalized _ _ _ _ hrp).1,hv⟩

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

/-- Every surviving actual A0 first-hit candidate has an earliest
carry rise in the same third predecessor. Before that rise the fourth
predecessor has normalized coefficients4,5,4,5,... with equal shifted
ports. The onset17 is impossible; onset14 has even distance and the
displayed equal fourth-predecessor ports. Cases10,12,14 remain open.

All four canonical witnesses, ordinary times, complete source word,
and actual computed row equalities are retained. -/
theorem actual_A0_alternating_first_rise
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
  obtain ⟨e,f,g,h,i,oldj,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,
      hshortE,hIsland,hnine,hfour,hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩ :=
    Actual196AZeroFirstOddNine.actual_A0_first_odd_nine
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
  change Actual196AZeroInterior.CarryIsland p q N (m + 5) i oldj at hIsland
  have hi0 : 0 < i := by
    have hki := hIsland.1
    omega
  obtain ⟨j,hnew⟩ := refine_nine_island p q r N (m + 5) i oldj
    hpA hqA hrA hcf hcg hrc hgf hrq hshort hpHead hi0 hIsland hnine hfour
  have hnew' : NineHoldingIsland (columnSum f (L - 1))
      (columnSum g (L - 1)) (columnSum h (L - 2))
      (L - 1) (m + 5) i j := by
    change NineHoldingIsland p q (columnSum h (L - 2)) N (m + 5) i j
    rw [← hNM]
    exact hnew
  exact ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,hshortE,
    hnew',hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩

#print axioms actual_A0_alternating_first_rise

end Actual196AZeroAlternatingRise
