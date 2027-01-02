import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
The original k=4 incoming-second 10/11 sub-obligation.
This file first derives the exact SAME t-5 predecessor and t-4/t-3 ports.
The nongrowing 5/5 predecessor and the two 10/2 versus 11/3 correlations
remain necessary conditions. No exclusion of either large-second mode,
the other four incoming-second modes, or the full first-hit frontier is
claimed. SOURCE_ONLY_UNCOMPILED; no native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingLargeSecond

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

/-- The exact selected original predecessor is retained before its new
large-second consequences. All ordinary/reflected cuts are actual carries. -/
structure LargeSecondHistoryAt
    (t L W : Nat) (e g h : Nat → Nat) (U : Nat) : Prop where
  original :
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
  numeric_edge : step (orbit 196 (t - 5)) = orbit 196 (t - 4)
  same_digits : SameIncomingDigits h g U W
  room : 2 ≤ U ∧ 2 ≤ W
  same_width : U = W
  previous_end : carry (columnSum h U) U = 0
  previous_outer : columnSum h U 0 = 5
  previous_second : columnSum h U 1 = 5
  previous_ordinary :
    carry (columnSum h U) 1 = 0 ∧ carry (columnSum h U) 2 = 0
  previous_reflected : carry (columnSum h U) (U - 1) = 0
  incoming_ordinary :
    carry (columnSum g W) 1 = 1 ∧ carry (columnSum g W) 2 = 1
  incoming_reflected : carry (columnSum g W) (W - 1) = 1
  correlated :
    (columnSum g W 1 = 10 ∧ carry (columnSum h U) (U - 2) = 0 ∧
      columnSum e L 1 = 2) ∨
    (columnSum g W 1 = 11 ∧ carry (columnSum h U) (U - 2) = 1 ∧
      columnSum e L 1 = 3)

private theorem incoming_large_second_ports
    (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hW : 2 ≤ W)
    (h0 : q 0 = 10) (hc : carry q W = 1)
    (hlarge : q 1 = 10 ∨ q 1 = 11) :
    carry q 1 = 1 ∧ carry q 2 = 1 ∧
      carry q (W - 1) = 1 ∧ nextColumns q W 1 + 8 = q 1 := by
  have low1 : carry q 1 = 1 := by
    change q 0 / 10 = 1
    rw [h0]
  have low2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [low1]
    omega
  have b2 := carry_bounded q W ha.2.2.1 (W - 2) (by omega)
  have high := (folded_carry_transition q W 1 (by omega) ha.2.2.2.1).2
  have ix : W - 1 - 1 = W - 2 := by omega
  rw [ix] at high
  have back : carry q (W - 1) = 1 := by omega
  have emit := RunAncestry.next_overflow_pos q W 1 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub] at emit
  rw [h0, low1, back] at emit
  exact ⟨low1, low2, back, by omega⟩

/-- The growing head9 predecessor cannot emit second10 or11: its reflected
outer digit is exactly0, so the second output is a single decimal digit. -/
private theorem growing_outer_nine_second_small
    (q : Nat → Nat) (U : Nat)
    (ha : Admissible U q) (hU : 2 ≤ U)
    (hc : carry q U = 1) (h0 : q 0 = 9)
    (hback : carry q (U - 1) = 1) :
    nextColumns q U 1 ≤ 9 := by
  have low1 : carry q 1 = 0 := by
    change q 0 / 10 = 0
    rw [h0]
  have emit := RunAncestry.next_overflow_pos q U 1 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub] at emit
  rw [h0, low1, hback] at emit
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at emit
  have digit : q 1 % 10 < 10 := Nat.mod_lt _ (by decide)
  omega

/-- Consume the already selected StrongFourFirstHit predecessor once.
The original record is first; no new actual row or inverse selector is chosen. -/
theorem actual_large_second_history
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (given : StrongFourFirstHit t L W d e g)
    (hlarge : columnSum g W 1 = 10 ∨ columnSum g W 1 = 11) :
    StrongFourFirstHit t L W d e g ∧
      ∃ (h : Nat → Nat) (U : Nat), LargeSecondHistoryAt t L W e g h U := by
  have gAdmissible := NormalizationBridge.canonical_admissible _ _ _ given.incoming
  obtain ⟨f, K, hf, lower, _⟩ := numeric196_width_bounds (t - 4)
  have sameW := (SevenColumnKernel.PalindromeBridge.canonical_unique hf given.incoming).1
  have roomW : 2 ≤ W := by omega
  have ports := incoming_large_second_ports (columnSum g W) W
    gAdmissible roomW given.incoming_outer given.incoming_carry hlarge
  have post : columnSum e L 1 + 8 = columnSum g W 1 := by
    have h := ports.2.2.2
    rw [given.incoming_columns 1 (by have := given.incoming_width; omega)] at h
    exact h
  obtain ⟨h, U, hh, width, columns, modes⟩ := given.previous
  have original :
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
          columnSum h U 1 = 11 ∨ columnSum h U 1 = 12))) :=
    ⟨hh, width, columns, modes⟩
  obtain ⟨a, J, ha, lowerH, _⟩ := numeric196_width_bounds (t - 5)
  have sameU := (SevenColumnKernel.PalindromeBridge.canonical_unique ha hh).1
  have roomU : 2 ≤ U := by omega
  have hAdmissible := NormalizationBridge.canonical_admissible _ _ _ hh
  have time : t - 5 + 1 = t - 4 := by omega
  have numeric : step (orbit 196 (t - 5)) = orbit 196 (t - 4) := by
    change orbit 196 (t - 5 + 1) = orbit 196 (t - 4)
    rw [time]
  have digits := canonical_step_digits
    (orbit 196 (t - 5)) (orbit 196 (t - 4)) U W h g
    hh given.incoming numeric
  rcases modes with ng | grow
  · rcases ng with ⟨hend, hhead, hback, hsecond⟩
    have same : U = W := by
      simpa only [nextWidth, hend, if_true] using width
    have low1 : carry (columnSum h U) 1 = 0 := by
      change columnSum h U 0 / 10 = 0
      rw [hhead]
    have low2 : carry (columnSum h U) 2 = 0 := by
      change (columnSum h U 1 + carry (columnSum h U) 1) / 10 = 0
      rw [low1]
      omega
    have inner := carry_bounded (columnSum h U) U hAdmissible.2.2.1
      (U - 2) (by omega)
    have emit := next_column_no_overflow (columnSum h U) U 1
      (by omega) hAdmissible.2.2.2.1 hend
    have ix : U - 1 - 1 = U - 2 := by omega
    simp only [Nat.reduceAdd, ix, hback, low1, low2,
      Nat.add_zero, Nat.mul_zero] at emit
    rw [columns 1 (by omega)] at emit
    have hfive : columnSum h U 1 = 5 := by omega
    have correlation :
        (columnSum g W 1 = 10 ∧ carry (columnSum h U) (U - 2) = 0 ∧
          columnSum e L 1 = 2) ∨
        (columnSum g W 1 = 11 ∧ carry (columnSum h U) (U - 2) = 1 ∧
          columnSum e L 1 = 3) := by
      rcases hlarge with ten | eleven
      · exact Or.inl ⟨ten, by omega, by omega⟩
      · exact Or.inr ⟨eleven, by omega, by omega⟩
    refine ⟨given, h, U, ?_⟩
    exact {
      original := original
      numeric_edge := numeric
      same_digits := digits
      room := ⟨roomU, roomW⟩
      same_width := same
      previous_end := hend
      previous_outer := hhead
      previous_second := hfive
      previous_ordinary := ⟨low1, low2⟩
      previous_reflected := hback
      incoming_ordinary := ⟨ports.1, ports.2.1⟩
      incoming_reflected := ports.2.2.1
      correlated := correlation
    }
  · rcases grow with ⟨hend, hhead, hback, _hsecond⟩
    have small := growing_outer_nine_second_small (columnSum h U) U
      hAdmissible roomU hend hhead hback
    rw [columns 1 (by omega)] at small
    omega

/-- Original G_K4 intake, with every original hypothesis and the complete
supplied endpoint retained. The four other incoming modes remain explicit.
The two large modes are refined, not excluded. -/
theorem refine_supplied_kfour_large_second
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (_hcan : Canonical (orbit 196 t) d L)
    (_hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (_hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (_hzero : carry (columnSum d L) L = 0)
    (_hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (_hg : Canonical (orbit 196 (t - 4)) g W)
    (_hcarry : carry (columnSum g W) W = 1)
    (_hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g) :
    IncomingEntryProfiledRun t L 4 W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h : Nat → Nat) (U : Nat), LargeSecondHistoryAt t L W e g h U) := by
  have given := hentry.strong.four rfl
  refine ⟨hentry, ?_⟩
  rcases given.incoming_second with zero | one | two | nine | ten | eleven
  · exact Or.inl (Or.inl zero)
  · exact Or.inl (Or.inr (Or.inl one))
  · exact Or.inl (Or.inr (Or.inr (Or.inl two)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr nine)))
  · exact Or.inr (actual_large_second_history
      t L W d e g ht given (Or.inl ten)).2
  · exact Or.inr (actual_large_second_history
      t L W d e g ht given (Or.inr eleven)).2


/-- The SAME three literal nongrowing rows and their common terminal row.
The six alternatives are correlated actual ports, not independent bits. -/
structure LargeSecondTerminalAt (q a b z : Nat → Nat) (L : Nat) : Prop where
  room : 2 ≤ L
  admissible : Admissible L q ∧ Admissible L a ∧ Admissible L b
  rows : a = nextColumns q L ∧ b = nextColumns a L ∧
    (∀ i, i < L → nextColumns b L i = z i)
  zero : carry q L = 0 ∧ carry a L = 0 ∧ carry b L = 0
  current_low : ∀ i, i < L → z i ≤ 9
  heads : q 0 = 1 ∧ a 0 = 2 ∧ b 0 = 4 ∧ z 0 = 9
  ordinary : carry q 1 = 0 ∧ carry q 2 = 0 ∧
    carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry b 1 = 0
  reflected : carry q (L - 1) = 0 ∧ carry a (L - 1) = 0 ∧
    carry b (L - 1) = 1
  equations :
    a 1 = 2 * q 1 + carry q (L - 2) ∧
    b 1 = 2 * a 1 + carry a (L - 2) ∧
    z 1 + 10 * (carry b 2 + 1) = 2 * b 1 + carry b (L - 2)
  from_two : q 1 = 2 →
    ((a 1 = 4 ∧ b 1 = 9 ∧ carry b 2 = 0 ∧
      carry b (L - 2) = 1 ∧ z 1 = 9) ∨
     (a 1 = 5 ∧ b 1 = 10 ∧ carry b 2 = 1 ∧
      z 1 = carry b (L - 2)) ∨
     (a 1 = 5 ∧ b 1 = 11 ∧ carry b 2 = 1 ∧
      z 1 = 2 + carry b (L - 2)))
  from_three : q 1 = 3 →
    ((a 1 = 6 ∧ b 1 = 12 ∧ carry b 2 = 1 ∧
      z 1 = 4 + carry b (L - 2)) ∨
     (a 1 = 6 ∧ b 1 = 13 ∧ carry b 2 = 1 ∧
      z 1 = 6 + carry b (L - 2)) ∨
     (a 1 = 7 ∧ b 1 = 14 ∧ carry b 2 = 1 ∧
      z 1 = 8 + carry b (L - 2)))

private theorem small_second_transfer
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 2 ≤ L) (hc : carry q L = 0)
    (h0 : q 0 ≤ 9) (h1 : q 1 ≤ 8) :
    carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0 ∧
      nextColumns q L 0 = 2 * q 0 ∧
      nextColumns q L 1 = 2 * q 1 + carry q (L - 2) := by
  have low1 : carry q 1 = 0 := by
    change q 0 / 10 = 0
    omega
  have low2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [low1]
    omega
  have inner := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have high := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ix : L - 1 - 1 = L - 2 := by omega
  rw [ix] at high
  have back : carry q (L - 1) = 0 := by omega
  have low0 : carry q 0 = 0 := rfl
  have outer := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hc
  simp only [Nat.zero_add, Nat.sub_zero, low0, low1, back, hc,
    Nat.add_zero, Nat.mul_zero] at outer
  have second := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd, ix, low1, low2, back,
    Nat.add_zero, Nat.mul_zero] at second
  exact ⟨low1, low2, back, outer, second⟩

private theorem actual_large_terminal_ports
    (t L W : Nat) (d e g : Nat → Nat)
    (given : StrongFourFirstHit t L W d e g)
    (hL : 2 ≤ L) (hpost : columnSum e L 1 = 2 ∨ columnSum e L 1 = 3) :
    LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L := by
  let q := columnSum e L
  let a := nextColumns q L
  let b := nextColumns a L
  let z := columnSum d L
  have qAdmissible : Admissible L q :=
    NormalizationBridge.canonical_admissible _ _ _ given.full.profiled.run.start
  have zeros := given.full.profiled.run.literal_carries t L 4 d e
  have qzero : carry q L = 0 := zeros.1
  have azero : carry a L = 0 := zeros.2.1 (by decide)
  have bzero : carry b L = 0 := zeros.2.2.1 (by decide)
  have aAdmissible : Admissible L a := by
    simpa only [nextWidth, qzero, if_true] using
      (NormalizationBridge.admissible_next q L qAdmissible)
  have bAdmissible : Admissible L b := by
    simpa only [nextWidth, azero, if_true] using
      (NormalizationBridge.admissible_next a L aAdmissible)
  have endMap : ∀ i, i < L → nextColumns b L i = z i := by
    intro i hi
    have h := given.full.profiled.run.final_columns i hi
    simpa only [Nat.reduceSub, OverflowCarryNormalization.iterPairs,
      nextWidth, qzero, azero, if_true] using h
  have endLow : ∀ i, i < L → z i ≤ 9 := by
    intro i hi
    have h := given.full.profiled.final_low i hi
    rw [given.full.profiled.run.final_columns i hi] at h
    exact h
  have qhead : q 0 = 1 := given.post_outer
  have qsecond : q 1 = 2 ∨ q 1 = 3 := hpost
  obtain ⟨qLow1, qLow2, qBack, aHeadEq, aSecondEq⟩ :=
    small_second_transfer q L qAdmissible hL qzero (by omega) (by omega)
  have qInner := carry_bounded q L qAdmissible.2.2.1 (L - 2) (by omega)
  have aHead : a 0 = 2 := by omega
  have aSecondBounds : 4 ≤ a 1 ∧ a 1 ≤ 7 := by omega
  obtain ⟨aLow1, aLow2, aBack, bHeadEq, bSecondEq⟩ :=
    small_second_transfer a L aAdmissible hL azero (by omega) (by omega)
  have aInner := carry_bounded a L aAdmissible.2.2.1 (L - 2) (by omega)
  have bHead : b 0 = 4 := by omega
  have bSecondBounds : 8 ≤ b 1 ∧ b 1 ≤ 15 := by omega
  have bLow1 : carry b 1 = 0 := by
    change b 0 / 10 = 0
    rw [bHead]
  have bLow2 : carry b 2 = b 1 / 10 := by
    change (b 1 + carry b 1) / 10 = b 1 / 10
    rw [bLow1, Nat.add_zero]
  have bInner := carry_bounded b L bAdmissible.2.2.1 (L - 2) (by omega)
  have bBackBound := carry_bounded b L bAdmissible.2.2.1 (L - 1) (by omega)
  have bHigh := (folded_carry_transition b L 1 (by omega) bAdmissible.2.2.2.1).2
  have ix : L - 1 - 1 = L - 2 := by omega
  rw [ix] at bHigh
  have second := next_column_no_overflow b L 1 (by omega) bAdmissible.2.2.2.1 bzero
  simp only [Nat.reduceAdd, ix, bLow1, Nat.add_zero] at second
  rw [endMap 1 (by omega)] at second
  have zSecond := endLow 1 (by omega)
  have bBack : carry b (L - 1) = 1 := by
    by_cases hz : carry b (L - 1) = 0
    · have bSmall : b 1 ≤ 9 := by omega
      have bLowZero : carry b 2 = 0 := by omega
      omega
    · omega
  have bLow0 : carry b 0 = 0 := rfl
  have outer := next_column_no_overflow b L 0 (by omega) bAdmissible.2.2.2.1 bzero
  simp only [Nat.zero_add, Nat.sub_zero, bLow0, bLow1, bBack, bzero,
    Nat.add_zero, Nat.mul_zero] at outer
  rw [endMap 0 (by omega), bHead] at outer
  have zHead : z 0 = 9 := by omega
  have balance : z 1 + 10 * (carry b 2 + 1) =
      2 * b 1 + carry b (L - 2) := by
    simpa only [bBack] using second
  refine {
    room := hL
    admissible := ⟨qAdmissible, aAdmissible, bAdmissible⟩
    rows := ⟨rfl, rfl, endMap⟩
    zero := ⟨qzero, azero, bzero⟩
    current_low := endLow
    heads := ⟨qhead, aHead, bHead, zHead⟩
    ordinary := ⟨qLow1, qLow2, aLow1, aLow2, bLow1⟩
    reflected := ⟨qBack, aBack, bBack⟩
    equations := ⟨aSecondEq, bSecondEq, balance⟩
    from_two := ?_
    from_three := ?_
  }
  · intro two
    by_cases hy : carry q (L - 2) = 0
    · have aFour : a 1 = 4 := by omega
      have bz : carry a (L - 2) = 1 := by omega
      have bNine : b 1 = 9 := by omega
      have bOrdinary : carry b 2 = 0 := by omega
      have bReflected : carry b (L - 2) = 1 := by omega
      exact Or.inl ⟨aFour, bNine, bOrdinary, bReflected, by omega⟩
    · have qReflected : carry q (L - 2) = 1 := by omega
      have aFive : a 1 = 5 := by omega
      by_cases hz : carry a (L - 2) = 0
      · have bTen : b 1 = 10 := by omega
        have bOrdinary : carry b 2 = 1 := by omega
        exact Or.inr (Or.inl ⟨aFive, bTen, bOrdinary, by omega⟩)
      · have aReflected : carry a (L - 2) = 1 := by omega
        have bEleven : b 1 = 11 := by omega
        have bOrdinary : carry b 2 = 1 := by omega
        exact Or.inr (Or.inr ⟨aFive, bEleven, bOrdinary, by omega⟩)
  · intro three
    by_cases hy : carry q (L - 2) = 0
    · have aSix : a 1 = 6 := by omega
      by_cases hz : carry a (L - 2) = 0
      · have bTwelve : b 1 = 12 := by omega
        have bOrdinary : carry b 2 = 1 := by omega
        exact Or.inl ⟨aSix, bTwelve, bOrdinary, by omega⟩
      · have aReflected : carry a (L - 2) = 1 := by omega
        have bThirteen : b 1 = 13 := by omega
        have bOrdinary : carry b 2 = 1 := by omega
        exact Or.inr (Or.inl ⟨aSix, bThirteen, bOrdinary, by omega⟩)
    · have qReflected : carry q (L - 2) = 1 := by omega
      have aSeven : a 1 = 7 := by omega
      have aReflected : carry a (L - 2) = 0 := by omega
      have bFourteen : b 1 = 14 := by omega
      have bOrdinary : carry b 2 = 1 := by omega
      exact Or.inr (Or.inr ⟨aSeven, bFourteen, bOrdinary, by omega⟩)

/-- The full original history, selected t-5 witness, and SAME terminal
ports are retained together. The current outer9 is a consequence, not
an extra caller premise; neither incoming large mode is excluded. -/
theorem actual_large_second_terminal_history
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (given : StrongFourFirstHit t L W d e g)
    (hlarge : columnSum g W 1 = 10 ∨ columnSum g W 1 = 11) :
    StrongFourFirstHit t L W d e g ∧
      ∃ (h : Nat → Nat) (U : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L := by
  obtain ⟨whole, h, U, history⟩ := actual_large_second_history
    t L W d e g ht given hlarge
  have room : 2 ≤ L := by
    have hw := history.room.2
    have width := given.incoming_width
    omega
  have post : columnSum e L 1 = 2 ∨ columnSum e L 1 = 3 := by
    rcases history.correlated with ten | eleven
    · exact Or.inl ten.2.2
    · exact Or.inr eleven.2.2
  exact ⟨whole, h, U, history, actual_large_terminal_ports t L W d e g given room post⟩

/-- Whole original G_K4 first, with its same selected records. All four
small incoming-second modes and all six large-mode terminal alternatives
remain. The outstanding exclusion is the compatibility of this full
actual history with the complete terminal guard and original first hit. -/
theorem refine_supplied_kfour_large_terminal
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (_hcan : Canonical (orbit 196 t) d L)
    (_hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (_hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (_hzero : carry (columnSum d L) L = 0)
    (_hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (_hg : Canonical (orbit 196 (t - 4)) g W)
    (_hcarry : carry (columnSum g W) W = 1)
    (_hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g) :
    IncomingEntryProfiledRun t L 4 W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h : Nat → Nat) (U : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L) := by
  have given := hentry.strong.four rfl
  refine ⟨hentry, ?_⟩
  rcases given.incoming_second with zero | one | two | nine | ten | eleven
  · exact Or.inl (Or.inl zero)
  · exact Or.inl (Or.inr (Or.inl one))
  · exact Or.inl (Or.inr (Or.inr (Or.inl two)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr nine)))
  · exact Or.inr (actual_large_second_terminal_history
      t L W d e g ht given (Or.inl ten)).2
  · exact Or.inr (actual_large_second_terminal_history
      t L W d e g ht given (Or.inr eleven)).2

#print axioms LargeSecondTerminalAt
#print axioms actual_large_second_terminal_history
#print axioms refine_supplied_kfour_large_terminal

#print axioms LargeSecondHistoryAt
#print axioms actual_large_second_history
#print axioms refine_supplied_kfour_large_second

end Direct196Nongrowth.KFourIncomingLargeSecond
