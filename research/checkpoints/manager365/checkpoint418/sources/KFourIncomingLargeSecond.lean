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


/-- Exact third-cell bounds from the same predecessor and the same full
terminal map. The coefficient9 alternatives remain in the conclusions. -/
structure LargeSecondThirdAt
    (L W U : Nat) (d e g h : Nat → Nat) : Prop where
  room : 3 ≤ U ∧ 3 ≤ W ∧ 3 ≤ L
  previous_quotients :
    carry (columnSum h U) 3 = columnSum h U 2 / 10 ∧
    carry (columnSum h U) (U - 2) =
      (columnSum h U 2 + carry (columnSum h U) (U - 3)) / 10
  previous_emission :
    columnSum g W 2 +
      10 * (carry (columnSum h U) 3 + carry (columnSum h U) (U - 2)) =
      2 * columnSum h U 2 + carry (columnSum h U) (U - 3)
  incoming_reflected :
    carry (columnSum g W) (W - 2) =
      (columnSum g W 2 + carry (columnSum g W) (W - 3)) / 10
  post_emission :
    columnSum e L 2 =
      (columnSum g W 2 + 1) % 10 +
      (columnSum g W 1 + carry (columnSum g W) (W - 2)) % 10
  incoming_bound :
    columnSum g W 2 + carry (columnSum h U) (U - 2) ≤ 18
  post_bound : columnSum e L 2 ≤ 10
  from_ten : columnSum g W 1 = 10 →
    columnSum e L 2 = 4 ∨ columnSum e L 2 = 7 ∨
    columnSum e L 2 = 8 ∨ columnSum e L 2 = 9 ∨ columnSum e L 2 = 10
  from_eleven : columnSum g W 1 = 11 →
    (1 ≤ columnSum e L 2 ∧ columnSum e L 2 ≤ 8) ∨ columnSum e L 2 = 10
  ten_ten : columnSum g W 1 = 10 → columnSum e L 2 = 10 →
    columnSum d L 1 = 0 ∧ 1 ≤ columnSum d L 2 ∧ columnSum d L 2 ≤ 8
  ten_nine : columnSum g W 1 = 10 → columnSum e L 2 = 9 →
    (columnSum d L 1 = 2 ∧ columnSum d L 2 = 9) ∨
    (columnSum d L 1 = 3 ∧ columnSum d L 2 = 0)
  eleven_ten : columnSum g W 1 = 11 → columnSum e L 2 = 10 →
    columnSum d L 1 = 8 ∧ 1 ≤ columnSum d L 2 ∧ columnSum d L 2 ≤ 8

private theorem third_cell_equations
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 3 ≤ L) (hc : carry q L = 0) :
    carry q 3 = (q 2 + carry q 2) / 10 ∧
    carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 ∧
    nextColumns q L 2 + 10 * (carry q 3 + carry q (L - 2)) =
      2 * q 2 + carry q 2 + carry q (L - 3) := by
  have ix : L - 1 - 2 = L - 3 := by omega
  have high := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [ix] at high
  have emit := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd, ix] at emit
  exact ⟨rfl, high, emit⟩

/-- No predecessor is selected here: the input h,U is the retained witness
from actual_large_second_terminal_history. The same index2 maps exclude
specific scalar continuations but leave both incoming-second modes open. -/
theorem actual_large_second_third
    (t L W U : Nat) (d e g h : Nat → Nat)
    (ht : 110 ≤ t) (given : StrongFourFirstHit t L W d e g)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L) :
    LargeSecondHistoryAt t L W e g h U ∧
    LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L ∧ LargeSecondThirdAt L W U d e g h := by
  let p := columnSum h U
  let x := columnSum g W
  let q := columnSum e L
  let a := nextColumns q L
  let b := nextColumns a L
  let z := columnSum d L
  obtain ⟨f, J, hf, lower, _⟩ := numeric196_width_bounds (t - 5)
  have sameU := (SevenColumnKernel.PalindromeBridge.canonical_unique
    hf history.original.1).1
  have roomU : 3 ≤ U := by omega
  have roomW : 3 ≤ W := by have same := history.same_width; omega
  have roomL : 3 ≤ L := by have width := given.incoming_width; omega
  have pAdmissible : Admissible U p :=
    NormalizationBridge.canonical_admissible _ _ _ history.original.1
  have xAdmissible : Admissible W x :=
    NormalizationBridge.canonical_admissible _ _ _ given.incoming
  have pBound := pAdmissible.2.2.1 2 (by omega)
  have pNextBit := carry_bounded p U pAdmissible.2.2.1 (U - 3) (by omega)
  have pCurrentBit := carry_bounded p U pAdmissible.2.2.1 (U - 2) (by omega)
  obtain ⟨pOrdinary, pReflected, pEmission⟩ :=
    third_cell_equations p U pAdmissible roomU history.previous_end
  have pLow : carry p 2 = 0 := history.previous_ordinary.2
  simp only [pLow, Nat.add_zero] at pOrdinary pEmission
  rw [history.original.2.2.1 2 (by omega)] at pEmission
  have incomingBound : x 2 + carry p (U - 2) ≤ 18 := by omega
  have xNextBit := carry_bounded x W xAdmissible.2.2.1 (W - 3) (by omega)
  have xCurrentBit := carry_bounded x W xAdmissible.2.2.1 (W - 2) (by omega)
  have xReflected := (folded_carry_transition x W 2 (by omega) xAdmissible.2.2.2.1).2
  have ixW : W - 1 - 2 = W - 3 := by omega
  rw [ixW] at xReflected
  have xLow : carry x 2 = 1 := history.incoming_ordinary.2
  have postEmission := RunAncestry.next_overflow_pos x W 2 xAdmissible
    given.incoming_carry (by decide) (by omega)
  simp only [Nat.reduceSub, xLow] at postEmission
  rw [given.incoming_columns 2 (by omega)] at postEmission
  have secondRelation : x 1 = 10 + carry p (U - 2) := by
    rcases history.correlated with ten | eleven <;> omega
  have postBound : q 2 ≤ 10 := by omega
  have elevenPositive : x 1 = 11 → 1 ≤ q 2 := by
    intro eleven
    omega
  have qAdmissible : Admissible L q := terminal.admissible.1
  have aAdmissible : Admissible L a := terminal.admissible.2.1
  have bAdmissible : Admissible L b := terminal.admissible.2.2
  have qLow : carry q 2 = 0 := terminal.ordinary.2.1
  have aLow : carry a 2 = 0 := terminal.ordinary.2.2.2.1
  have qCurrentBit := carry_bounded q L qAdmissible.2.2.1 (L - 2) (by omega)
  have aCurrentBit := carry_bounded a L aAdmissible.2.2.1 (L - 2) (by omega)
  have bCurrentBit := carry_bounded b L bAdmissible.2.2.1 (L - 2) (by omega)
  have qNextBit := carry_bounded q L qAdmissible.2.2.1 (L - 3) (by omega)
  have aNextBit := carry_bounded a L aAdmissible.2.2.1 (L - 3) (by omega)
  have bNextBit := carry_bounded b L bAdmissible.2.2.1 (L - 3) (by omega)
  have aBound := aAdmissible.2.2.1 2 (by omega)
  have bBound := bAdmissible.2.2.1 2 (by omega)
  obtain ⟨qOrdinary, qReflected, qEmission⟩ :=
    third_cell_equations q L qAdmissible roomL terminal.zero.1
  obtain ⟨aOrdinary, aReflected, aEmission⟩ :=
    third_cell_equations a L aAdmissible roomL terminal.zero.2.1
  obtain ⟨bOrdinary, bReflected, bEmission⟩ :=
    third_cell_equations b L bAdmissible roomL terminal.zero.2.2
  simp only [qLow, Nat.add_zero] at qOrdinary qEmission
  simp only [aLow, Nat.add_zero] at aOrdinary aEmission
  rw [terminal.rows.2.2 2 (by omega)] at bEmission
  have zLow : z 2 ≤ 9 := terminal.current_low 2 (by omega)
  have firstEquation : a 1 = 2 * q 1 + carry q (L - 2) := terminal.equations.1
  have secondEquation : b 1 = 2 * a 1 + carry a (L - 2) := terminal.equations.2.1
  have finalEquation : z 1 + 10 * (carry b 2 + 1) =
      2 * b 1 + carry b (L - 2) := terminal.equations.2.2
  have postTwo : x 1 = 10 → q 1 = 2 := by
    intro ten
    rcases history.correlated with pair | pair <;> omega
  have postThree : x 1 = 11 → q 1 = 3 := by
    intro eleven
    rcases history.correlated with pair | pair <;> omega
  refine ⟨history, terminal, {
    room := ⟨roomU, roomW, roomL⟩
    previous_quotients := ⟨pOrdinary, pReflected⟩
    previous_emission := pEmission
    incoming_reflected := xReflected
    post_emission := postEmission
    incoming_bound := incomingBound
    post_bound := postBound
    from_ten := ?_
    from_eleven := ?_
    ten_ten := ?_
    ten_nine := ?_
    eleven_ten := ?_
  }⟩
  · intro ten
    have two := postTwo ten
    rcases terminal.from_two two with first | second | third
    · have qSmallModes : q 2 = 4 ∨ q 2 = 7 ∨ q 2 = 8 := by
        rcases first with ⟨aFour, bNine, bOrdinaryIn, bReflectedIn, zNine⟩
        omega
      rcases qSmallModes with four | seven | eight
      · exact Or.inl four
      · exact Or.inr (Or.inl seven)
      · exact Or.inr (Or.inr (Or.inl eight))
    · rcases second with ⟨aFive, bTen, bOrdinaryIn, zBit⟩
      have qTen : q 2 = 10 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr qTen)))
    · rcases third with ⟨aFive, bEleven, bOrdinaryIn, zBit⟩
      have qNine : q 2 = 9 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl qNine)))
  · intro eleven
    have three := postThree eleven
    have positive := elevenPositive eleven
    rcases terminal.from_three three with first | second | third
    · rcases first with ⟨aSix, bTwelve, bOrdinaryIn, zBit⟩
      have small : q 2 ≤ 3 := by omega
      exact Or.inl ⟨positive, by omega⟩
    · rcases second with ⟨aSix, bThirteen, bOrdinaryIn, zBit⟩
      exact Or.inl ⟨positive, by omega⟩
    · rcases third with ⟨aSeven, bFourteen, bOrdinaryIn, zBit⟩
      exact Or.inr (by omega)
  · intro ten qTen
    have two := postTwo ten
    rcases terminal.from_two two with first | second | third
    · rcases first with ⟨aFour, bNine, bOrdinaryIn, bReflectedIn, zNine⟩
      omega
    · rcases second with ⟨aFive, bTen, bOrdinaryIn, zBit⟩
      exact ⟨by omega, by omega, by omega⟩
    · rcases third with ⟨aFive, bEleven, bOrdinaryIn, zBit⟩
      omega
  · intro ten qNine
    have two := postTwo ten
    rcases terminal.from_two two with first | second | third
    · rcases first with ⟨aFour, bNine, bOrdinaryIn, bReflectedIn, zNine⟩
      omega
    · rcases second with ⟨aFive, bTen, bOrdinaryIn, zBit⟩
      omega
    · rcases third with ⟨aFive, bEleven, bOrdinaryIn, zBit⟩
      by_cases hz : carry b (L - 2) = 0
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · intro eleven qTen
    have three := postThree eleven
    rcases terminal.from_three three with first | second | third
    · rcases first with ⟨aSix, bTwelve, bOrdinaryIn, zBit⟩
      omega
    · rcases second with ⟨aSix, bThirteen, bOrdinaryIn, zBit⟩
      omega
    · rcases third with ⟨aSeven, bFourteen, bOrdinaryIn, zBit⟩
      exact ⟨by omega, by omega, by omega⟩

/-- Complete original intake and correlated first-three-column restriction.
The two target incoming modes still require a full actual-history exclusion;
none of the surviving scalar tuples is asserted to be physically realizable. -/
theorem refine_supplied_kfour_large_third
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
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h) := by
  have given := hentry.strong.four rfl
  refine ⟨hentry, ?_⟩
  rcases given.incoming_second with zero | one | two | nine | ten | eleven
  · exact Or.inl (Or.inl zero)
  · exact Or.inl (Or.inr (Or.inl one))
  · exact Or.inl (Or.inr (Or.inr (Or.inl two)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr nine)))
  · obtain ⟨whole, h, U, history, terminal⟩ :=
      actual_large_second_terminal_history t L W d e g ht given (Or.inl ten)
    exact Or.inr ⟨h, U, actual_large_second_third
      t L W U d e g h ht whole history terminal⟩
  · obtain ⟨whole, h, U, history, terminal⟩ :=
      actual_large_second_terminal_history t L W d e g ht given (Or.inr eleven)
    exact Or.inr ⟨h, U, actual_large_second_third
      t L W U d e g h ht whole history terminal⟩

#print axioms LargeSecondThirdAt
#print axioms actual_large_second_third
#print axioms refine_supplied_kfour_large_third

#print axioms LargeSecondTerminalAt
#print axioms actual_large_second_terminal_history
#print axioms refine_supplied_kfour_large_terminal

#print axioms LargeSecondHistoryAt
#print axioms actual_large_second_history
#print axioms refine_supplied_kfour_large_second

end Direct196Nongrowth.KFourIncomingLargeSecond
