import P196.Direct196Nongrowth.KFourIncomingElevenTwelveHistory
import P196.Direct196Overflow.AZeroFullColumns
import P196.Agent107FoldedTransducer.Agent107TransducerPath

/-!
Completed initialization lemmas for the SAME nine-map investigation.
This is a substantive partial source: the full original16 attachment
is present below; the two-parity terminal block is still being constructed.
No enumeration, fixture, finite-path selection, or exclusion is claimed.
SOURCE_ONLY_UNCOMPILED. Existing original6fa import binding is UNBOUND.
-/

namespace Direct196Nongrowth.KFourNineMapActualPrefix

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage

set_option autoImplicit false
set_option Elab.async false

def SeenHighBefore (q : Nat → Nat) (cut : Nat) : Prop :=
  ∃ i, i < cut ∧ 10 ≤ q i

/-- Intrinsic room for the first unfixed cut. The temporary canonical
witness is used only to transport the original width bound to SAME w,J. -/
theorem actual_first_cut_room
    (t K J : Nat) (v w : Nat → Nat)
    (time : 110 ≤ t)
    (earlier : TwelveSevenSixteenPreviousAt t K v w J) :
    3 < J / 2 := by
  obtain ⟨f, M, canonical, lower, _upper⟩ := numeric196_width_bounds (t - 9)
  have sameWidth : M = J :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique
      canonical earlier.canonical).1
  omega

/-- The delay at cut3 is the original reflected output digit of column2.
The first reflected cut is not substituted for the terminal carry. -/
theorem actual_state_at_three
    (N : Nat) (q : Nat → Nat) (ad : Admissible N q) (room : 3 < N) :
    actualState N q 3 =
      ⟨carry q N, carry q 3, carry q (N - 3),
        if carry q N = 0 then -1 else
          Int.ofNat ((q 2 + carry q (N - 3)) % 10), true⟩ := by
  have reflectedIndex : N - 1 - 2 = N - 3 := by omega
  have delay := folded_delay_update q N 2 (by omega) ad.2.2.2.1
  simp only [Nat.reduceAdd, reflectedIndex] at delay
  simp [actualState, delay]

/-- Exact terminal-row initialization from the genuine E/A/B/D equations.
These scalar alternatives are retained together, not independently selected.
The eventual original-row attachment supplies every displayed hypothesis. -/
theorem terminal_cut_three
    (q a b z : Nat → Nat) (L : Nat)
    (terminal : LargeSecondTerminalAt q a b z L)
    (room : 3 ≤ L)
    (second : q 1 = 3) (third : q 2 = 2)
    (aSecond : a 1 = 6) (bSecond : b 1 = 12) :
    (¬ SeenHighBefore q 3 ∧ ¬ SeenHighBefore a 3 ∧ SeenHighBefore b 3) ∧
    carry q 3 = 0 ∧ carry a 3 = 0 ∧ carry b 3 = 1 ∧
    ((a 2 = 4 ∧ b 2 = 9 ∧ carry q (L - 3) = 0 ∧
        carry a (L - 3) = 1) ∨
     (a 2 = 5 ∧ b 2 = 10 ∧ carry q (L - 3) = 1 ∧
        carry a (L - 3) = 0) ∨
     (a 2 = 5 ∧ b 2 = 11 ∧ carry q (L - 3) = 1 ∧
        carry a (L - 3) = 1)) := by
  have qa := terminal.admissible.1
  have aa := terminal.admissible.2.1
  have ba := terminal.admissible.2.2
  have qBit := carry_bounded q L qa.2.2.1 (L - 3) (by omega)
  have aBit := carry_bounded a L aa.2.2.1 (L - 3) (by omega)
  have bBit := carry_bounded b L ba.2.2.1 (L - 3) (by omega)
  have qLowTwo : carry q 2 = 0 := terminal.ordinary.2.1
  have aLowTwo : carry a 2 = 0 := terminal.ordinary.2.2.2.1
  have bLowTwo : carry b 2 = 1 := by
    rcases terminal.from_three second with first | secondCase | thirdCase
    · exact first.2.2.1
    · exact secondCase.2.2.1
    · exact thirdCase.2.2.1
  have reflectedIndex : L - 1 - 2 = L - 3 := by omega
  have qCell := folded_carry_transition q L 2 (by omega) qa.2.2.2.1
  have qOrdinary := qCell.1
  have qReflected := qCell.2
  rw [reflectedIndex] at qReflected
  have qLow : carry q 3 = 0 := by omega
  have qHigh : carry q (L - 2) = 0 := by omega
  have qEmission := next_column_no_overflow q L 2 (by omega)
    qa.2.2.2.1 terminal.zero.1
  rw [reflectedIndex, ← terminal.rows.1] at qEmission
  have aRange : 4 ≤ a 2 ∧ a 2 ≤ 5 := by omega
  have aCell := folded_carry_transition a L 2 (by omega) aa.2.2.2.1
  have aOrdinary := aCell.1
  have aReflected := aCell.2
  rw [reflectedIndex] at aReflected
  have aLow : carry a 3 = 0 := by omega
  have aHigh : carry a (L - 2) = 0 := by omega
  have aEmission := next_column_no_overflow a L 2 (by omega)
    aa.2.2.2.1 terminal.zero.2.1
  rw [reflectedIndex, ← terminal.rows.2.1] at aEmission
  have bRange : 8 ≤ b 2 ∧ b 2 ≤ 11 := by omega
  have bCell := folded_carry_transition b L 2 (by omega) ba.2.2.2.1
  have bOrdinary := bCell.1
  have bReflected := bCell.2
  rw [reflectedIndex] at bReflected
  have bEmission := next_column_no_overflow b L 2 (by omega)
    ba.2.2.2.1 terminal.zero.2.2
  rw [reflectedIndex, terminal.rows.2.2 2 (by omega)] at bEmission
  have zLow := terminal.current_low 2 (by omega)
  have bLower : 9 ≤ b 2 := by omega
  have bLow : carry b 3 = 1 := by omega
  have qHead := terminal.heads.1
  have aHead := terminal.heads.2.1
  have qNotHigh : ¬ SeenHighBefore q 3 := by
    rintro ⟨i, hi, high⟩
    have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases positions with rfl | rfl | rfl <;> omega
  have aNotHigh : ¬ SeenHighBefore a 3 := by
    rintro ⟨i, hi, high⟩
    have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases positions with rfl | rfl | rfl <;> omega
  have bHigh : SeenHighBefore b 3 := ⟨1, by decide, by omega⟩
  refine ⟨⟨qNotHigh, aNotHigh, bHigh⟩, qLow, aLow, bLow, ?_⟩
  omega


/-- The first unfixed control is calculated from the SAME nine rows.
The second head12 selector remains explicit even when two modes have
the same current state. All seven bit parameters are actual carries. -/
structure FirstCutControlAt
    (L W U K J : Nat) (d e g h p u v w : Nat → Nat) : Prop where
  room : 3 < J / 2
  widths : K = J + 1 ∧ U = J + 2 ∧ W = J + 2 ∧ L = J + 3
  origins :
    actualState J (columnSum w J) 0 = initial 1 ∧
    actualState K (columnSum v K) 0 = initial 0 ∧
    actualState K (columnSum u K) 0 = initial 0 ∧
    actualState K (columnSum p K) 0 = initial 1 ∧
    actualState U (columnSum h U) 0 = initial 0 ∧
    actualState W (columnSum g W) 0 = initial 1 ∧
    actualState L (columnSum e L) 0 = initial 0 ∧
    actualState L (nextColumns (columnSum e L) L) 0 = initial 0 ∧
    actualState L (nextColumns (nextColumns (columnSum e L) L) L) 0 = initial 0
  flags :
    ¬ SeenHighBefore (columnSum e L) 3 ∧
    ¬ SeenHighBefore (nextColumns (columnSum e L) L) 3 ∧
    SeenHighBefore (nextColumns (nextColumns (columnSum e L) L) L) 3
  cut :
    ∃ sigma tau xi rho epsilon eta theta : Nat,
      sigma ≤ 1 ∧ tau ≤ 1 ∧ xi ≤ 1 ∧ rho ≤ 1 ∧
      epsilon ≤ 1 ∧ eta ≤ 1 ∧ theta ≤ 1 ∧
      columnSum w J 1 = 7 + 9 * sigma ∧
      columnSum w J 2 = 2 + 9 * tau ∧
      carry (columnSum w J) 2 = sigma ∧
      carry (columnSum w J) (J - 1) = sigma ∧
      carry (columnSum w J) 3 = tau ∧
      carry (columnSum w J) (J - 2) = tau ∧
      actualState J (columnSum w J) 3 =
        ⟨1, tau, xi, Int.ofNat (2 - tau + xi), true⟩ ∧
      actualState K (columnSum v K) 3 = ⟨0, 1, 0, -1, true⟩ ∧
      actualState K (columnSum u K) 3 = ⟨0, 0, 0, -1, true⟩ ∧
      actualState K (columnSum p K) 3 =
        ⟨1, 1, rho, Int.ofNat (8 + rho), true⟩ ∧
      actualState U (columnSum h U) 3 = ⟨0, 0, 1, -1, true⟩ ∧
      actualState W (columnSum g W) 3 = ⟨1, 1, 1, 0, true⟩ ∧
      actualState L (columnSum e L) 3 = ⟨0, 0, epsilon, -1, true⟩ ∧
      actualState L (nextColumns (columnSum e L) L) 3 =
        ⟨0, 0, eta, -1, true⟩ ∧
      actualState L (nextColumns (nextColumns (columnSum e L) L) L) 3 =
        ⟨0, 1, theta, -1, true⟩ ∧
      ((epsilon = 0 ∧ eta = 1) ∨
       (epsilon = 1 ∧ eta = 0) ∨ (epsilon = 1 ∧ eta = 1))

/-- This local attachment uses the witnesses already supplied by
held.growing. The full raw16 consumer will select that tuple once.
No current control, bit, or low-prefix premise is added. -/
theorem actual_first_cut_at_witness
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (time : 110 ≤ t)
    (given : StrongFourFirstHit t L W d e g)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1)
    (uHistory : SevenZeroNinePreviousAt t K p u)
    (vHistory : ThreeTenPreviousAt t K u v)
    (vThird : columnSum v K 2 = 9)
    (vOrdinary : carry (columnSum v K) 3 = 1)
    (wHistory : TwelveSevenSixteenPreviousAt t K v w J) :
    FirstCutControlAt L W U K J d e g h p u v w := by
  have original := held.original.original.original
  obtain ⟨roomW, roomL, hNine, gNine, eTwo, gBackTwo, gBackThree⟩ :=
    original.growing endOne
  have forward := original.forward
  have previous := forward.previous
  have growing :
      U = K + 1 ∧ carry (columnSum p K) K = 1 ∧
      columnSum p K 0 = 14 ∧ columnSum p K 1 = 0 ∧
      columnSum p K 2 = 18 ∧ carry (columnSum p K) 1 = 1 ∧
      carry (columnSum p K) 2 = 0 ∧ carry (columnSum p K) 3 = 1 ∧
      carry (columnSum p K) (K - 1) = 0 ∧
      carry (columnSum p K) (K - 2) = 1 ∧ columnSum h U 2 = 9 := by
    rcases forward.remaining with flat | grow
    · have zero := flat.2.1
      omega
    · exact grow
  obtain ⟨widthUP, _pEnd, _pHead, _pSecond, pThird, _pOne, _pTwo,
    pThree, _pBackOne, _pBackTwo, _hNine⟩ := growing
  have roomJ : 3 < J / 2 :=
    actual_first_cut_room t K J v w time wHistory
  have widthK := wHistory.width
  have widthH := history.same_width
  have widthL := given.incoming_width
  have widths : K = J + 1 ∧ U = J + 2 ∧ W = J + 2 ∧ L = J + 3 := by
    omega
  have wAd := wHistory.admissible
  have vAd := NormalizationBridge.canonical_admissible _ _ _ vHistory.canonical
  have uAd := NormalizationBridge.canonical_admissible _ _ _ uHistory.canonical
  have pAd := NormalizationBridge.canonical_admissible _ _ _ previous.canonical
  have hAd := NormalizationBridge.canonical_admissible _ _ _ history.original.1
  have gAd := NormalizationBridge.canonical_admissible _ _ _ given.incoming
  let q := columnSum e L
  let a := nextColumns q L
  let b := nextColumns a L
  have qAd : Admissible L q := terminal.admissible.1
  have aAd : Admissible L a := terminal.admissible.2.1
  have bAd : Admissible L b := terminal.admissible.2.2
  have eSecond : q 1 = 3 := by
    rcases history.correlated with ten | eleven
    · have incoming := forward.third.incoming
      omega
    · exact eleven.2.2
  obtain ⟨_eLower, _eUpper, aSecond, bSecond, _bLowTwo, _dSecond⟩ :=
    forward.third.growing_terminal endOne
  obtain ⟨flags, qThree, aThree, bThree, terminalModes⟩ :=
    terminal_cut_three q a b (columnSum d L) L terminal
      (by omega) eSecond eTwo aSecond bSecond
  obtain ⟨hThree, hBackThree, _gNine, _gBack, _eExpression⟩ :=
    forward.third.at_nine hNine
  have gThree : carry (columnSum g W) 3 = 1 := by
    have ordinary := history.incoming_ordinary.2
    simp [carry, gNine, ordinary]
  let sigma := carry (columnSum w J) 2
  let tau := carry (columnSum w J) 3
  let xi := carry (columnSum w J) (J - 3)
  let rho := carry (columnSum p K) (K - 3)
  let epsilon := carry q (L - 3)
  let eta := carry a (L - 3)
  let theta := carry b (L - 3)
  have sigmaBit : sigma ≤ 1 := carry_bounded _ _ wAd.2.2.1 _ (by omega)
  have tauBit : tau ≤ 1 := carry_bounded _ _ wAd.2.2.1 _ (by omega)
  have xiBit : xi ≤ 1 := carry_bounded _ _ wAd.2.2.1 _ (by omega)
  have rhoBit : rho ≤ 1 := carry_bounded _ _ pAd.2.2.1 _ (by omega)
  have epsilonBit : epsilon ≤ 1 := carry_bounded _ _ qAd.2.2.1 _ (by omega)
  have etaBit : eta ≤ 1 := carry_bounded _ _ aAd.2.2.1 _ (by omega)
  have thetaBit : theta ≤ 1 := carry_bounded _ _ bAd.2.2.1 _ (by omega)
  have wSecond : columnSum w J 1 = 7 + 9 * sigma ∧
      carry (columnSum w J) (J - 1) = sigma := by
    rcases wHistory.second with first | second
    · dsimp [sigma]
      omega
    · dsimp [sigma]
      omega
  have wThird : columnSum w J 2 = 2 + 9 * tau ∧
      carry (columnSum w J) (J - 2) = tau := by
    rcases wHistory.third with first | second
    · dsimp [tau]
      omega
    · dsimp [tau]
      omega
  have wDelay : (columnSum w J 2 + xi) % 10 = 2 - tau + xi := by
    omega
  have pDelay : (columnSum p K 2 + rho) % 10 = 8 + rho := by
    omega
  have wState :
      actualState J (columnSum w J) 3 =
        ⟨1, tau, xi, Int.ofNat (2 - tau + xi), true⟩ := by
    have state := actual_state_at_three J (columnSum w J) wAd (by omega)
    simpa only [wHistory.ending, Nat.one_ne_zero, if_false, wDelay] using state
  have vState : actualState K (columnSum v K) 3 = ⟨0, 1, 0, -1, true⟩ := by
    simp [actualState, vHistory.flat, vOrdinary, vHistory.reflected.2.2]
  have uState : actualState K (columnSum u K) 3 = ⟨0, 0, 0, -1, true⟩ := by
    simp [actualState, uHistory.flat, uHistory.ordinary.2.2,
      uHistory.reflected.2.2]
  have pState :
      actualState K (columnSum p K) 3 =
        ⟨1, 1, rho, Int.ofNat (8 + rho), true⟩ := by
    have state := actual_state_at_three K (columnSum p K) pAd (by omega)
    simpa only [endOne, Nat.one_ne_zero, if_false, pThree, pDelay] using state
  have hState : actualState U (columnSum h U) 3 = ⟨0, 0, 1, -1, true⟩ := by
    simp [actualState, history.previous_end, hThree, hBackThree]
  have gState : actualState W (columnSum g W) 3 = ⟨1, 1, 1, 0, true⟩ := by
    have state := actual_state_at_three W (columnSum g W) gAd (by omega)
    simpa [given.incoming_carry, gThree, gBackThree, gNine] using state
  have qState : actualState L q 3 = ⟨0, 0, epsilon, -1, true⟩ := by
    simp [actualState, terminal.zero.1, qThree, epsilon]
  have aState : actualState L a 3 = ⟨0, 0, eta, -1, true⟩ := by
    simp [actualState, terminal.zero.2.1, aThree, eta]
  have bState : actualState L b 3 = ⟨0, 1, theta, -1, true⟩ := by
    simp [actualState, terminal.zero.2.2, bThree, theta]
  have modeCuts :
      (epsilon = 0 ∧ eta = 1) ∨
      (epsilon = 1 ∧ eta = 0) ∨ (epsilon = 1 ∧ eta = 1) := by
    rcases terminalModes with first | second | third
    · exact Or.inl ⟨first.2.2.1, first.2.2.2⟩
    · exact Or.inr (Or.inl ⟨second.2.2.1, second.2.2.2⟩)
    · exact Or.inr (Or.inr ⟨third.2.2.1, third.2.2.2⟩)
  refine {
    room := roomJ
    widths := widths
    origins := ?_
    flags := flags
    cut := ?_
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [wHistory.ending] using actual_initial J (columnSum w J) wAd
    · simpa only [vHistory.flat] using actual_initial K (columnSum v K) vAd
    · simpa only [uHistory.flat] using actual_initial K (columnSum u K) uAd
    · simpa only [endOne] using actual_initial K (columnSum p K) pAd
    · simpa only [history.previous_end] using actual_initial U (columnSum h U) hAd
    · simpa only [given.incoming_carry] using actual_initial W (columnSum g W) gAd
    · simpa only [terminal.zero.1] using actual_initial L q qAd
    · simpa only [terminal.zero.2.1] using actual_initial L a aAd
    · simpa only [terminal.zero.2.2] using actual_initial L b bAd
  · exact ⟨sigma, tau, xi, rho, epsilon, eta, theta,
      sigmaBit, tauBit, xiBit, rhoBit, epsilonBit, etaBit, thetaBit,
      wSecond.1, wThird.1, rfl, wSecond.2, rfl, wThird.2,
      wState, vState, uState, pState, hState, gState,
      qState, aState, bState, modeCuts⟩

/-- Select the existing tuple exactly once from the full original16
caller. Every first-cut claim refers to those same u,v,w,J witnesses. -/
theorem actual_original16_first_cut
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Mem fset (wordPrefix (columnSum u K) 3) ∧
        Mem fset (wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        FirstCutControlAt L W U K J d e g h p u v w := by
  obtain ⟨u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory⟩ := held.growing endOne
  exact ⟨held, u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory,
    actual_first_cut_at_witness t L W U K J d e g h p u v w ht
      (hentry.strong.four rfl) history terminal held endOne
      uHistory vHistory vThird vOrdinary wHistory⟩

#print axioms actual_original16_first_cut
#print axioms FirstCutControlAt
#print axioms actual_first_cut_at_witness
#print axioms SeenHighBefore
#print axioms actual_first_cut_room
#print axioms actual_state_at_three
#print axioms terminal_cut_three

end Direct196Nongrowth.KFourNineMapActualPrefix
