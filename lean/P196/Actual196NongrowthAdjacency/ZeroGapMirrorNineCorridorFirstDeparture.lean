import P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor

/-!
SOURCE_ONLY_NATIVE_PENDING.
The finite mirror corridor ends because a nongrowing q has carry q1=0,
whereas its mirror state at cut V would have carry q(W-V)=1 and W-V=1.
The first non-nine value is4..8; all reflected bits are physical carries.
No additional caller age, centre or future-palindrome premise is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorFirstDepartureProfile
    (v q p d : Nat → Nat) (V W i : Nat) : Prop :=
  let α := carry q (W-(i+1))
  let β := carry p (W-(i+1))
  let γ := carry v (V-(i+1))
  i+1 < V ∧ 4 ≤ v i ∧ v i ≤ 8 ∧
  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧
  carry v (i+1) = 0 ∧ carry q (i+1) = 1 ∧
  q i = v i+10 ∧ p i = 2*v i+α ∧
  d i+10*(carry p (i+1)+1) = 2*p i+β ∧
  ((v i = 4 ∧ α = 1 ∧ β = 1 ∧ p i = 9 ∧
      carry p (i+1) = 0 ∧ d i = 9) ∨
   (v i = 5 ∧ p i = 10+α ∧ carry p (i+1) = 1 ∧ d i = 2*α+β) ∨
   (v i = 6 ∧ p i = 12+α ∧ carry p (i+1) = 1 ∧ d i = 4+2*α+β) ∨
   (v i = 7 ∧ p i = 14+α ∧ carry p (i+1) = 1 ∧ d i = 8+2*α+β) ∨
   (v i = 8 ∧ p i = 16+α ∧ carry p (i+1) = 1 ∧ d i = 12+2*α+β))

theorem mirror_nine_departure_profile
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hiV : i < V) (hState : MirrorNineState v q p V W i)
    (hNotNine : v i ≠ 9) :
    MirrorFirstDepartureProfile v q p d V W i := by
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  have hi0 : 0 < i := by
    by_cases hZero : i = 0
    · have hImpossible : carry v 0 = 1 := by
        simpa only [hZero] using hVL
      change (0 : Nat) = 1 at hImpossible
      omega
    · omega
  have hiW : i < W := by omega
  have hPreviousInRange : i-1 < V := by omega
  have hPreviousNext : i-1+1 = i := by omega
  have hPreviousReflect : V-1-(i-1) = V-i := by omega
  have hVR : V-1-i = V-(i+1) := by omega
  have hWR : W-1-i = W-(i+1) := by omega
  have hVBound := hv.2.2.1 i hiV
  have hPBound := hp.2.2.1 i hiW
  have hAlphaBound := carry_bounded q W hq.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hBetaBound := carry_bounded p W hp.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hGammaBound := carry_bounded v V hv.2.2.1
    (V-(i+1)) (Nat.sub_le V (i+1))
  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+1) (by omega)
  have hVHigh := (folded_carry_transition v V i hiV hv.2.2.2.1).2
  rw [hVH, hVR] at hVHigh
  have hVSmall : v i ≤ 8 := by omega
  have hDelay : extended v V (V-i) = 9 := by
    have h := folded_delay_update v V (i-1) hPreviousInRange hv.2.2.2.1
    rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h
    exact h
  have hEmission := folded_emission_overflow v V i hiV hvG
  rw [hvq i hiW, hVL, hDelay] at hEmission
  have hQValue : q i = v i+10 := by omega
  have hVLow := (folded_carry_transition v V i hiV hv.2.2.2.1).1
  rw [hVL] at hVLow
  have hVLNextZero : carry v (i+1) = 0 := by omega
  have hRoom : i+1 < V := by
    by_cases hEq : i+1 = V
    · have hImpossible : carry v V = 0 := by
        simpa only [hEq] using hVLNextZero
      omega
    · omega
  have hQLow := (folded_carry_transition q W i hiW hq.2.2.2.1).1
  rw [hQL, hQValue] at hQLow
  have hQLNextOne : carry q (i+1) = 1 := by omega
  have hQP := next_column_no_overflow q W i hiW hq.2.2.2.1 hqNG
  rw [hqp i hiW, hQLNextOne, hQH, hQL, hWR, hQValue] at hQP
  have hPValue : p i = 2*v i+carry q (W-(i+1)) := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPL] at hPLow
  have hPHigh := (folded_carry_transition p W i hiW hp.2.2.2.1).2
  rw [hPH, hWR] at hPHigh
  have hVLower : 4 ≤ v i := by omega
  have hPD := next_column_no_overflow p W i hiW hp.2.2.2.1 hpNG
  rw [hpd i hiW, hPH, hPL, hWR] at hPD
  have hDValue :
      d i+10*(carry p (i+1)+1) = 2*p i+carry p (W-(i+1)) := by omega
  refine ⟨hRoom, hVLower, hVSmall, hAlphaBound, hBetaBound, hGammaBound,
    hVLNextZero, hQLNextOne, hQValue, hPValue, hDValue, ?_⟩
  have hCases : v i = 4 ∨ v i = 5 ∨ v i = 6 ∨ v i = 7 ∨ v i = 8 := by omega
  rcases hCases with hFour | hFive | hSix | hSeven | hEight
  · left
    have hAlphaOne : carry q (W-(i+1)) = 1 := by omega
    have hBetaOne : carry p (W-(i+1)) = 1 := by omega
    have hPNine : p i = 9 := by omega
    have hPLNextZero : carry p (i+1) = 0 := by omega
    have hDNine : d i = 9 := by omega
    exact ⟨hFour, hAlphaOne, hBetaOne, hPNine, hPLNextZero, hDNine⟩
  · right; left
    have hP : p i = 10+carry q (W-(i+1)) := by omega
    have hPLNextOne : carry p (i+1) = 1 := by omega
    have hD : d i = 2*carry q (W-(i+1))+carry p (W-(i+1)) := by omega
    exact ⟨hFive, hP, hPLNextOne, hD⟩
  · right; right; left
    have hP : p i = 12+carry q (W-(i+1)) := by omega
    have hPLNextOne : carry p (i+1) = 1 := by omega
    have hD : d i = 4+2*carry q (W-(i+1))+carry p (W-(i+1)) := by omega
    exact ⟨hSix, hP, hPLNextOne, hD⟩
  · right; right; right; left
    have hP : p i = 14+carry q (W-(i+1)) := by omega
    have hPLNextOne : carry p (i+1) = 1 := by omega
    have hD : d i = 8+2*carry q (W-(i+1))+carry p (W-(i+1)) := by omega
    exact ⟨hSeven, hP, hPLNextOne, hD⟩
  · right; right; right; right
    have hP : p i = 16+carry q (W-(i+1)) := by omega
    have hPLNextOne : carry p (i+1) = 1 := by omega
    have hD : d i = 12+2*carry q (W-(i+1))+carry p (W-(i+1)) := by omega
    exact ⟨hEight, hP, hPLNextOne, hD⟩

private theorem nongrowing_first_carry_zero
    (q : Nat → Nat) (W : Nat)
    (hq : Admissible W q) (hqNG : carry q W = 0) :
    carry q 1 = 0 := by
  have hOuter := (folded_carry_transition q W 0 hq.1 hq.2.2.2.1).2
  simp only [Nat.sub_zero, hqNG] at hOuter
  have hSmall : q 0 ≤ 9 := by omega
  change q 0 / 10 = 0
  omega

theorem mirror_nine_corridor_first_departure
    (v q p d : Nat → Nat) (V W start : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hStart : start ≤ V) (hState : MirrorNineState v q p V W start) :
    ∃ i : Nat, start ≤ i ∧ i < V ∧ v i ≠ 9 ∧
      MirrorNineState v q p V W i ∧
      (∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j) ∧
      MirrorFirstDepartureProfile v q p d V W i := by
  have hQFirst := nongrowing_first_carry_zero q W hq hqNG
  have hPrefix : ∀ n, start+n ≤ V →
      (∃ i : Nat, start ≤ i ∧ i < start+n ∧ v i ≠ 9 ∧
        MirrorNineState v q p V W i ∧
        (∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j)) ∨
      (MirrorNineState v q p V W (start+n) ∧
        (∀ j, start ≤ j → j < start+n → MirrorNineColumn v q p d V W j)) := by
    intro n
    induction n with
    | zero =>
      intro _
      right
      refine ⟨hState, ?_⟩
      intro j hjStart hj
      omega
    | succ n ih =>
      intro hn
      rcases ih (by omega) with hFound | hAll
      · left
        obtain ⟨i, hiStart, hiBound, hiNine, hiState, hiPrefix⟩ := hFound
        exact ⟨i, hiStart, by omega, hiNine, hiState, hiPrefix⟩
      · obtain ⟨hCurrent, hEarlier⟩ := hAll
        by_cases hNine : v (start+n) = 9
        · right
          have hColumn := mirror_nine_column_transfer v q p d V W (start+n)
            hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd
            (by omega) hCurrent hNine
          have hNextState : MirrorNineState v q p V W ((start+n)+1) :=
            hColumn.2.2.2.2.2
          have hIndex : start+(n+1) = (start+n)+1 := by omega
          constructor
          · change MirrorNineState v q p V W (start+(n+1))
            rw [hIndex]
            exact hNextState
          · intro j hjStart hj
            by_cases hjOld : j < start+n
            · exact hEarlier j hjStart hjOld
            · have hjEq : j = start+n := by omega
              rw [hjEq]
              exact hColumn
        · left
          exact ⟨start+n, by omega, by omega, hNine, hCurrent, hEarlier⟩
  have hEnd := hPrefix (V-start) (by omega)
  have hEndIndex : start+(V-start) = V := by omega
  rw [hEndIndex] at hEnd
  rcases hEnd with hFound | hAll
  · obtain ⟨i, hiStart, hiV, hiNine, hCurrent, hEarlier⟩ := hFound
    have hProfile := mirror_nine_departure_profile v q p d V W i
      hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hiV hCurrent hiNine
    exact ⟨i, hiStart, hiV, hiNine, hCurrent, hEarlier, hProfile⟩
  · rcases hAll.1 with ⟨_, _, _, _, hQHigh, _⟩
    have hReflect : W-V = 1 := by omega
    rw [hReflect] at hQHigh
    omega

#print axioms mirror_nine_departure_profile
#print axioms mirror_nine_corridor_first_departure

end P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture
