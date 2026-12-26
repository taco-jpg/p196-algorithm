import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A finite first departure on the SAME physical v -> q -> p -> d history.
The actual low/reflected carries remain explicit; no independent realizability
of the displayed alternatives is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NineCorridorState (v q p : Nat → Nat) (V W i : Nat) : Prop :=
  v (i-1) = 9 ∧
  carry v i = 0 ∧ carry v (V-i) = 1 ∧
  carry q i = 1 ∧ carry q (W-i) = 0 ∧
  carry p i = 0 ∧ carry p (W-i) = 1

def NineCorridorColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=
  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧
  NineCorridorState v q p V W i ∧
  NineCorridorState v q p V W (i+1)

def FirstDepartureProfile (v q p d : Nat → Nat) (V W i : Nat) : Prop :=
  let α := carry q (W-(i+1))
  let β := carry p (W-(i+1))
  let γ := carry v (V-(i+1))
  14 ≤ v i ∧ v i ≤ 18 ∧
  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧
  carry v (i+1) = 1 ∧ carry q (i+1) = 0 ∧
  q i + 10 = v i ∧ p i + 19 = 2*v i + α ∧
  d i + 10*(carry p (i+1)+1) = 2*p i + β ∧
  ((v i = 14 ∧ q i = 4 ∧
      ((α = 0 ∧ p i = 9 ∧ carry p (i+1) = 0 ∧ β = 1 ∧ d i = 9) ∨
       (α = 1 ∧ p i = 10 ∧ carry p (i+1) = 1 ∧ d i = β))) ∨
   (v i = 15 ∧ q i = 5 ∧ p i = 11+α ∧ carry p (i+1) = 1 ∧
      d i = 2+2*α+β) ∨
   (v i = 16 ∧ q i = 6 ∧ p i = 13+α ∧ carry p (i+1) = 1 ∧
      d i = 6+2*α+β) ∨
   (v i = 17 ∧ q i = 7 ∧ p i = 15+α ∧ carry p (i+1) = 1 ∧
      d i = 10+2*α+β) ∨
   (v i = 18 ∧ q i = 8 ∧ p i = 17+α ∧ carry p (i+1) = 1 ∧
      d i = 14+2*α+β))

private theorem growing_after_nine
    (v q : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hvG : carry v V = 1)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hi0 : 0 < i) (hiV : i < V)
    (hPrevious : v (i-1) = 9)
    (hLow : carry v i = 0)
    (hHigh : carry v (V-i) = 1) :
    q i = v i % 10 := by
  have hiW : i < W := by omega
  have hiPrevious : i-1 < V := by omega
  have hPreviousNext : i-1+1 = i := by omega
  have hPreviousReflect : V-1-(i-1) = V-i := by omega
  have hDelay : extended v V (V-i) = 0 := by
    have h := folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1
    rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h
    exact h
  have h := folded_emission_overflow v V i hiV hvG
  have hj := hvq i hiW
  simpa only [hLow, hDelay, Nat.add_zero] using hj.symm.trans h

private theorem nine_column
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hi5 : 5 ≤ i) (hiV : i < V)
    (hState : NineCorridorState v q p V W i) (hNine : v i = 9) :
    NineCorridorColumn v q p d V W i := by
  have hStateOriginal := hState
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  have hiW : i < W := by omega
  have hVR : V-1-i = V-(i+1) := by omega
  have hWR : W-1-i = W-(i+1) := by omega
  have hEmission := growing_after_nine v q V W i hv hvG hWidth hvq
    (by omega) hiV hPrevious hVL hVH
  have hQNine : q i = 9 := by simpa only [hNine] using hEmission
  have hVLow := (folded_carry_transition v V i hiV hv.2.2.2.1).1
  rw [hNine, hVL] at hVLow
  have hVLNext : carry v (i+1) = 0 := by omega
  have hVHigh := (folded_carry_transition v V i hiV hv.2.2.2.1).2
  rw [hVH, hNine, hVR] at hVHigh
  have hVHBound := carry_bounded v V hv.2.2.1 (V-(i+1)) (Nat.sub_le V (i+1))
  have hVHNext : carry v (V-(i+1)) = 1 := by omega
  have hQLow := (folded_carry_transition q W i hiW hq.2.2.2.1).1
  rw [hQNine, hQL] at hQLow
  have hQLNext : carry q (i+1) = 1 := by omega
  have hQHigh := (folded_carry_transition q W i hiW hq.2.2.2.1).2
  rw [hQH, hQNine, hWR] at hQHigh
  have hQHBound := carry_bounded q W hq.2.2.1 (W-(i+1)) (Nat.sub_le W (i+1))
  have hQHNext : carry q (W-(i+1)) = 0 := by omega
  have hQP := next_column_no_overflow q W i hiW hq.2.2.2.1 hqNG
  rw [hqp i hiW, hQLNext, hQH, hQNine, hQL, hWR, hQHNext] at hQP
  have hPNine : p i = 9 := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPNine, hPL] at hPLow
  have hPLNext : carry p (i+1) = 0 := by omega
  have hPHigh := (folded_carry_transition p W i hiW hp.2.2.2.1).2
  rw [hPH, hPNine, hWR] at hPHigh
  have hPHBound := carry_bounded p W hp.2.2.1 (W-(i+1)) (Nat.sub_le W (i+1))
  have hPHNext : carry p (W-(i+1)) = 1 := by omega
  have hPD := next_column_no_overflow p W i hiW hp.2.2.2.1 hpNG
  rw [hpd i hiW, hPLNext, hPH, hPNine, hPL, hWR, hPHNext] at hPD
  have hDNine : d i = 9 := by omega
  have hNextPrevious : v ((i+1)-1) = 9 := by
    simpa only [Nat.add_sub_cancel] using hNine
  exact ⟨hNine, hQNine, hPNine, hDNine, hStateOriginal,
    hNextPrevious, hVLNext, hVHNext, hQLNext, hQHNext, hPLNext, hPHNext⟩

private theorem departure_column
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hi5 : 5 ≤ i) (hiV : i < V)
    (hState : NineCorridorState v q p V W i) (hNotNine : v i ≠ 9) :
    FirstDepartureProfile v q p d V W i := by
  rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩
  have hiW : i < W := by omega
  have hVR : V-1-i = V-(i+1) := by omega
  have hWR : W-1-i = W-(i+1) := by omega
  have hVBound := hv.2.2.1 i hiV
  have hVHigh := (folded_carry_transition v V i hiV hv.2.2.2.1).2
  rw [hVH, hVR] at hVHigh
  have hVHBound := carry_bounded v V hv.2.2.1 (V-(i+1)) (Nat.sub_le V (i+1))
  have hVTen : 10 ≤ v i := by omega
  have hEmission := growing_after_nine v q V W i hv hvG hWidth hvq
    (by omega) hiV hPrevious hVL hVH
  have hQValue : q i + 10 = v i := by omega
  have hQBound : q i ≤ 8 := by omega
  have hQLow := (folded_carry_transition q W i hiW hq.2.2.2.1).1
  rw [hQL] at hQLow
  have hQLNext : carry q (i+1) = 0 := by omega
  have hQHBound := carry_bounded q W hq.2.2.1 (W-(i+1)) (Nat.sub_le W (i+1))
  have hPHBound := carry_bounded p W hp.2.2.1 (W-(i+1)) (Nat.sub_le W (i+1))
  have hQP := next_column_no_overflow q W i hiW hq.2.2.2.1 hqNG
  rw [hqp i hiW, hQLNext, hQH, hQL, hWR] at hQP
  have hPHigh := (folded_carry_transition p W i hiW hp.2.2.2.1).2
  rw [hPH, hWR] at hPHigh
  have hPNine : 9 ≤ p i := by omega
  have hVFourteen : 14 ≤ v i := by omega
  have hPValue : p i + 19 = 2*v i + carry q (W-(i+1)) := by omega
  have hVLow := (folded_carry_transition v V i hiV hv.2.2.2.1).1
  rw [hVL] at hVLow
  have hVLNext : carry v (i+1) = 1 := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPL] at hPLow
  have hPD := next_column_no_overflow p W i hiW hp.2.2.2.1 hpNG
  rw [hpd i hiW, hPH, hPL, hWR] at hPD
  have hDValue :
      d i + 10*(carry p (i+1)+1) = 2*p i + carry p (W-(i+1)) := by omega
  refine ⟨hVFourteen, hVBound, hQHBound, hPHBound, hVHBound,
    hVLNext, hQLNext, hQValue, hPValue, hDValue, ?_⟩
  have hValues : v i = 14 ∨ v i = 15 ∨ v i = 16 ∨ v i = 17 ∨ v i = 18 := by omega
  rcases hValues with h14 | h15 | h16 | h17 | h18
  · left
    refine ⟨h14, by omega, ?_⟩
    have hQBit : carry q (W-(i+1)) = 0 ∨ carry q (W-(i+1)) = 1 := by omega
    rcases hQBit with hZero | hOne
    · left
      exact ⟨hZero, by omega, by omega, by omega, by omega⟩
    · right
      exact ⟨hOne, by omega, by omega, by omega⟩
  · right; left
    exact ⟨h15, by omega, by omega, by omega, by omega⟩
  · right; right; left
    exact ⟨h16, by omega, by omega, by omega, by omega⟩
  · right; right; right; left
    exact ⟨h17, by omega, by omega, by omega, by omega⟩
  · right; right; right; right
    exact ⟨h18, by omega, by omega, by omega, by omega⟩

theorem growing_nine_corridor_first_departure
    (v q p d : Nat → Nat) (V W : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hV : 5 ≤ V) (hv4 : v 4 = 9)
    (hVL5 : carry v 5 = 0) (hVH5 : carry v (V-5) = 1)
    (hQL5 : carry q 5 = 1) (hQH5 : carry q (W-5) = 0)
    (hPL5 : carry p 5 = 0) (hPH5 : carry p (W-5) = 1) :
    ∃ i : Nat, 5 ≤ i ∧ i < V ∧ v i ≠ 9 ∧
      NineCorridorState v q p V W i ∧
      (∀ j, 5 ≤ j → j < i → NineCorridorColumn v q p d V W j) ∧
      FirstDepartureProfile v q p d V W i := by
  have hStart : NineCorridorState v q p V W 5 :=
    ⟨hv4, hVL5, hVH5, hQL5, hQH5, hPL5, hPH5⟩
  have hPrefix : ∀ n, 5+n ≤ V →
      (∃ i : Nat, 5 ≤ i ∧ i < 5+n ∧ v i ≠ 9 ∧
        NineCorridorState v q p V W i ∧
        (∀ j, 5 ≤ j → j < i → NineCorridorColumn v q p d V W j)) ∨
      (NineCorridorState v q p V W (5+n) ∧
        (∀ j, 5 ≤ j → j < 5+n → NineCorridorColumn v q p d V W j)) := by
    intro n
    induction n with
    | zero =>
      intro _
      right
      refine ⟨hStart, ?_⟩
      intro j hj5 hj
      omega
    | succ n ih =>
      intro hn
      rcases ih (by omega) with hFound | hAll
      · left
        obtain ⟨i, hi5, hiBound, hiNine, hiState, hiPrefix⟩ := hFound
        exact ⟨i, hi5, by omega, hiNine, hiState, hiPrefix⟩
      · obtain ⟨hState, hEarlier⟩ := hAll
        by_cases hNine : v (5+n) = 9
        · right
          have hColumn := nine_column v q p d V W (5+n)
            hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd
            (by omega) (by omega) hState hNine
          have hNextState : NineCorridorState v q p V W ((5+n)+1) :=
            hColumn.2.2.2.2.2
          have hIndex : 5+(n+1) = (5+n)+1 := by omega
          constructor
          · change NineCorridorState v q p V W (5+(n+1))
            rw [hIndex]
            exact hNextState
          · intro j hj5 hj
            by_cases hjOld : j < 5+n
            · exact hEarlier j hj5 hjOld
            · have hjEq : j = 5+n := by omega
              rw [hjEq]
              exact hColumn
        · left
          exact ⟨5+n, by omega, by omega, hNine, hState, hEarlier⟩
  have hEnd := hPrefix (V-5) (by omega)
  have hEndIndex : 5+(V-5) = V := by omega
  rw [hEndIndex] at hEnd
  rcases hEnd with hFound | hAll
  · obtain ⟨i, hi5, hiV, hiNine, hState, hEarlier⟩ := hFound
    have hProfile := departure_column v q p d V W i
      hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd
      hi5 hiV hState hiNine
    exact ⟨i, hi5, hiV, hiNine, hState, hEarlier, hProfile⟩
  · have hTerminalZero : carry v V = 0 := hAll.1.2.1
    omega

#print axioms growing_nine_corridor_first_departure

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
