import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The first14 / target9 arm uses its actual growing delay (14+gamma)%10.
The transitional oldest9 arm has q_(i+1)=4; the mirror-nine state begins
at i+2. The later reflected oldest carry remains physical and is not fixed
in the oldest2/11 alternatives. No independent realizability is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirrorNineState (v q p : Nat → Nat) (V W i : Nat) : Prop :=
  v (i-1) = 9 ∧
  carry v i = 1 ∧ carry v (V-i) = 0 ∧
  carry q i = 0 ∧ carry q (W-i) = 1 ∧
  carry p i = 0 ∧ carry p (W-i) = 1

def MirrorNineColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=
  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧
  MirrorNineState v q p V W i ∧
  MirrorNineState v q p V W (i+1)

def FourteenSilentNextProfile
    (v q p : Nat → Nat) (V W i : Nat) : Prop :=
  let γ := carry v (V-(i+1))
  let δ := carry v (V-(i+2))
  carry v (i+1) = 1 ∧
  carry q (i+1) = 0 ∧ carry q (W-(i+1)) = 0 ∧
  carry p (i+1) = 0 ∧ carry p (W-(i+1)) = 1 ∧
  δ ≤ 1 ∧ carry q (i+2) = 0 ∧ carry p (W-(i+2)) = 1 ∧
  ((v (i+1) = 9 ∧ q (i+1) = 4 ∧ p (i+1) = 9 ∧ γ = 0 ∧
      carry v (i+2) = 1 ∧ δ = 0 ∧
      carry q (W-(i+2)) = 1 ∧ carry p (i+2) = 0 ∧
      MirrorNineState v q p V W (i+2)) ∨
   (v (i+1) = 2 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 0 ∧
      carry v (i+2) = 0 ∧ carry q (W-(i+2)) = 0 ∧
      carry p (i+2) = 1) ∨
   (v (i+1) = 11 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 1 ∧
      carry v (i+2) = 1 ∧ carry q (W-(i+2)) = 0 ∧
      carry p (i+2) = 1))

theorem first_fourteen_silent_nine_successor
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hRoom : i+1 < V)
    (hProfile : FirstDepartureProfile v q p d V W i)
    (hFourteen : v i = 14) (hNine : d i = 9)
    (hNextNine : d (i+1) = 9) :
    FourteenSilentNextProfile v q p V W i := by
  have hCuts := hProfile
  dsimp only [FirstDepartureProfile] at hCuts
  rcases hCuts with ⟨_, _, hAlphaBound, hBetaBound, hGammaBound,
    hVL, hQL, _, hPPrevious, hDPrevious, _⟩
  rw [hFourteen] at hPPrevious
  rw [hNine] at hDPrevious
  have hQHighZero : carry q (W-(i+1)) = 0 := by omega
  have hPLowZero : carry p (i+1) = 0 := by omega
  have hPHighOne : carry p (W-(i+1)) = 1 := by omega
  have hiV : i < V := by omega
  have hjW : i+1 < W := by omega
  have hNextIndex : (i+1)+1 = i+2 := by omega
  have hVPreviousReflect : V-1-i = V-(i+1) := by omega
  have hVReflect : V-1-(i+1) = V-(i+2) := by omega
  have hWReflect : W-1-(i+1) = W-(i+2) := by omega
  have hVBound := hv.2.2.1 (i+1) hRoom
  have hPBound := hp.2.2.1 (i+1) hjW
  have hDeltaBound := carry_bounded v V hv.2.2.1
    (V-(i+2)) (Nat.sub_le V (i+2))
  have hEtaBound := carry_bounded q W hq.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hThetaBound := carry_bounded p W hp.2.2.1
    (W-(i+2)) (Nat.sub_le W (i+2))
  have hVLNextBound := carry_bounded v V hv.2.2.1 (i+2) (by omega)
  have hPLNextBound := carry_bounded p W hp.2.2.1 (i+2) (by omega)
  have hDelay :
      extended v V (V-(i+1)) = 4 + carry v (V-(i+1)) := by
    have h := folded_delay_update v V i hiV hv.2.2.2.1
    rw [hFourteen, hVPreviousReflect] at h
    omega
  have hEmission := folded_emission_overflow v V (i+1) hRoom hvG
  rw [hvq (i+1) hjW, hVL, hDelay] at hEmission
  have hVLow := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).1
  rw [hNextIndex, hVL] at hVLow
  have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2
  rw [hVReflect] at hVHigh
  have hQLow := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1
  rw [hNextIndex, hQL] at hQLow
  have hQHigh := (folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2
  rw [hWReflect, hQHighZero] at hQHigh
  have hQBound : q (i+1) ≤ 9 := by omega
  have hQLNextZero : carry q (i+2) = 0 := by omega
  have hQP := next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG
  rw [hqp (i+1) hjW, hNextIndex, hQLNextZero, hQHighZero, hQL, hWReflect] at hQP
  have hPValue : p (i+1) = 2*q (i+1) + carry q (W-(i+2)) := by omega
  have hPLow := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).1
  rw [hNextIndex, hPLowZero] at hPLow
  have hPHigh := (folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2
  rw [hWReflect, hPHighOne] at hPHigh
  have hPD := next_column_no_overflow p W (i+1) hjW hp.2.2.2.1 hpNG
  rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPHighOne, hPLowZero, hWReflect] at hPD
  have hPHNextOne : carry p (W-(i+2)) = 1 := by omega
  have hPCases : p (i+1) = 9 ∨ p (i+1) = 14 := by omega
  refine ⟨hVL, hQL, hQHighZero, hPLowZero, hPHighOne,
    hDeltaBound, hQLNextZero, hPHNextOne, ?_⟩
  rcases hPCases with hPNine | hPFourteen
  · left
    have hQFour : q (i+1) = 4 := by omega
    have hQHNextOne : carry q (W-(i+2)) = 1 := by omega
    have hGammaZero : carry v (V-(i+1)) = 0 := by omega
    have hVNine : v (i+1) = 9 := by omega
    have hVLNextOne : carry v (i+2) = 1 := by omega
    have hDeltaZero : carry v (V-(i+2)) = 0 := by omega
    have hPLNextZero : carry p (i+2) = 0 := by omega
    have hPreviousIndex : (i+2)-1 = i+1 := by omega
    have hPrevious : v ((i+2)-1) = 9 := by
      simpa only [hPreviousIndex] using hVNine
    have hMirror : MirrorNineState v q p V W (i+2) :=
      ⟨hPrevious, hVLNextOne, hDeltaZero, hQLNextZero,
        hQHNextOne, hPLNextZero, hPHNextOne⟩
    exact ⟨hVNine, hQFour, hPNine, hGammaZero,
      hVLNextOne, hDeltaZero, hQHNextOne, hPLNextZero, hMirror⟩
  · have hQSeven : q (i+1) = 7 := by omega
    have hQHNextZero : carry q (W-(i+2)) = 0 := by omega
    have hPLNextOne : carry p (i+2) = 1 := by omega
    have hGammaCases : carry v (V-(i+1)) = 0 ∨
        carry v (V-(i+1)) = 1 := by omega
    rcases hGammaCases with hGammaZero | hGammaOne
    · right; left
      have hVTwo : v (i+1) = 2 := by omega
      have hVLNextZero : carry v (i+2) = 0 := by omega
      exact ⟨hVTwo, hQSeven, hPFourteen, hGammaZero,
        hVLNextZero, hQHNextZero, hPLNextOne⟩
    · right; right
      have hVEleven : v (i+1) = 11 := by omega
      have hVLNextOne : carry v (i+2) = 1 := by omega
      exact ⟨hVEleven, hQSeven, hPFourteen, hGammaOne,
        hVLNextOne, hQHNextZero, hPLNextOne⟩

theorem mirror_nine_column_transfer
    (v q p d : Nat → Nat) (V W i : Nat)
    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)
    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)
    (hWidth : V+1 = W)
    (hvq : ∀ j, j < W → nextColumns v V j = q j)
    (hqp : ∀ j, j < W → nextColumns q W j = p j)
    (hpd : ∀ j, j < W → nextColumns p W j = d j)
    (hiV : i < V) (hState : MirrorNineState v q p V W i)
    (hNine : v i = 9) :
    MirrorNineColumn v q p d V W i := by
  have hOriginal := hState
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
  have hDelay : extended v V (V-i) = 9 := by
    have h := folded_delay_update v V (i-1) hPreviousInRange hv.2.2.2.1
    rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h
    exact h
  have hEmission := folded_emission_overflow v V i hiV hvG
  rw [hvq i hiW, hNine, hVL, hDelay] at hEmission
  have hQNine : q i = 9 := by omega
  have hVLow := (folded_carry_transition v V i hiV hv.2.2.2.1).1
  rw [hNine, hVL] at hVLow
  have hVLNextOne : carry v (i+1) = 1 := by omega
  have hVHigh := (folded_carry_transition v V i hiV hv.2.2.2.1).2
  rw [hNine, hVH, hVR] at hVHigh
  have hVHBound := carry_bounded v V hv.2.2.1
    (V-(i+1)) (Nat.sub_le V (i+1))
  have hVHNextZero : carry v (V-(i+1)) = 0 := by omega
  have hQLow := (folded_carry_transition q W i hiW hq.2.2.2.1).1
  rw [hQNine, hQL] at hQLow
  have hQLNextZero : carry q (i+1) = 0 := by omega
  have hQHigh := (folded_carry_transition q W i hiW hq.2.2.2.1).2
  rw [hQNine, hQH, hWR] at hQHigh
  have hQHBound := carry_bounded q W hq.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hQHNextOne : carry q (W-(i+1)) = 1 := by omega
  have hQP := next_column_no_overflow q W i hiW hq.2.2.2.1 hqNG
  rw [hqp i hiW, hQNine, hQL, hQH, hQLNextZero, hWR, hQHNextOne] at hQP
  have hPNine : p i = 9 := by omega
  have hPLow := (folded_carry_transition p W i hiW hp.2.2.2.1).1
  rw [hPNine, hPL] at hPLow
  have hPLNextZero : carry p (i+1) = 0 := by omega
  have hPHigh := (folded_carry_transition p W i hiW hp.2.2.2.1).2
  rw [hPNine, hPH, hWR] at hPHigh
  have hPHBound := carry_bounded p W hp.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  have hPHNextOne : carry p (W-(i+1)) = 1 := by omega
  have hPD := next_column_no_overflow p W i hiW hp.2.2.2.1 hpNG
  rw [hpd i hiW, hPNine, hPL, hPH, hPLNextZero, hWR, hPHNextOne] at hPD
  have hDNine : d i = 9 := by omega
  have hNextPrevious : v ((i+1)-1) = 9 := by
    simpa only [Nat.add_sub_cancel] using hNine
  exact ⟨hNine, hQNine, hPNine, hDNine, hOriginal,
    hNextPrevious, hVLNextOne, hVHNextZero,
    hQLNextZero, hQHNextOne, hPLNextZero, hPHNextOne⟩

#print axioms first_fourteen_silent_nine_successor
#print axioms mirror_nine_column_transfer

end P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor
