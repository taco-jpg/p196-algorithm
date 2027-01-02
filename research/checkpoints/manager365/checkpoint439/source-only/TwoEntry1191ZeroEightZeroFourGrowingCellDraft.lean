import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

/- SOURCE_ONLY_UNCOMPILED. Exact growing-cell port correction for the same
retained tau1 continuation. No new raw caller assumption or excluded mode is
claimed by this partial source. Both earlier informal fourth-value lists are
withdrawn; the actual ordinary inlet is retained explicitly. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourTenIncoming

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem actual_canonical_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) :
    ∃ (w : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w J ∧ SameIncomingDigits w v J K := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  exact ⟨w,J,before,canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation⟩

private theorem actual_one_two_nine_fourth_lower
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=1) (second : columnSum v K 1=2)
    (third : columnSum v K 2=9) :
    7≤columnSum v K 3 := by
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := vAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨a,J,aCanonical,aEdge⟩ :=
    actual_canonical_previous s K v time canonical
  let A := columnSum a J
  have aAd : Admissible J A :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have positive : 0<A 0 := aAd.2.1
  have nonzero : carry A J≠0 := by
    intro flat
    have width : J=K := by
      simpa only [nextWidth,flat,if_true] using aEdge.width
    have zero := actual_flat_cell A J 0 1 aAd (by omega) flat
      ((aEdge.columns 0 (by omega)).trans head)
    have initial : carry A 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    omega
  have bounded := aEdge.carry_bounds J (Nat.le_refl _)
  have grow : carry A J=1 := by omega
  have width : J+1=K := by
    simpa only [nextWidth,nonzero,if_false] using aEdge.width
  have zero := actual_grow_cell A J 0 1 aAd (by omega) grow
    ((aEdge.columns 0 (by omega)).trans head)
  have one := actual_grow_cell A J 1 2 aAd (by omega) grow
    ((aEdge.columns 1 (by omega)).trans second)
  have two := actual_grow_cell A J 2 9 aAd (by omega) grow
    ((aEdge.columns 2 (by omega)).trans third)
  have three := actual_grow_cell A J 3 (V 3) aAd (by omega) grow
    (aEdge.columns 3 (by omega))
  have initial : carry A 0=0 := rfl
  have terminal : extended A J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : A 0=10 ∧ carry A 1=1 ∧
      extended A J (J-1)=carry A (J-1) := by omega
  have secondModes :
      (A 1=1 ∧ carry A 2=0 ∧ carry A (J-1)=0 ∧
        extended A J (J-2)=1+carry A (J-2)) ∨
      (A 1=10 ∧ carry A 2=1 ∧ carry A (J-1)=1 ∧
        extended A J (J-2)=carry A (J-2)) := by omega
  have delayLower : 7≤extended A J (J-3) := by
    rcases secondModes with low | high <;> omega
  change 7≤V 3
  omega

theorem growing_fourteen_fourth_ports
    (q : Nat → Nat) (K : Nat) (admissible : Admissible K q)
    (room : 4≤K) (growing : carry q K=1)
    (third : q 2=8+9*carry q (K-2))
    (ordinaryThird : carry q 3=carry q (K-2))
    (delayThird : extended q K (K-3)+carry q (K-2)=8+carry q (K-3))
    (fourthMap : nextColumns q K 3=14) :
    (q 2=8+9*carry q (K-2) ∧
      carry q 3=carry q (K-2) ∧
      extended q K (K-3)+carry q (K-2)=8+carry q (K-3)) ∧
    q 3=6+9*carry q (K-3) ∧
    carry q 4=carry q (K-3) ∧
    extended q K (K-4)+carry q (K-3)=6+carry q (K-4) ∧
    extended q K (K-4)=6-carry q (K-3)+carry q (K-4) ∧
    5≤extended q K (K-4) := by
  have deltaBound := carry_bounded q K admissible.2.2.1 (K-2) (by omega)
  have fourth := actual_grow_cell q K 3 14 admissible (by omega)
    growing fourthMap
  rcases fourth with ⟨aBound,loBound,hiBound,loNextBound,hiNextBound,
    ordinary,reflected,delayed,emitted⟩
  have coefficient : q 3=6+9*carry q (K-3) := by omega
  have ordinaryFourth : carry q 4=carry q (K-3) := by omega
  have delayBalance :
      extended q K (K-4)+carry q (K-3)=6+carry q (K-4) := by omega
  have delayExact :
      extended q K (K-4)=6-carry q (K-3)+carry q (K-4) := by omega
  have delayLower : 5≤extended q K (K-4) := by omega
  exact ⟨⟨third,ordinaryThird,delayThird⟩,coefficient,ordinaryFourth,
    delayBalance,delayExact,delayLower⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighExcluded
