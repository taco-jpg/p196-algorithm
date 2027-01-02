import P196.Direct196Nongrowth.ActualThreeElevenThirdBound

/- SOURCE_ONLY_UNCOMPILED.
Actual3/2 is excluded after four steps using SAME actual3/2 ->6/4 ->12/9
ancestry. No enumeration or generic-row substitution is used.
The public n3/6 predecessor helper is a literal authorized interface extraction
from c2e5bb92474a96baf51cda811bdd5919927d391a, with the private modifier removed.
It is needed because that private declaration cannot be imported. This helper
is not credited as a new mathematical result. All new Lean and axiom queries
remain UNRUN until separately verified.
-/
namespace Direct196Nongrowth.ActualThreeTwoExcluded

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
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Direct196Nongrowth.ActualThreeElevenThirdBound

theorem actual_three_six_half_predecessor
    (s K n b : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=2*n)
    (second : columnSum v K 1=b)
    (modes : n=3 ∨ n=6) (small : n=3 → b<5) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=n ∧
      carry (columnSum w K) 1=0 ∧ carry (columnSum w K) (K-1)=0 ∧
      carry (columnSum w K) 2=0 ∧
      b=2*columnSum w K 1+carry (columnSum w K) (K-2) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowZero : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega)
      admissible.2.2.2.1
    have headOrdinary := headCell.1
    change carry q 1=q 0/10 at headOrdinary
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=2*n :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,lowZero] at headEmission
    have headHalf : q 0=n := by omega
    have lowOne : carry q 1=0 := by omega
    have highOne : carry q (K-1)=0 := by omega
    have secondCell := folded_carry_transition q K 1 (by omega)
      admissible.2.2.2.1
    have secondOrdinary := secondCell.1
    have secondReflected := secondCell.2
    rw [show K-1-1=K-2 by omega,highOne] at secondReflected
    have lowTwo : carry q 2=0 := by
      rw [lowOne] at secondOrdinary
      omega
    have secondMap : nextColumns q K 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,highOne,lowOne,lowTwo]
      at secondEmission
    exact ⟨w,before,edge,flat,headHalf,lowOne,highOne,lowTwo,by omega⟩
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have firstRoom : 1<J := by omega
    have lastRoom : J-1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=2*n := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have smallHead : q 0=9+2*n ∧ n=3 := by
      rcases modes with three | six <;> omega
    have smallBound : b<5 := small smallHead.2
    have symmetry : q (J-1)=q 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have secondMap : nextColumns q J 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 firstRoom growing
    simp only [extended,if_pos lastRoom,output] at secondEmission
    rw [secondMap,symmetry,smallHead.1] at secondEmission
    omega

theorem actual_twelve_nine_third_modes
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=12)
    (second : columnSum v K 1=9) :
    columnSum v K 2=16 ∨ columnSum v K 2=17 := by
  obtain ⟨w,wCan,wEdge,wFlat,wHead,wLowOne,wRefOne,wLowTwo,wEquation⟩ :=
    actual_three_six_half_predecessor s K 6 9 v (by omega)
      canonical room head second (Or.inr rfl) (by intro impossible; omega)
  let q := columnSum w K
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecond : q 1=4 := by omega
  have wRefTwo : carry q (K-2)=1 := by omega
  obtain ⟨u,uCan,uEdge,uFlat,uHead,uLowOne,uRefOne,uLowTwo,uEquation⟩ :=
    actual_three_six_half_predecessor (s-1) K 3 4 w (by omega)
      wCan room wHead wSecond (Or.inl rfl) (by intro _; decide)
  let p := columnSum u K
  have uSecondBit := uEdge.carry_bounds (K-2) (by omega)
  have uSecond : p 1=2 := by omega
  have uRefTwo : carry p (K-2)=0 := by omega
  have uThirdLower := actual_three_two_third_ge_nine (s-2) K u (by omega)
    (by simpa only [show s-1-1=s-2 by omega] using uCan)
    room uHead uSecond
  have uAd : Admissible K p :=
    NormalizationBridge.canonical_admissible _ _ _ uCan
  have wAd : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have uReflected := (folded_carry_transition p K 2 (by omega) uAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,uRefTwo] at uReflected
  have uThird : p 2=9 := by omega
  have uRefThree : carry p (K-3)=0 := by omega
  have uMap : nextColumns p K 2=q 2 := uEdge.columns 2 (by omega)
  have uEmission := folded_emission_no_overflow p K 2 (by omega) uAd.2.2.2.1 uFlat
  rw [show K-1-2=K-3 by omega,uMap,uLowTwo,uThird,uRefThree] at uEmission
  have wThird : q 2=18 := by omega
  have wRefThreeBound := wEdge.carry_bounds (K-3) (by omega)
  have wMap : nextColumns q K 2=columnSum v K 2 := wEdge.columns 2 (by omega)
  have wEmission := folded_emission_no_overflow q K 2 (by omega) wAd.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,wMap,wLowTwo,wThird] at wEmission
  omega

theorem actual_three_two_excluded
    (s K : Nat) (v : Nat → Nat) (time : 4≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=2) :
    False := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 (s-1+1)=orbit 196 s
    rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,digits⟩
  · subst J
    let q := columnSum w K
    have ad : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have initial : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega) ad.2.2.2.1
    have headOrdinary := headCell.1
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=3 :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega) ad.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,initial] at headEmission
    have one : q 0=1 := by omega
    have lowOne : carry q 1=0 := by omega
    have farOne : carry q (K-1)=1 := by omega
    have actualBound :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (s-1) w K before one
    have secondBound : q 1≤10 := actualBound.1
    have secondBit := edge.carry_bounds (K-2) (by omega)
    have secondCells := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show K-1-1=K-2 by omega,farOne] at secondReflected
    have secondMap : nextColumns q K 1=2 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    omega
  · subst K
    let q := columnSum w J
    have ad : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have secondRoom : 1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=3 := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := ad.2.2.1 0 positive
    have farOne := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive ad.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have twelve : q 0=12 := by omega
    have lowOne : carry q 1=1 := by
      change (q 0+0)/10=1
      rw [twelve]
      decide
    have secondBound := ad.2.2.1 1 secondRoom
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have secondCells := folded_carry_transition q J 1 secondRoom ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show J-1-1=J-2 by omega] at secondReflected
    have delayOne := folded_delay_update q J 0 positive ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [twelve] at delayOne
    have secondMap : nextColumns q J 1=2 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have nine : q 1=9 ∧ carry q 2=1 ∧ carry q (J-2)=0 := by omega
    have sourceRoom : 3≤J := by
      by_contra small
      have two : J=2 := by omega
      have symmetry := ad.2.2.2.1 1 secondRoom
      rw [show J-1-1=0 by omega,nine.1,twelve] at symmetry
      omega
    have sourceModes := actual_twelve_nine_third_modes (s-1) J w (by omega)
      before sourceRoom twelve nine.1
    have sourceReflected := (folded_carry_transition q J 2 (by omega)
      ad.2.2.2.1).2
    rw [show J-1-2=J-3 by omega,nine.2.2] at sourceReflected
    rcases sourceModes with sixteen | seventeen <;> omega

end Direct196Nongrowth.ActualThreeTwoExcluded
