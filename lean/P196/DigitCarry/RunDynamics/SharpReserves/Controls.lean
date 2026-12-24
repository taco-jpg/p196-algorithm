import P196.DigitCarry.RunDynamics.SharpReserves.Family
import P196.DigitCarry.RunDynamics.BandBudgets.Controls

/-! Source sharpness controls, checked by the kernel and linked to actual
canonical integers. These finite identities are not horizon experiments. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory Lychrel196

def exceptionFour : List Nat := [1,16,4,4,4,4,4,4,16,1]
def exceptionFourFirst : List Nat := [3,12,9,8,8,8,8,9,12,3]
def exceptionFourSecond : List Nat := [7,4,9,17,16,16,17,9,4,7]
def exceptionFourteen : List Nat := [1,2,14,14,14,14,14,14,2,1]
def exceptionFourteenFirst : List Nat := [2,5,9,10,10,10,10,9,5,2]
def exceptionFourteenSecond : List Nat := [4,11,9,1,2,2,1,9,11,4]

theorem exception_valid : WordValid exceptionFour ∧ WordValid exceptionFourteen := by
  unfold WordValid exceptionFour exceptionFourteen
  decide +kernel

theorem exception_rows :
    rowTrace exceptionFour 1=exceptionFourFirst ∧ rowTrace exceptionFour 2=exceptionFourSecond ∧
    rowTrace exceptionFourteen 1=exceptionFourteenFirst ∧
      rowTrace exceptionFourteen 2=exceptionFourteenSecond := by decide +kernel

theorem exception_clocks :
    clockAt (rowOf exceptionFour) 10 0=0 ∧ clockAt (rowOf exceptionFour) 10 1=0 ∧
      clockAt (rowOf exceptionFourteen) 10 0=0 ∧ clockAt (rowOf exceptionFourteen) 10 1=0 := by
  decide +kernel

theorem exception_bands : Band (rowOf exceptionFour) 2 8 4 ∧
    Band (rowOf exceptionFourteen) 2 8 14 := by
  have h : ∀i : Fin 10,2≤i.val→i.val<8→rowOf exceptionFour i=4 ∧ rowOf exceptionFourteen i=14 := by
    decide +kernel
  exact ⟨fun i hi hj=>(h ⟨i,by omega⟩ hi hj).1,fun i hi hj=>(h ⟨i,by omega⟩ hi hj).2⟩

theorem exception_four_actual :
    ∃n d e,0<n ∧ Canonical n d 10 ∧
      (∀i,i<10→columnSum d 10 i=rowOf exceptionFour i) ∧
      Canonical (orbit n 2) e 10 ∧ columnSum e 10 3=17 ∧ columnSum e 10 6=17 ∧
      F (F 4)=16 ∧ columnSum e 10 3≠F (F 4) ∧ columnSum e 10 6≠F (F 4) := by
  obtain ⟨hn,hcan,hrep⟩:=wordSeed_realization exceptionFour exception_valid.1
  obtain ⟨e,he,hout⟩:=iterPairs_representation (wordSeed exceptionFour)
    (realizingDigit (rowOf exceptionFour) 10) (rowOf exceptionFour) 10 2 hcan hrep
  have hw : (iterPairs (rowOf exceptionFour) 10 2).1=10 := by decide +kernel
  rw [hw] at he hout
  have h3 : columnSum e 10 3=17 := by rw [hout 3 (by decide)]; decide +kernel
  have h6 : columnSum e 10 6=17 := by rw [hout 6 (by decide)]; decide +kernel
  refine ⟨wordSeed exceptionFour,realizingDigit (rowOf exceptionFour) 10,e,hn,hcan,hrep,he,h3,h6,
    by decide,?_,?_⟩ <;> simp only [h3,h6] <;> decide

theorem exception_fourteen_actual :
    ∃n d e,0<n ∧ Canonical n d 10 ∧
      (∀i,i<10→columnSum d 10 i=rowOf exceptionFourteen i) ∧
      Canonical (orbit n 2) e 10 ∧ columnSum e 10 3=1 ∧ columnSum e 10 6=1 ∧
      F (F 14)=2 ∧ columnSum e 10 3≠F (F 14) ∧ columnSum e 10 6≠F (F 14) := by
  obtain ⟨hn,hcan,hrep⟩:=wordSeed_realization exceptionFourteen exception_valid.2
  obtain ⟨e,he,hout⟩:=iterPairs_representation (wordSeed exceptionFourteen)
    (realizingDigit (rowOf exceptionFourteen) 10) (rowOf exceptionFourteen) 10 2 hcan hrep
  have hw : (iterPairs (rowOf exceptionFourteen) 10 2).1=10 := by decide +kernel
  rw [hw] at he hout
  have h3 : columnSum e 10 3=1 := by rw [hout 3 (by decide)]; decide +kernel
  have h6 : columnSum e 10 6=1 := by rw [hout 6 (by decide)]; decide +kernel
  refine ⟨wordSeed exceptionFourteen,realizingDigit (rowOf exceptionFourteen) 10,e,hn,hcan,hrep,he,h3,h6,
    by decide,?_,?_⟩ <;> simp only [h3,h6] <;> decide

/-- The fixed-width emitted word is symmetric, but its integer 10 is not.
The positive outer coefficient cannot be dropped from the canonical claim. -/
theorem zero_outer_caveat :
    carry (rowOf [0,1,0]) 3=0 ∧
      (List.range 3).map (output (rowOf [0,1,0]))=[0,1,0] ∧
      [0,1,0].reverse=[0,1,0] ∧
      value (output (rowOf [0,1,0])) 3=10 ∧ ¬Palindrome 10 := by decide +kernel

/-- Symbolic corollaries, not reruns of the source's 1000-step diagnostics. -/
theorem displayed_thousand_step_reserves : reserveFast 1000+1=1501 ∧ reserveSix 1000+1=1668 := by
  decide +kernel

theorem displayed_family_horizons :
    (∀t,t≤1001→¬Palindrome (orbit (familyNumber 6 1501) t)) ∧
      (∀t,t≤1001→¬Palindrome (orbit (familyNumber 2 1668) t)) :=
  ⟨(family_fast_horizon 1501 1000 (by decide)).2,(family_six_horizon 1668 1000 (by decide)).2⟩

end PaperSharpReserves
