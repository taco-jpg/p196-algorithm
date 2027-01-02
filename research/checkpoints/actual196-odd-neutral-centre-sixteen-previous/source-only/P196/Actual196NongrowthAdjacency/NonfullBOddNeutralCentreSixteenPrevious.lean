import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
import P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic

/-! SOURCE_ONLY_UNCOMPILED. The complete existing centre-band result stays first.
Only the surviving U-centre16 arm is restricted; the U-centre7 arm remains. -/
namespace P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
open P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def ForcedSixteenPreviousBand (L h : Nat) (v : Nat → Nat) : Prop :=
  columnSum v (L-2) (h-1)=6 ∧
  columnSum v (L-2) (h-2)=9 ∧
  columnSum v (L-2) (h-3)=13 ∧
  carry (columnSum v (L-2)) (h-2)=1 ∧
  carry (columnSum v (L-2)) (h-1)=1 ∧
  carry (columnSum v (L-2)) h=0 ∧
  carry (columnSum v (L-2)) (h+1)=0 ∧
  carry (columnSum v (L-2)) (h+2)=1

theorem supplied_nonfull_B_odd_neutral_sixteen_previous

    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    ((((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    ForcedNeutralOuterBand L h d e f g u) ∧
    (columnSum u (L-1) h=16 → ForcedSixteenPreviousBand L h v) := by
  have retained := supplied_nonfull_B_odd_neutral_next_band
    t L m h d e f g u v history odd eZero fTen
  refine ⟨retained,?_⟩
  intro uSixteen
  let U := columnSum u (L-1)
  let V := columnSum v (L-2)
  have adU : Admissible (L-1) U := canonical_admissible _ u (L-1) history.fourth
  have adV : Admissible (L-2) V := canonical_admissible _ v (L-2) history.fifth
  have hLarge : 8≤h := by
    have := history.gap
    have := history.width_bound
    omega
  have oneNext : h-1+1=h := by omega
  have twoNext : h-2+1=h-1 := by omega
  have threeNext : h-3+1=h-2 := by omega
  have uThree : U (h-2)=3 := by
    exact retained.2.2.2.2.2.2.2.2.1
  have uCentral : U (h-1)=16 := by
    have same := adU.2.2.2.1 (h-1) (by omega)
    rw [show L-1-1-(h-1)=h by omega] at same
    exact same.trans uSixteen
  have vParity : V (h-1)%2=0 :=
    adV.2.2.2.2 (h-1) (by omega) (by omega)
  have vRightOne : V h=V (h-2) := by
    have same := adV.2.2.2.1 (h-2) (by omega)
    rw [show L-2-1-(h-2)=h by omega] at same
    exact same.symm
  have vRightTwo : V (h+1)=V (h-3) := by
    have same := adV.2.2.2.1 (h-3) (by omega)
    rw [show L-2-1-(h-3)=h+1 by omega] at same
    exact same.symm
  have previous : carry V (h-2)=(V (h-3)+carry V (h-3))/10 := by
    have value : carry V ((h-3)+1)=(V (h-3)+carry V (h-3))/10 := by rfl
    simpa only [threeNext] using value
  have ordinary : carry V (h-1)=(V (h-2)+carry V (h-2))/10 := by
    have value : carry V ((h-2)+1)=(V (h-2)+carry V (h-2))/10 := by rfl
    simpa only [twoNext] using value
  have central : carry V h=(V (h-1)+carry V (h-1))/10 := by
    have value : carry V ((h-1)+1)=(V (h-1)+carry V (h-1))/10 := by rfl
    simpa only [oneNext] using value
  have reflected : carry V (h+1)=(V (h-2)+carry V h)/10 := by
    rw [carry,vRightOne]
  have outer : carry V (h+2)=(V (h-3)+carry V (h+1))/10 := by
    change carry V ((h+1)+1)=(V (h-3)+carry V (h+1))/10
    rw [carry,vRightTwo]
  have first := next_column_overflow_interior V (L-2) (h-1)
    (by omega) (by omega) adV.2.2.2.1 history.fifth_mode
  rw [history.fifth_columns (h-1) (by omega),uCentral,oneNext,
    show L-2-(h-1)+1=h+1 by omega,
    show L-2-(h-1)=h by omega,
    show h-1-1=h-2 by omega] at first
  have second := next_column_overflow_interior V (L-2) (h-2)
    (by omega) (by omega) adV.2.2.2.1 history.fifth_mode
  rw [history.fifth_columns (h-2) (by omega),uThree,twoNext,
    show L-2-(h-2)+1=h+2 by omega,
    show L-2-(h-2)=h+1 by omega,
    show h-2-1=h-3 by omega] at second
  have forced := sixteen_three_forces_six_nine_thirteen
    (V (h-1)) (V (h-2)) (V (h-3))
    (carry V (h-3)) (carry V (h-2)) (carry V (h-1))
    (carry V h) (carry V (h+1)) (carry V (h+2))
    (adV.2.2.1 (h-1) (by omega))
    (adV.2.2.1 (h-2) (by omega))
    (adV.2.2.1 (h-3) (by omega))
    (carry_bounded V (L-2) adV.2.2.1 (h-3) (by omega))
    vParity previous ordinary central reflected outer first second
  exact forced

end P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.ForcedSixteenPreviousBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.supplied_nonfull_B_odd_neutral_sixteen_previous
