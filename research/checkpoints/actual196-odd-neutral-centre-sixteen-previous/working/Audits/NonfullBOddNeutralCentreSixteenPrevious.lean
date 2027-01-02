import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious
namespace NonfullBOddNeutralCentreSixteenPreviousAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example  (L h : Nat) (v : Nat → Nat) : Prop :=
  ForcedSixteenPreviousBand L h v
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.ForcedSixteenPreviousBand.ForcedSixteenPreviousBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.ForcedSixteenPreviousBand.ForcedSixteenPreviousBand

example 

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
    (columnSum u (L-1) h=16 → ForcedSixteenPreviousBand L h v) :=
  supplied_nonfull_B_odd_neutral_sixteen_previous t L m h d e f g u v history odd eZero fTen
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.supplied_nonfull_B_odd_neutral_sixteen_previous.supplied_nonfull_B_odd_neutral_sixteen_previous
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.supplied_nonfull_B_odd_neutral_sixteen_previous.supplied_nonfull_B_odd_neutral_sixteen_previous
end NonfullBOddNeutralCentreSixteenPreviousAudit
