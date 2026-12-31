import P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
open P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
set_option autoImplicit false
set_option Elab.async false

example (y : Nat) (s l h : List Nat) :
    ThirdPhysicalProfile.mk y s l h = { y:=y,source:=s,low:=l,high:=h } := by rfl

example  :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.profileData = ( [
  ⟨2,[9,16,3,16,2,9],[0,0,1,0,1,0,0],[1,1,0,1,0,0,0]⟩,
  ⟨2,[9,16,3,16,2,18],[0,0,1,0,1,0,1],[1,1,0,1,0,1,0]⟩,
  ⟨2,[9,16,3,16,2,18],[0,0,1,0,1,0,1],[1,1,0,1,0,1,1]⟩,
  ⟨2,[9,16,3,16,11,18],[0,0,1,0,1,1,1],[1,1,0,1,1,1,0]⟩,
  ⟨2,[9,16,3,16,11,18],[0,0,1,0,1,1,1],[1,1,0,1,1,1,1]⟩,
  ⟨3,[9,16,3,16,2,9],[0,0,1,0,1,0,0],[1,1,0,1,0,1,1]⟩,
  ⟨2,[9,16,12,7,2,9],[0,0,1,1,0,0,0],[1,1,1,0,0,0,0]⟩,
  ⟨2,[9,16,12,7,2,18],[0,0,1,1,0,0,1],[1,1,1,0,0,1,0]⟩,
  ⟨2,[9,16,12,7,2,18],[0,0,1,1,0,0,1],[1,1,1,0,0,1,1]⟩,
  ⟨2,[9,16,12,7,11,18],[0,0,1,1,0,1,1],[1,1,1,0,1,1,0]⟩,
  ⟨2,[9,16,12,7,11,18],[0,0,1,1,0,1,1],[1,1,1,0,1,1,1]⟩,
  ⟨3,[9,16,12,7,2,9],[0,0,1,1,0,0,0],[1,1,1,0,0,1,1]⟩]) := by rfl

example (i : Fin 12)  :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.physicalProfile i = (
  profileData.getD i.val ⟨0,[],[],[]⟩) := by rfl

example (q : Nat → Nat)  :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.LowerSix q = (
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5,DecimalDigits.carry q 6]) := by rfl

example (q : Nat → Nat) (K : Nat)  :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.UpperSix q K = (
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
   DecimalDigits.carry q (K-6)]) := by rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)  :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.LowerThirdPhysicalBoundary t W d e K mode Y = (
  ((PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19) ∧
  ∃ i : Fin 12, (physicalProfile i).y=Y ∧
    wordPrefix (columnSum e K) 6=(physicalProfile i).source ∧
    LowerSix (columnSum e K)=(physicalProfile i).low ∧
    UpperSix (columnSum e K) K=(physicalProfile i).high ∧
    (columnSum e K 5=9 → 12≤K) ∧
    (Y=3 → 13≤K ∧ 14≤W)) := by rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : LowerThirdPhysicalBoundary t W d e K mode Y) :
    (PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19 := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.lower_third_physical_forget t W d e K mode Y history

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.lower_third_physical_forget

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    LowerThirdPhysicalBoundary t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.supplied_lower_third_physical_boundary t W d e K mode Y history sourceRoom targetRoom lo hi word

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary.supplied_lower_third_physical_boundary

