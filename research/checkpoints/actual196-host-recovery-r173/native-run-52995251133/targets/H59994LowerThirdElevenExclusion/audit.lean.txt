import P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
open P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
set_option autoImplicit false
set_option Elab.async false

example (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat) :
    P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.NoElevenPhysicalHistory t W d e K mode Y =
      (LowerThirdPhysicalBoundary t W d e K mode Y ∧
        (columnSum e K 2=3 → columnSum e K 4=2)) := by rfl

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[9,16,3,16,11]) :
    columnSum d W 5≤17 :=
  P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.actual_nine_sixteen_three_sixteen_eleven_sixth_bound t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.actual_nine_sixteen_three_sixteen_eleven_sixth_bound

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : NoElevenPhysicalHistory t W d e K mode Y) :
    LowerThirdPhysicalBoundary t W d e K mode Y :=
  P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.no_eleven_physical_forget t W d e K mode Y history

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.no_eleven_physical_forget

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : LowerThirdPhysicalBoundary t W d e K mode Y) :
    NoElevenPhysicalHistory t W d e K mode Y :=
  P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.refine_supplied_physical_history t W d e K mode Y history

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.refine_supplied_physical_history

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    NoElevenPhysicalHistory t W d e K mode Y :=
  P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.supplied_lower_third_no_eleven_history t W d e K mode Y history sourceRoom targetRoom lo hi word

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion.supplied_lower_third_no_eleven_history

