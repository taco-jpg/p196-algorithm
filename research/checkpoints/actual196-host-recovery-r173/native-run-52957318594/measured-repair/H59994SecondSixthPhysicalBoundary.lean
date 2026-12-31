import P196.Actual196NongrowthAdjacency.H59994SecondSixthRows

/-! SOURCE_ONLY_UNCOMPILED. A physical-boundary refinement of the supplied
selected sixth row. The original history and its exact selected prefix are
retained. No additional predecessor, inverse row or occurrence is selected. -/
namespace P196.Actual196NongrowthAdjacency.H59994SecondSixthPhysicalBoundary
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open H59994SecondSixthRows
set_option autoImplicit false
set_option Elab.async false

def PhysicalBoundary
    (t W : Nat) (d e : Nat → Nat) (K mode X : Nat) : Prop :=
  (PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6=[1,7,7,2,1,X/2] ∧
    2≤columnSum e K 5 ∧ columnSum e K 5≤4) ∧
  mode=0 ∧ K=W ∧ 11≤K ∧ 11≤W ∧
  [DecimalDigits.carry (columnSum e K) 0,
    DecimalDigits.carry (columnSum e K) 1,
    DecimalDigits.carry (columnSum e K) 2,
    DecimalDigits.carry (columnSum e K) 3,
    DecimalDigits.carry (columnSum e K) 4,
    DecimalDigits.carry (columnSum e K) 5,
    DecimalDigits.carry (columnSum e K) 6]=[0,0,0,0,0,0,0] ∧
  DecimalDigits.carry (columnSum e K) (K-6)≤1 ∧
  X=2*columnSum e K 5+DecimalDigits.carry (columnSum e K) (K-6) ∧
  (K=11 → X=4 ∨ X=8) ∧
  (K=12 → X=4 ∨ X=6 ∨ X=8)

private theorem selected_width
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (h1 : q 1=7) (h2 : q 2=7) (h4 : q 4=1)
    (lo : 2≤q 5) (hi : q 5≤4) : 11≤K := by
  by_cases wide : 11≤K
  · exact wide
  · have choices : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · have reflected := ad.2.2.2.1 1 (by decide)
      change q 1=q 4 at reflected
      omega
    · have reflected := ad.2.2.2.1 1 (by decide)
      change q 1=q 5 at reflected
      omega
    · have reflected := ad.2.2.2.1 2 (by decide)
      change q 2=q 5 at reflected
      omega
    · have center := ad.2.2.2.2 4 (by decide) (by decide)
      omega
    · have reflected := ad.2.2.2.1 4 (by decide)
      change q 4=q 5 at reflected
      omega

theorem physical_boundary_forget
    (t W : Nat) (d e : Nat → Nat) (K mode X : Nat)
    (history : PhysicalBoundary t W d e K mode X) :
    PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6=[1,7,7,2,1,X/2] ∧
    2≤columnSum e K 5 ∧ columnSum e K 5≤4 := by
  exact history.1

theorem supplied_second_residual_physical_boundary
    (t W : Nat) (d e : Nat → Nat) (K mode X : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 4≤X) (hi : X≤9)
    (word : wordPrefix (columnSum d W) 6=[2,14,14,4,2,X]) :
    PhysicalBoundary t W d e K mode X := by
  have selected := supplied_second_residual_sixth t W d e K mode X
    history sourceRoom targetRoom lo hi word
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ history.1
  have chosen := selected.2.1
  have lowBound : 2≤q 5 := selected.2.2.1
  have highBound : q 5≤4 := selected.2.2.2
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) chosen
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) chosen
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) chosen
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) chosen
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) chosen
  change q 0=1 at h0
  change q 1=7 at h1
  change q 2=7 at h2
  change q 3=2 at h3
  change q 4=1 at h4
  have zero : DecimalDigits.carry q K=0 :=
    outer_small_no_overflow q K ad (by omega)
  have modeEq := history.2.2.2
  change DecimalDigits.carry q K=mode at modeEq
  have modeZero : mode=0 := modeEq.symm.trans zero
  have width := history.2.1
  change nextWidth q K=W at width
  have same : K=W := by simpa [nextWidth,zero] using width
  have wide : 11≤K := selected_width q K ad sourceRoom h1 h2 h4 lowBound highBound
  have low1 : DecimalDigits.carry q 1=0 := by
    change (q 0+0)/10=0
    rw [h0]
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+DecimalDigits.carry q 1)/10=0
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=0 := by
    change (q 2+DecimalDigits.carry q 2)/10=0
    rw [h2,low2]
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [h3,low3]
  have low5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [h4,low4]
  have low6 : DecimalDigits.carry q 6=0 := by
    change (q 5+DecimalDigits.carry q 5)/10=0
    rw [low5]
    omega
  have lower :
      [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
       DecimalDigits.carry q 2,DecimalDigits.carry q 3,
       DecimalDigits.carry q 4,DecimalDigits.carry q 5,
       DecimalDigits.carry q 6]=[0,0,0,0,0,0,0] := by
    change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=[0,0,0,0,0,0,0]
    rw [low1,low2,low3,low4,low5,low6]
  have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have current := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 5=X at current
  have join := history.2.2.1
  change (∀ i, i<W → nextColumns q K i=columnSum d W i) at join
  have emitted := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 zero
  rw [join 5 (by omega),current,low5,show K-1-5=K-6 by omega] at emitted
  have digitSmall : q 5<10 := by omega
  have bothSmall : q 5+DecimalDigits.carry q (K-6)<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt digitSmall,Nat.mod_eq_of_lt bothSmall] at emitted
  have balance : X=2*q 5+DecimalDigits.carry q (K-6) := by omega
  have atEleven : K=11 → X=4 ∨ X=8 := by
    intro equal
    have center := ad.2.2.2.2 5 (by omega) (by omega)
    have inner : DecimalDigits.carry q (K-6)=0 := by
      simpa only [show K-6=5 by omega] using low5
    omega
  have atTwelve : K=12 → X=4 ∨ X=6 ∨ X=8 := by
    intro equal
    have inner : DecimalDigits.carry q (K-6)=0 := by
      simpa only [show K-6=6 by omega] using low6
    omega
  exact ⟨selected,modeZero,same,wide,by omega,lower,bit,balance,atEleven,atTwelve⟩

#check PhysicalBoundary
#print axioms physical_boundary_forget
#print axioms supplied_second_residual_physical_boundary
end P196.Actual196NongrowthAdjacency.H59994SecondSixthPhysicalBoundary
