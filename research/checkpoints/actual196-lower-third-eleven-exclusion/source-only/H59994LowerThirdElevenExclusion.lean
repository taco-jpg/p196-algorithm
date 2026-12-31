import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary

/-! SOURCE_ONLY_UNCOMPILED.
The accepted original five-prefix row supplies the SAME actual predecessor.
Its fifth carry forces an upper bound on the sixth image, excluding both
physical profiles with third3/fifth11. No inverse query is evaluated. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
set_option autoImplicit false
set_option Elab.async false

macro "lowerThirdPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
  let declaration := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem sixth_image_bound (v m : Nat) (bound : v≤18) (bit : m≤1)
    (upper : (v+m)/10=1) : v%10+(v+m)%10≤17 := by
  omega

theorem actual_nine_sixteen_three_sixteen_eleven_sixth_bound
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[9,16,3,16,11]) :
    columnSum d W 5≤17 := by
  obtain ⟨e,K,old,_upper,_sourceRoom,member⟩ :=
    lowerThirdPrivate[previous_five] t W d room can
  have cached := lowerThirdPrivate[saved_predecessors]
    [9,16,3,16,11] [[4,18,1,8,5]] (by decide)
  rw [word,cached] at member
  have previousWord := List.mem_singleton.mp member
  let q := columnSum e K
  change wordPrefix q 5=[4,18,1,8,5] at previousWord
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) previousWord
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) previousWord
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) previousWord
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) previousWord
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) previousWord
  change q 0=4 at q0
  change q 1=18 at q1
  change q 2=1 at q2
  change q 3=8 at q3
  change q 4=5 at q4
  have ad : Admissible K q := canonical_admissible _ _ _ old.1
  have zero := NormalizationBridge.outer_small_no_overflow q K ad (by omega)
  have width := old.2.1
  change (if DecimalDigits.carry q K=0 then K else K+1)=W at width
  rw [if_pos zero] at width
  have roomK : 6≤K := by omega
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=0
    rw [q0,q1,q2,q3]
  have low5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [q4,low4]
  have target4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d W 4=11 at target4
  have image4 : nextColumns q K 4=11 :=
    (old.2.2.1 4 (by omega)).trans target4
  have index4 : K-1-4=K-5 := by omega
  have emit4 := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 zero
  rw [image4,index4,q4,low4] at emit4
  have cutBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have high5 : DecimalDigits.carry q (K-5)=1 := by omega
  have index5 : K-1-5=K-6 := by omega
  have reverse := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [index5,high5] at reverse
  have lastBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have bounded := sixth_image_bound (q 5) (DecimalDigits.carry q (K-6))
    (ad.2.2.1 5 (by omega)) lastBound reverse.symm
  have emit5 := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 zero
  have image5 : nextColumns q K 5=columnSum d W 5 := old.2.2.1 5 (by omega)
  rw [image5,index5,low5] at emit5
  rw [emit5]
  simpa only [Nat.add_zero] using bounded

#print axioms actual_nine_sixteen_three_sixteen_eleven_sixth_bound

private theorem lower_profile_split (i : Fin 12)
    (third : (physicalProfile i).source.getD 2 0=3) :
    (physicalProfile i).source.getD 4 0=2 ∨
      (physicalProfile i).source.take 5=[9,16,3,16,11] ∧
      (physicalProfile i).source.getD 5 0=18 := by
  have checked : ∀ j : Fin 12,
      (physicalProfile j).source.getD 2 0=3 →
      (physicalProfile j).source.getD 4 0=2 ∨
        (physicalProfile j).source.take 5=[9,16,3,16,11] ∧
        (physicalProfile j).source.getD 5 0=18 := by decide
  exact checked i third

def NoElevenPhysicalHistory
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat) : Prop :=
  LowerThirdPhysicalBoundary t W d e K mode Y ∧
  (columnSum e K 2=3 → columnSum e K 4=2)

theorem no_eleven_physical_forget
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : NoElevenPhysicalHistory t W d e K mode Y) :
    LowerThirdPhysicalBoundary t W d e K mode Y := by
  exact history.1

#print axioms no_eleven_physical_forget

theorem refine_supplied_physical_history
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : LowerThirdPhysicalBoundary t W d e K mode Y) :
    NoElevenPhysicalHistory t W d e K mode Y := by
  refine ⟨history,?_⟩
  intro third
  obtain ⟨old,wide,_targetWide,_opposite⟩ := history.1
  obtain ⟨i,_y,word,_low,_high,_nine,_three⟩ := history.2
  have thirdEq := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fifthEq := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have sixthEq := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum e K 2=(physicalProfile i).source.getD 2 0 at thirdEq
  change columnSum e K 4=(physicalProfile i).source.getD 4 0 at fifthEq
  change columnSum e K 5=(physicalProfile i).source.getD 5 0 at sixthEq
  have alternatives := lower_profile_split i (by omega)
  rcases alternatives with two | ⟨firstWord,high⟩
  · exact fifthEq.trans two
  · have firstFive := congrArg (fun xs : List Nat => xs.take 5) word
    change wordPrefix (columnSum e K) 5=(physicalProfile i).source.take 5 at firstFive
    have targetFive := firstFive.trans firstWord
    have bound := actual_nine_sixteen_three_sixteen_eleven_sixth_bound
      (t-1) K e (by omega) old.1.1 targetFive
    omega

#print axioms refine_supplied_physical_history

theorem supplied_lower_third_no_eleven_history
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    NoElevenPhysicalHistory t W d e K mode Y := by
  exact refine_supplied_physical_history t W d e K mode Y
    (supplied_lower_third_physical_boundary t W d e K mode Y
      history sourceRoom targetRoom lo hi word)

#print axioms supplied_lower_third_no_eleven_history

end P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
