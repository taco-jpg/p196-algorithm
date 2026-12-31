import P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns

/-! SOURCE_ONLY_UNCOMPILED. Same supplied lower-third history, exact physical
carry boundary. Twelve finite carry profiles reuse the accepted sixteen
lower-sixth rows and the accepted opposite-column exclusion; no predecessor
classifier or existing proof is evaluated again. The source9 case has
width at least12; target parameterY=3 forces source width at least13.
Original witnesses, maps, clocks, membership and modes remain retained. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
open P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure ThirdPhysicalProfile where
  y : Nat
  source : List Nat
  low : List Nat
  high : List Nat
deriving DecidableEq

def profileData : List ThirdPhysicalProfile := [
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
  ⟨3,[9,16,12,7,2,9],[0,0,1,1,0,0,0],[1,1,1,0,0,1,1]⟩]

def physicalProfile (i : Fin 12) : ThirdPhysicalProfile :=
  profileData.getD i.val ⟨0,[],[],[]⟩

def LowerSix (q : Nat → Nat) : List Nat :=
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5,DecimalDigits.carry q 6]

def UpperSix (q : Nat → Nat) (K : Nat) : List Nat :=
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
   DecimalDigits.carry q (K-6)]

def LowerThirdPhysicalBoundary
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat) : Prop :=
  ((PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19) ∧
  ∃ i : Fin 12, (physicalProfile i).y=Y ∧
    wordPrefix (columnSum e K) 6=(physicalProfile i).source ∧
    LowerSix (columnSum e K)=(physicalProfile i).low ∧
    UpperSix (columnSum e K) K=(physicalProfile i).high ∧
    (columnSum e K 5=9 → 12≤K) ∧
    (Y=3 → 13≤K ∧ 14≤W)

private theorem profile_low_checked (i : Fin 12) :
    LowerSix (fun j => (physicalProfile i).source.getD j 0)=(physicalProfile i).low := by
  have checked : ∀ k : Fin 12,
      LowerSix (fun j => (physicalProfile k).source.getD j 0)=(physicalProfile k).low := by decide
  exact checked i

private theorem profile_high_checked (i : Fin 12) (j : Fin 6) :
    ((physicalProfile i).source.getD j.val 0+
      (physicalProfile i).high.getD (j.val+1) 0)/10=
      (physicalProfile i).high.getD j.val 0 := by
  have checked : ∀ a : Fin 12, ∀ b : Fin 6,
      ((physicalProfile a).source.getD b.val 0+
        (physicalProfile a).high.getD (b.val+1) 0)/10=
        (physicalProfile a).high.getD b.val 0 := by decide
  exact checked i j

private theorem profile_high_eta (i : Fin 12) :
    [(physicalProfile i).high.getD 0 0,(physicalProfile i).high.getD 1 0,
     (physicalProfile i).high.getD 2 0,(physicalProfile i).high.getD 3 0,
     (physicalProfile i).high.getD 4 0,(physicalProfile i).high.getD 5 0,
     (physicalProfile i).high.getD 6 0]=(physicalProfile i).high := by
  have checked : ∀ a : Fin 12,
      [(physicalProfile a).high.getD 0 0,(physicalProfile a).high.getD 1 0,
       (physicalProfile a).high.getD 2 0,(physicalProfile a).high.getD 3 0,
       (physicalProfile a).high.getD 4 0,(physicalProfile a).high.getD 5 0,
       (physicalProfile a).high.getD 6 0]=(physicalProfile a).high := by decide
  exact checked i

private theorem profile_three (i : Fin 12) (y : (physicalProfile i).y=3) :
    (physicalProfile i).low.getD 6 0=0 ∧
    (physicalProfile i).high.getD 5 0=1 ∧
    (physicalProfile i).high.getD 6 0=1 := by
  have checked : ∀ a : Fin 12, (physicalProfile a).y=3 →
      (physicalProfile a).low.getD 6 0=0 ∧
      (physicalProfile a).high.getD 5 0=1 ∧
      (physicalProfile a).high.getD 6 0=1 := by decide
  exact checked i y


private theorem select_profile
    (Y : Nat) (s : List Nat) (m : Fin 2) (lo : 2≤Y) (hi : Y≤3)
    (member : s∈lowerThirdGrowingRows Y)
    (opposite : s.getD 2 0+s.getD 3 0=19)
    (emission : Y+9=
      (s.getD 5 0+DecimalDigits.carry (fun j => s.getD j 0) 5)%10+
      (s.getD 4 0+(s.getD 5 0+m.val)/10)%10) :
    ∃ i : Fin 12, (physicalProfile i).y=Y ∧
      s=(physicalProfile i).source ∧ m.val=(physicalProfile i).high.getD 6 0 := by
  let indices : List (Fin 12) := [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,⟨7,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨11,by decide⟩]
  have checked : ∀ y : Fin 2, ∀ m : Fin 2,
      (lowerThirdGrowingRows (y.val+2)).all (fun row =>
        decide (row.getD 2 0+row.getD 3 0=19 →
          (y.val+2)+9=
            (row.getD 5 0+DecimalDigits.carry (fun j => row.getD j 0) 5)%10+
            (row.getD 4 0+(row.getD 5 0+m.val)/10)%10 →
          indices.any (fun i => decide ((physicalProfile i).y=y.val+2 ∧
            row=(physicalProfile i).source ∧
            m.val=(physicalProfile i).high.getD 6 0))=true))=true := by decide
  have selected : indices.any (fun i => decide ((physicalProfile i).y=Y ∧
      s=(physicalProfile i).source ∧ m.val=(physicalProfile i).high.getD 6 0))=true := by
    have choices : Y=2 ∨ Y=3 := by omega
    rcases choices with rfl | rfl
    · have result := of_decide_eq_true
        ((List.all_eq_true.mp (checked ⟨0,by decide⟩ m)) s member)
      exact result opposite emission
    · have result := of_decide_eq_true
        ((List.all_eq_true.mp (checked ⟨1,by decide⟩ m)) s member)
      exact result opposite emission
  obtain ⟨i,_listed,equalities⟩ := List.any_eq_true.mp selected
  exact ⟨i,of_decide_eq_true equalities⟩

private theorem actual_profile_ports
    (q : Nat → Nat) (K Y : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (lo : 2≤Y) (hi : Y≤3)
    (member : wordPrefix q 6∈lowerThirdGrowingRows Y)
    (opposite : q 2+q 3=19)
    (current5 : nextColumns q K 5=Y+9) :
    ∃ i : Fin 12, (physicalProfile i).y=Y ∧
      wordPrefix q 6=(physicalProfile i).source ∧
      LowerSix q=(physicalProfile i).low ∧
      UpperSix q K=(physicalProfile i).high := by
  have cutBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have bit : DecimalDigits.carry q (K-6)<2 := by omega
  have r5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at r5
  have delay := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega] at delay
  have emission := folded_emission_overflow q K 5 (by omega) mode
  rw [current5,delay,r5] at emission
  change Y+9=
    ((wordPrefix q 6).getD 5 0+
      DecimalDigits.carry (fun j => (wordPrefix q 6).getD j 0) 5)%10+
    ((wordPrefix q 6).getD 4 0+
      ((wordPrefix q 6).getD 5 0+DecimalDigits.carry q (K-6))/10)%10 at emission
  obtain ⟨i,yEq,wordEq,cut⟩ := select_profile Y (wordPrefix q 6)
    ⟨DecimalDigits.carry q (K-6),bit⟩ lo hi member opposite emission
  change DecimalDigits.carry q (K-6)=(physicalProfile i).high.getD 6 0 at cut
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) wordEq
  change q 0=(physicalProfile i).source.getD 0 0 at q0
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) wordEq
  change q 1=(physicalProfile i).source.getD 1 0 at q1
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) wordEq
  change q 2=(physicalProfile i).source.getD 2 0 at q2
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) wordEq
  change q 3=(physicalProfile i).source.getD 3 0 at q3
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordEq
  change q 4=(physicalProfile i).source.getD 4 0 at q4
  have q5 := congrArg (fun xs : List Nat => xs.getD 5 0) wordEq
  change q 5=(physicalProfile i).source.getD 5 0 at q5
  have low : LowerSix q=(physicalProfile i).low := by
    simpa only [LowerSix,DecimalDigits.carry,q0,q1,q2,q3,q4,q5]
      using profile_low_checked i
  have high5 : DecimalDigits.carry q (K-5)=(physicalProfile i).high.getD 5 0 := by
    rw [q5,cut] at r5
    exact r5.trans (profile_high_checked i ⟨5,by decide⟩)

  have r4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at r4
  have high4 : DecimalDigits.carry q (K-4)=(physicalProfile i).high.getD 4 0 := by
    rw [q4,high5] at r4
    exact r4.trans (profile_high_checked i ⟨4,by decide⟩)

  have r3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega] at r3
  have high3 : DecimalDigits.carry q (K-3)=(physicalProfile i).high.getD 3 0 := by
    rw [q3,high4] at r3
    exact r3.trans (profile_high_checked i ⟨3,by decide⟩)

  have r2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega] at r2
  have high2 : DecimalDigits.carry q (K-2)=(physicalProfile i).high.getD 2 0 := by
    rw [q2,high3] at r2
    exact r2.trans (profile_high_checked i ⟨2,by decide⟩)

  have r1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega] at r1
  have high1 : DecimalDigits.carry q (K-1)=(physicalProfile i).high.getD 1 0 := by
    rw [q1,high2] at r1
    exact r1.trans (profile_high_checked i ⟨1,by decide⟩)

  have r0 := (folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2
  rw [show K-1-0=K-1 by omega] at r0
  have high0 : DecimalDigits.carry q (K-0)=(physicalProfile i).high.getD 0 0 := by
    rw [q0,high1] at r0
    exact r0.trans (profile_high_checked i ⟨0,by decide⟩)

  simp only [Nat.sub_zero] at high0
  have high : UpperSix q K=(physicalProfile i).high := by
    unfold UpperSix
    rw [high0,high1,high2,high3,high4,high5,cut]
    exact profile_high_eta i
  exact ⟨i,yEq,wordEq,low,high⟩

theorem lower_third_physical_forget
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : LowerThirdPhysicalBoundary t W d e K mode Y) :
    (PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19 := by
  exact history.1

#print axioms lower_third_physical_forget

theorem supplied_lower_third_physical_boundary
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    LowerThirdPhysicalBoundary t W d e K mode Y := by
  have retained := supplied_lower_third_opposite_columns
    t W d e K mode Y history sourceRoom targetRoom lo hi word
  have selected := retained.1
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ history.1
  have wide : 11≤K := retained.2.1
  have one : DecimalDigits.carry q K=1 :=
    history.2.2.2.trans selected.2.2.2.1
  have current := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 5=Y+9 at current
  have current5 : nextColumns q K 5=Y+9 :=
    (history.2.2.1 5 (by omega)).trans current
  obtain ⟨i,yEq,sourceWord,low,high⟩ := actual_profile_ports q K Y ad sourceRoom
    one lo selected.2.1 selected.2.2.1 retained.2.2.2 current5
  have nineWide : q 5=9 → 12≤K := by
    intro nine
    have notEleven : K≠11 := by
      intro equal
      have center := ad.2.2.2.2 5 (by omega) (by omega)
      rw [nine] at center
      omega
    omega
  have threeWide : Y=3 → 13≤K ∧ 14≤W := by
    intro equal
    have facts := profile_three i (yEq.trans equal)
    have l6 := congrArg (fun xs : List Nat => xs.getD 6 0) low
    change DecimalDigits.carry q 6=(physicalProfile i).low.getD 6 0 at l6
    have lowZero : DecimalDigits.carry q 6=0 := l6.trans facts.1
    have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) high
    change DecimalDigits.carry q (K-5)=(physicalProfile i).high.getD 5 0 at h5
    have highFive : DecimalDigits.carry q (K-5)=1 := h5.trans facts.2.1
    have h6 := congrArg (fun xs : List Nat => xs.getD 6 0) high
    change DecimalDigits.carry q (K-6)=(physicalProfile i).high.getD 6 0 at h6
    have highSix : DecimalDigits.carry q (K-6)=1 := h6.trans facts.2.2
    have notEleven : K≠11 := by
      intro eleven
      rw [show K-5=6 by omega] at highFive
      omega
    have notTwelve : K≠12 := by
      intro twelve
      rw [show K-6=6 by omega] at highSix
      omega
    have width : K+1=W := selected.2.2.2.2
    constructor <;> omega
  exact ⟨retained,i,yEq,sourceWord,low,high,nineWide,threeWide⟩

#print axioms supplied_lower_third_physical_boundary
end P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
