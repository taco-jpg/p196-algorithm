import P196.Agent104P620Witness.ActualPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Soundness of the saved eighth-boundary projection, using only the original
full-row normalization and carry equations. The successor high carry is
intentionally projected away. Membership gives a necessary condition for
the SAME physical step, never a realizability converse or a P196 conclusion.
No inverse row, original invariant or previously checked graph is enumerated.
-/
namespace Direct196Overflow.EighthBoundaryLift
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def lowCarry (w : List Nat) (i : Nat) : Nat :=
  carry (fun j => w.getD j 0) i

def inferredGrowth (w v : List Nat) : Nat :=
  if w.getD 0 0=9 then (if v.getD 0 0=10 then 1 else 0)
  else if 10≤w.getD 0 0 then 1 else 0

def seventhImage (w v : List Nat) (h : Nat) : Nat :=
  if inferredGrowth w v=1 then
    (w.getD 6 0+lowCarry w 6)%10+
      (w.getD 5 0+(w.getD 6 0+h)/10)%10
  else
    (w.getD 6 0+lowCarry w 6)%10+(w.getD 6 0+h)%10

def eighthImage (w v : List Nat) (x h k : Nat) : Nat :=
  if inferredGrowth w v=1 then
    (x+lowCarry w 7)%10+(w.getD 6 0+h)%10
  else (x+lowCarry w 7)%10+(x+k)%10

/-- The finite projection of the existing scalar lift. Only the successor
eighth digit is retained from its allowed states. -/
def liftCandidates (w v : List Nat) (allowed : List Nat) : List (Nat × Nat) :=
  (List.range 19).flatMap fun x =>
    (List.range 2).flatMap fun h =>
      if (List.range 2).any (fun k =>
        decide ((x+k)/10=h ∧ seventhImage w v h=v.getD 6 0 ∧
          eighthImage w v x h k ∈ allowed))
      then [(x,h)] else []

private theorem growing_emission
    (q : Nat → Nat) (n i : Nat) (ad : Admissible n q)
    (positive : 0<i) (inside : i<n) (one : carry q n=1) :
    nextColumns q n i =
      (q i+carry q i)%10+(q (i-1)+carry q (n-i))%10 := by
  have emitted := folded_emission_overflow q n i inside one
  have symmetric := ad.2.2.2.1 (i-1) (by omega)
  rw [show n-1-(i-1)=n-i by omega] at symmetric
  have reflectedInside : n-i<n := by omega
  simpa only [extended,reflectedInside,if_true,output,←symmetric] using emitted

/-- The mode inference used by the saved boundary kernel agrees with the
actual full outer carry, including the ambiguous source head9. -/
theorem inferredGrowth_actual
    (n m : Nat) (q r : Nat → Nat)
    (room : 8≤n) (ad : Admissible n q)
    (width : nextWidth q n=m)
    (maps : ∀ i,i<m → nextColumns q n i=r i) :
    inferredGrowth (wordPrefix q 7) (wordPrefix r 7)=carry q n := by
  have roomNext : n≤m := by
    rw [←width]
    unfold nextWidth
    split <;> omega
  have outerBit := carry_bounded q n ad.2.2.1 n (by omega)
  have innerBit := carry_bounded q n ad.2.2.1 (n-1) (by omega)
  have reverse := (folded_carry_transition q n 0 (by omega) ad.2.2.2.1).2
  simp only [Nat.sub_zero] at reverse
  have lowZero : carry q 0=0 := rfl
  change (if q 0=9 then (if r 0=10 then 1 else 0)
    else if 10≤q 0 then 1 else 0)=carry q n
  by_cases zero : carry q n=0
  · have emitted := folded_emission_no_overflow q n 0
      (by omega) ad.2.2.2.1 zero
    rw [maps 0 (by omega)] at emitted
    simp only [lowZero,Nat.add_zero,Nat.sub_zero] at emitted
    by_cases nine : q 0=9
    · have target : r 0=18 := by omega
      simp only [nine,if_true,target,show ¬(18:Nat)=10 by decide,if_false,zero]
    · have small : ¬10≤q 0 := by omega
      simp only [nine,if_false,small,zero]
  · have one : carry q n=1 := by omega
    have emitted := folded_emission_overflow q n 0 (by omega) one
    rw [maps 0 (by omega)] at emitted
    simp only [lowZero,Nat.add_zero,Nat.sub_zero,extended,Nat.lt_irrefl,
      if_false,one] at emitted
    by_cases nine : q 0=9
    · have target : r 0=10 := by omega
      simp only [nine,if_true,target,one]
    · have large : 10≤q 0 := by omega
      simp only [nine,if_false,large,if_true,one]

/-- Every full admissible step survives the executable eighth-state
projection whenever its actual successor eighth digit is allowed. -/
theorem actual_eighth_lift
    (n m : Nat) (q r : Nat → Nat) (allowed : List Nat)
    (room : 8≤n) (ad : Admissible n q)
    (width : nextWidth q n=m)
    (maps : ∀ i,i<m → nextColumns q n i=r i)
    (permitted : r 7 ∈ allowed) :
    (q 7,carry q (n-7)) ∈
      liftCandidates (wordPrefix q 7) (wordPrefix r 7) allowed := by
  have roomNext : n≤m := by
    rw [←width]
    unfold nextWidth
    split <;> omega
  have xBound := ad.2.2.1 7 (by omega)
  have hBound := carry_bounded q n ad.2.2.1 (n-7) (by omega)
  have kBound := carry_bounded q n ad.2.2.1 (n-8) (by omega)
  have outerBit := carry_bounded q n ad.2.2.1 n (by omega)
  have growth := inferredGrowth_actual n m q r room ad width maps
  have highEquation : (q 7+carry q (n-8))/10=carry q (n-7) := by
    have reverse := (folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2
    simpa only [show n-1-7=n-8 by omega] using reverse.symm
  have seventh :
      seventhImage (wordPrefix q 7) (wordPrefix r 7) (carry q (n-7))=r 6 := by
    change (if inferredGrowth (wordPrefix q 7) (wordPrefix r 7)=1 then
      (q 6+carry q 6)%10+(q 5+(q 6+carry q (n-7))/10)%10
      else (q 6+carry q 6)%10+(q 6+carry q (n-7))%10)=r 6
    rw [growth]
    by_cases zero : carry q n=0
    · have emitted := folded_emission_no_overflow q n 6
        (by omega) ad.2.2.2.1 zero
      rw [maps 6 (by omega)] at emitted
      simpa only [zero,show ¬(0:Nat)=1 by decide,if_false,
        show n-1-6=n-7 by omega] using emitted.symm
    · have one : carry q n=1 := by omega
      have emitted := growing_emission q n 6 ad (by decide) (by omega) one
      rw [maps 6 (by omega)] at emitted
      have reverse := (folded_carry_transition q n 6 (by omega) ad.2.2.2.1).2
      rw [show n-1-6=n-7 by omega] at reverse
      rw [reverse] at emitted
      simpa only [one,if_true] using emitted.symm
  have eighth :
      eighthImage (wordPrefix q 7) (wordPrefix r 7) (q 7)
        (carry q (n-7)) (carry q (n-8))=r 7 := by
    change (if inferredGrowth (wordPrefix q 7) (wordPrefix r 7)=1 then
      (q 7+carry q 7)%10+(q 6+carry q (n-7))%10
      else (q 7+carry q 7)%10+(q 7+carry q (n-8))%10)=r 7
    rw [growth]
    by_cases zero : carry q n=0
    · have emitted := folded_emission_no_overflow q n 7
        (by omega) ad.2.2.2.1 zero
      rw [maps 7 (by omega)] at emitted
      simpa only [zero,show ¬(0:Nat)=1 by decide,if_false,
        show n-1-7=n-8 by omega] using emitted.symm
    · have one : carry q n=1 := by omega
      have emitted := growing_emission q n 7 ad (by decide) (by omega) one
      rw [maps 7 (by omega)] at emitted
      simpa only [one,if_true] using emitted.symm
  have admitted :
      (List.range 2).any (fun k =>
        decide ((q 7+k)/10=carry q (n-7) ∧
          seventhImage (wordPrefix q 7) (wordPrefix r 7) (carry q (n-7))=
            (wordPrefix r 7).getD 6 0 ∧
          eighthImage (wordPrefix q 7) (wordPrefix r 7) (q 7)
            (carry q (n-7)) k ∈ allowed))=true := by
    simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
    refine ⟨carry q (n-8),by omega,highEquation,?_,?_⟩
    · exact seventh
    · rw [eighth]
      exact permitted
  unfold liftCandidates
  apply List.mem_flatMap.mpr
  refine ⟨q 7,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨carry q (n-7),List.mem_range.mpr (by omega),?_⟩
  simp only [admitted,if_true,List.mem_singleton]

#print axioms lowCarry
#print axioms inferredGrowth
#print axioms seventhImage
#print axioms eighthImage
#print axioms liftCandidates
#print axioms inferredGrowth_actual
#print axioms actual_eighth_lift
end Direct196Overflow.EighthBoundaryLift
