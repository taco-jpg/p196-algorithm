import Lean
import P196.Direct196Overflow.BSavedSevenPathEighthObstructions

/-!
SOURCE_ONLY_UNCOMPILED.
A distinct three-edge high-side obstruction from the already saved cache.
Every coefficient index is zero-based; coordinate7 is the eighth value.
The complete SevenRow and PhysicalStep premises are retained. The original
room-eight helper is reused through its ordinary private name, not reproved.
No inverse row, invariant, or actual orbit is recomputed. This excludes only
the displayed physical block and does not establish whole-root closure.
-/
namespace Direct196Overflow.BHighCarryShortBlock
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.BSavedSevenPathEighthObstructions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseSavedPath[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BSavedSevenPathEighthObstructions
  let space := `Direct196Overflow.BSavedSevenPathEighthObstructions
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem reflected_one_lower
    (q : Nat → Nat) (n i : Nat) (ad : Admissible n q) (inside : i<n)
    (far : carry q (n-i)=1) : 9≤q i := by
  have reverse := (folded_carry_transition q n i inside ad.2.2.2.1).2
  have nextBit := carry_bounded q n ad.2.2.1 (n-1-i) (by omega)
  rw [far] at reverse
  omega

private theorem nongrowing_double_one_lower
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (zero : carry q n=0) (low : carry q 7=1)
    (far : carry q (n-7)=1) (lower : 9≤nextColumns q n 7) :
    14≤q 7 := by
  have valueBound := ad.2.2.1 7 (by omega)
  have nextBit := carry_bounded q n ad.2.2.1 (n-1-7) (by omega)
  have reverse := (folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2
  have emitted := folded_emission_no_overflow q n 7 (by omega) ad.2.2.2.1 zero
  rw [far] at reverse
  rw [low] at emitted
  omega

private theorem growing_one_nine_eleven_upper
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (one : carry q n=1) (value5 : q 5=1) (value6 : q 6=9)
    (image6 : nextColumns q n 6=11) : nextColumns q n 7≤9 := by
  have bit5 := carry_bounded q n ad.2.2.1 5 (by omega)
  have low6 : carry q 6=0 := by
    change (q 5+carry q 5)/10=0
    rw [value5]
    omega
  have bit6 := carry_bounded q n ad.2.2.1 (n-6) (by omega)
  have bit7 := carry_bounded q n ad.2.2.1 (n-7) (by omega)
  have index6 : n-1-6=n-7 := by omega
  have delay5 : extended q n (n-6)=(1+carry q (n-6))%10 := by
    simpa only [value5,show n-1-5=n-6 by omega] using
      folded_delay_update q n 5 (by omega) ad.2.2.2.1
  have emitted6 := folded_emission_overflow q n 6 (by omega) one
  rw [value6,low6,delay5,image6] at emitted6
  have far6 : carry q (n-6)=1 := by omega
  have reverse6 := (folded_carry_transition q n 6 (by omega) ad.2.2.2.1).2
  rw [value6,index6,far6] at reverse6
  have far7 : carry q (n-7)=1 := by omega
  have delay6 : extended q n (n-7)=0 := by
    simpa only [value6,index6,far7] using
      folded_delay_update q n 6 (by omega) ad.2.2.2.1
  have emitted7 := folded_emission_overflow q n 7 (by omega) one
  rw [delay6] at emitted7
  omega

/-- The two already cached high-side blocks have no full physical lift.
The alternative second coefficient of the growing source is retained exactly.
No clock or arbitrary extra eighth-coordinate premise is required. -/
theorem high_carry_three_edges_impossible
    (variant : Fin 2) (qD qA qB qC : Nat → Nat) (nD nA nB nC : Nat)
    (rowD : SevenRow nD qD [4,18,5,12,5,12,7])
    (rowA : SevenRow nA qA [2,9,2,16,2,6,3])
    (rowB : SevenRow nB qB [1,4,11,7,11,2,11])
    (rowC : SevenRow nC qC [10,3+9*variant.val,17,9,1,1,9])
    (stepA : PhysicalStep nA nD qA qD)
    (stepB : PhysicalStep nB nA qB qA)
    (stepC : PhysicalStep nC nB qC qB) : False := by
  have d6 : qD 6=7 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowD.2.2
  have a0 : qA 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowA.2.2
  have a1 : qA 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowA.2.2
  have a2 : qA 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowA.2.2
  have a3 : qA 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowA.2.2
  have a4 : qA 4=2 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowA.2.2
  have a5 : qA 5=6 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowA.2.2
  have a6 : qA 6=3 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowA.2.2
  have roomA : 8≤nA := reuseSavedPath[room_eight] qA nA rowA.1 rowA.2.1 (by
    rw [a0,a6]
    decide)
  have b0 : qB 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowB.2.2
  have b1 : qB 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowB.2.2
  have b2 : qB 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowB.2.2
  have b3 : qB 3=7 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowB.2.2
  have b4 : qB 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowB.2.2
  have b5 : qB 5=2 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowB.2.2
  have b6 : qB 6=11 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowB.2.2
  have roomB : 8≤nB := reuseSavedPath[room_eight] qB nB rowB.1 rowB.2.1 (by
    rw [b0,b6]
    decide)
  have c0 : qC 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowC.2.2
  have c5 : qC 5=1 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowC.2.2
  have c6 : qC 6=9 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowC.2.2
  have roomC : 8≤nC := reuseSavedPath[room_eight] qC nC rowC.1 rowC.2.1 (by
    rw [c0,c6]
    decide)
  have aZero : carry qA nA=0 :=
    outer_small_no_overflow qA nA rowA.2.1 (by rw [a0]; omega)
  have bZero : carry qB nB=0 :=
    outer_small_no_overflow qB nB rowB.2.1 (by rw [b0]; omega)
  have cOne : carry qC nC=1 :=
    OverflowNormalizationNine.outer_large_overflow qC nC rowC.2.1
      (by rw [c0]; omega)
  have aLow6 : carry qA 6=0 := by simp [carry,a0,a1,a2,a3,a4,a5]
  have bLow6 : carry qB 6=0 := by simp [carry,b0,b1,b2,b3,b4,b5]
  have bLow7 : carry qB 7=1 := by
    change (qB 6+carry qB 6)/10=1
    rw [b6,bLow6]
  have aImage6 : nextColumns qA nA 6=7 :=
    (stepA.2 6 (by have := rowD.1; omega)).trans d6
  have bImage6 : nextColumns qB nB 6=3 :=
    (stepB.2 6 (by omega)).trans a6
  have cImage6 : nextColumns qC nC 6=11 :=
    (stepC.2 6 (by omega)).trans b6
  have aFar7 : carry qA (nA-7)=1 := by
    have bit := carry_bounded qA nA rowA.2.1.2.2.1 (nA-1-6) (by omega)
    have emitted := folded_emission_no_overflow qA nA 6 (by omega)
      rowA.2.1.2.2.2.1 aZero
    rw [a6,aLow6,aImage6] at emitted
    have exactFar : carry qA (nA-1-6)=1 := by omega
    simpa only [show nA-1-6=nA-7 by omega] using exactFar
  have aValue7 : 9≤qA 7 :=
    reflected_one_lower qA nA 7 rowA.2.1 (by omega) aFar7
  have bFar7 : carry qB (nB-7)=1 := by
    have bit := carry_bounded qB nB rowB.2.1.2.2.1 (nB-1-6) (by omega)
    have emitted := folded_emission_no_overflow qB nB 6 (by omega)
      rowB.2.1.2.2.2.1 bZero
    rw [b6,bLow6,bImage6] at emitted
    have exactFar : carry qB (nB-1-6)=1 := by omega
    simpa only [show nB-1-6=nB-7 by omega] using exactFar
  have bValue7 : 14≤qB 7 :=
    nongrowing_double_one_lower qB nB roomB rowB.2.1 bZero bLow7 bFar7
      (by rw [stepB.2 7 (by omega)]; exact aValue7)
  have cUpper : nextColumns qC nC 7≤9 :=
    growing_one_nine_eleven_upper qC nC roomC rowC.2.1 cOne c5 c6 cImage6
  rw [stepC.2 7 (by omega)] at cUpper
  omega

#print axioms high_carry_three_edges_impossible
end Direct196Overflow.BHighCarryShortBlock
