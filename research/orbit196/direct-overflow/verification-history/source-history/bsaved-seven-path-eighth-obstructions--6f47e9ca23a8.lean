import P196.Agent104P620Witness.ActualPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Two short physical obstructions inside the already-saved seven-word bridge
and cycle. All coordinates are zero-based: coordinate7 is the eighth value.
No inverse row or original invariant is recomputed. The proofs use the
original full-row carry recurrence, both normalization modes, and exact maps.
Seven-column room is explicit; eighth-column room is derived by reflection.
These results exclude only the displayed consecutive physical row blocks.
They do not exclude every predecessor of their root or establish P196.
-/
namespace Direct196Overflow.BSavedSevenPathEighthObstructions
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def SevenRow (n : Nat) (q : Nat → Nat) (w : List Nat) : Prop :=
  7≤n ∧ Admissible n q ∧ wordPrefix q 7=w

def PhysicalStep (L M : Nat) (q r : Nat → Nat) : Prop :=
  nextWidth q L=M ∧ ∀ i,i<M → nextColumns q L i=r i

private theorem room_eight (q : Nat → Nat) (n : Nat)
    (room : 7≤n) (ad : Admissible n q) (different : q 0≠q 6) :
    8≤n := by
  by_cases enough : 8≤n
  · exact enough
  · have same := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega] at same
    exact False.elim (different same)

private theorem nongrowing_far_zero
    (q : Nat → Nat) (n i : Nat) (ad : Admissible n q) (inside : i<n)
    (zero : carry q n=0)
    (image : nextColumns q n i=(q i+carry q i)%10+q i%10) :
    carry q (n-1-i)=0 := by
  have bit := carry_bounded q n ad.2.2.1 (n-1-i) (by omega)
  have emitted := folded_emission_no_overflow q n i inside ad.2.2.2.1 zero
  omega

private theorem reflected_zero_bounds
    (q : Nat → Nat) (n i : Nat) (ad : Admissible n q) (inside : i<n)
    (far : carry q (n-i)=0) : q i≤9 := by
  have reverse := (folded_carry_transition q n i inside ad.2.2.2.1).2
  rw [far] at reverse
  omega

private theorem nongrowing_low_zero_bound
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (zero : carry q n=0) (low : carry q 7=0)
    (far : carry q (n-7)=0) (upper : nextColumns q n 7≤9) :
    q 7≤4 := by
  have reverse := (folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2
  have emitted := folded_emission_no_overflow q n 7 (by omega) ad.2.2.2.1 zero
  rw [far] at reverse
  rw [low] at emitted
  omega

private theorem growing_nine_eight_lower
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (one : carry q n=1) (low6 : carry q 6=1)
    (value5 : q 5=18) (value6 : q 6=9)
    (image6 : nextColumns q n 6=8) : 9≤nextColumns q n 7 := by
  have bit6 := carry_bounded q n ad.2.2.1 (n-6) (by omega)
  have bit7 := carry_bounded q n ad.2.2.1 (n-7) (by omega)
  have index6 : n-1-6=n-7 := by omega
  have delay5 : extended q n (n-6)=(18+carry q (n-6))%10 := by
    simpa only [value5,show n-1-5=n-6 by omega] using
      folded_delay_update q n 5 (by omega) ad.2.2.2.1
  have emitted6 := folded_emission_overflow q n 6 (by omega) one
  rw [value6,low6,delay5,image6] at emitted6
  have far6 : carry q (n-6)=0 := by omega
  have reverse6 := (folded_carry_transition q n 6 (by omega) ad.2.2.2.1).2
  rw [value6,index6,far6] at reverse6
  have far7 : carry q (n-7)=0 := by omega
  have low7 : carry q 7=1 := by
    change (q 6+carry q 6)/10=1
    rw [value6,low6]
  have delay6 : extended q n (n-7)=9 := by
    simpa only [value6,index6,far7] using
      folded_delay_update q n 6 (by omega) ad.2.2.2.1
  have emitted7 := folded_emission_overflow q n 7 (by omega) one
  rw [low7,delay6] at emitted7
  omega


private theorem growing_seven_small
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (one : carry q n=1) (low7 : carry q 7=0)
    (value6 : q 6=7) (upper : nextColumns q n 7≤9) :
    q 7≤11 ∧ q 7≠9 := by
  have valueBound := ad.2.2.1 7 (by omega)
  have bit7 := carry_bounded q n ad.2.2.1 (n-7) (by omega)
  have bit8 := carry_bounded q n ad.2.2.1 (n-8) (by omega)
  have reverse7 := (folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2
  rw [show n-1-7=n-8 by omega] at reverse7
  have delay6 : extended q n (n-7)=(7+carry q (n-7))%10 := by
    simpa only [value6,show n-1-6=n-7 by omega] using
      folded_delay_update q n 6 (by omega) ad.2.2.2.1
  have emitted7 := folded_emission_overflow q n 7 (by omega) one
  rw [low7,delay6] at emitted7
  omega

private theorem nongrowing_one_small
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (zero : carry q n=0) (low7 : carry q 7=1)
    (far7 : carry q (n-7)=0) (upper : nextColumns q n 7≤11)
    (different : nextColumns q n 7≠9) : q 7≤5 := by
  have reverse7 := (folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2
  have emitted7 := folded_emission_no_overflow q n 7 (by omega) ad.2.2.2.1 zero
  rw [far7] at reverse7
  rw [low7] at emitted7
  omega

private theorem growing_eighteen_lower
    (q : Nat → Nat) (n : Nat) (room : 8≤n) (ad : Admissible n q)
    (one : carry q n=1) (value6 : q 6=18) :
    8≤nextColumns q n 7 := by
  have bit7 := carry_bounded q n ad.2.2.1 (n-7) (by omega)
  have delay6 : extended q n (n-7)=(18+carry q (n-7))%10 := by
    simpa only [value6,show n-1-6=n-7 by omega] using
      folded_delay_update q n 6 (by omega) ad.2.2.2.1
  have emitted7 := folded_emission_overflow q n 7 (by omega) one
  rw [delay6] at emitted7
  omega

/-! Saved entry and c1a1 bridge: backward indices 10--13. -/
theorem saved_bridge_three_edges_impossible
    (qD qA qB qC : Nat → Nat) (nD nA nB nC : Nat)
    (rowD : SevenRow nD qD [6,0,18,14,18,1,14])
    (rowA : SevenRow nA qA [3,0,9,7,9,0,17])
    (rowB : SevenRow nB qB [1,10,9,3,4,10,8])
    (rowC : SevenRow nC qC [10,18,9,12,1,18,9])
    (stepA : PhysicalStep nA nD qA qD)
    (stepB : PhysicalStep nB nA qB qA)
    (stepC : PhysicalStep nC nB qC qB) : False := by
  have d0 : qD 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowD.2.2
  have d6 : qD 6=14 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowD.2.2
  have roomD : 8≤nD := room_eight qD nD rowD.1 rowD.2.1 (by
    rw [d0,d6]
    decide)
  have a0 : qA 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowA.2.2
  have a1 : qA 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowA.2.2
  have a2 : qA 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowA.2.2
  have a3 : qA 3=7 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowA.2.2
  have a4 : qA 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowA.2.2
  have a5 : qA 5=0 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowA.2.2
  have a6 : qA 6=17 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowA.2.2
  have roomA : 8≤nA := room_eight qA nA rowA.1 rowA.2.1 (by
    rw [a0,a6]
    decide)
  have b0 : qB 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowB.2.2
  have b1 : qB 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowB.2.2
  have b2 : qB 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowB.2.2
  have b3 : qB 3=3 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowB.2.2
  have b4 : qB 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowB.2.2
  have b5 : qB 5=10 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowB.2.2
  have b6 : qB 6=8 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowB.2.2
  have roomB : 8≤nB := room_eight qB nB rowB.1 rowB.2.1 (by
    rw [b0,b6]
    decide)
  have c0 : qC 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowC.2.2
  have c1 : qC 1=18 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowC.2.2
  have c2 : qC 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowC.2.2
  have c3 : qC 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowC.2.2
  have c4 : qC 4=1 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowC.2.2
  have c5 : qC 5=18 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowC.2.2
  have c6 : qC 6=9 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowC.2.2
  have roomC : 8≤nC := room_eight qC nC rowC.1 rowC.2.1 (by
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
  have bLow6 : carry qB 6=1 := by simp [carry,b0,b1,b2,b3,b4,b5]
  have bLow7 : carry qB 7=0 := by
    change (qB 6+carry qB 6)/10=0
    rw [b6,bLow6]
  have cLow6 : carry qC 6=1 := by simp [carry,c0,c1,c2,c3,c4,c5]
  have aImage6 : nextColumns qA nA 6=14 := (stepA.2 6 (by omega)).trans d6
  have bImage6 : nextColumns qB nB 6=17 := (stepB.2 6 (by omega)).trans a6
  have cImage6 : nextColumns qC nC 6=8 := (stepC.2 6 (by omega)).trans b6
  have aFar7 : carry qA (nA-7)=0 := by
    have far := nongrowing_far_zero qA nA 6 rowA.2.1 (by omega) aZero
      (by rw [aImage6,a6,aLow6])
    simpa only [show nA-1-6=nA-7 by omega] using far
  have aValue7 : qA 7≤9 :=
    reflected_zero_bounds qA nA 7 rowA.2.1 (by omega) aFar7
  have bFar7 : carry qB (nB-7)=0 := by
    have far := nongrowing_far_zero qB nB 6 rowB.2.1 (by omega) bZero
      (by rw [bImage6,b6,bLow6])
    simpa only [show nB-1-6=nB-7 by omega] using far
  have bValue7 : qB 7≤4 :=
    nongrowing_low_zero_bound qB nB roomB rowB.2.1 bZero bLow7 bFar7
      (by rw [stepB.2 7 (by omega)]; exact aValue7)
  have cLower : 9≤nextColumns qC nC 7 :=
    growing_nine_eight_lower qC nC roomC rowC.2.1 cOne cLow6 c5 c6 cImage6
  rw [stepC.2 7 (by omega)] at cLower
  omega

/-! Saved 199-cycle: backward indices 7--11. -/
theorem saved_cycle_four_edges_impossible
    (qB qC qD qE qF : Nat → Nat) (nB nC nD nE nF : Nat)
    (rowB : SevenRow nB qB [12,16,6,7,2,18,14])
    (rowC : SevenRow nC qC [6,8,3,3,11,8,17])
    (rowD : SevenRow nD qD [15,11,10,11,18,9,7])
    (rowE : SevenRow nE qE [7,15,14,15,8,14,13])
    (rowF : SevenRow nF qF [16,17,6,18,9,4,18])
    (stepC : PhysicalStep nC nB qC qB)
    (stepD : PhysicalStep nD nC qD qC)
    (stepE : PhysicalStep nE nD qE qD)
    (stepF : PhysicalStep nF nE qF qE) : False := by
  have b0 : qB 0=12 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowB.2.2
  have b6 : qB 6=14 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowB.2.2
  have roomB : 8≤nB := room_eight qB nB rowB.1 rowB.2.1 (by
    rw [b0,b6]
    decide)
  have c0 : qC 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowC.2.2
  have c1 : qC 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowC.2.2
  have c2 : qC 2=3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowC.2.2
  have c3 : qC 3=3 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowC.2.2
  have c4 : qC 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowC.2.2
  have c5 : qC 5=8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowC.2.2
  have c6 : qC 6=17 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowC.2.2
  have roomC : 8≤nC := room_eight qC nC rowC.1 rowC.2.1 (by
    rw [c0,c6]
    decide)
  have d0 : qD 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowD.2.2
  have d1 : qD 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowD.2.2
  have d2 : qD 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowD.2.2
  have d3 : qD 3=11 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowD.2.2
  have d4 : qD 4=18 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowD.2.2
  have d5 : qD 5=9 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowD.2.2
  have d6 : qD 6=7 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowD.2.2
  have roomD : 8≤nD := room_eight qD nD rowD.1 rowD.2.1 (by
    rw [d0,d6]
    decide)
  have e0 : qE 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowE.2.2
  have e1 : qE 1=15 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) rowE.2.2
  have e2 : qE 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) rowE.2.2
  have e3 : qE 3=15 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) rowE.2.2
  have e4 : qE 4=8 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) rowE.2.2
  have e5 : qE 5=14 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) rowE.2.2
  have e6 : qE 6=13 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowE.2.2
  have roomE : 8≤nE := room_eight qE nE rowE.1 rowE.2.1 (by
    rw [e0,e6]
    decide)
  have f0 : qF 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) rowF.2.2
  have f6 : qF 6=18 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) rowF.2.2
  have roomF : 8≤nF := room_eight qF nF rowF.1 rowF.2.1 (by
    rw [f0,f6]
    decide)
  have cZero : carry qC nC=0 :=
    outer_small_no_overflow qC nC rowC.2.1 (by rw [c0]; omega)
  have dOne : carry qD nD=1 :=
    OverflowNormalizationNine.outer_large_overflow qD nD rowD.2.1
      (by rw [d0]; omega)
  have eZero : carry qE nE=0 :=
    outer_small_no_overflow qE nE rowE.2.1 (by rw [e0]; omega)
  have fOne : carry qF nF=1 :=
    OverflowNormalizationNine.outer_large_overflow qF nF rowF.2.1
      (by rw [f0]; omega)
  have cLow6 : carry qC 6=0 := by simp [carry,c0,c1,c2,c3,c4,c5]
  have dLow7 : carry qD 7=0 := by simp [carry,d0,d1,d2,d3,d4,d5,d6]
  have eLow6 : carry qE 6=1 := by simp [carry,e0,e1,e2,e3,e4,e5]
  have eLow7 : carry qE 7=1 := by
    change (qE 6+carry qE 6)/10=1
    rw [e6,eLow6]
  have cImage6 : nextColumns qC nC 6=14 := (stepC.2 6 (by omega)).trans b6
  have eImage6 : nextColumns qE nE 6=7 := (stepE.2 6 (by omega)).trans d6
  have cFar7 : carry qC (nC-7)=0 := by
    have far := nongrowing_far_zero qC nC 6 rowC.2.1 (by omega) cZero
      (by rw [cImage6,c6,cLow6])
    simpa only [show nC-1-6=nC-7 by omega] using far
  have cValue7 : qC 7≤9 :=
    reflected_zero_bounds qC nC 7 rowC.2.1 (by omega) cFar7
  have dValue7 : qD 7≤11 ∧ qD 7≠9 :=
    growing_seven_small qD nD roomD rowD.2.1 dOne dLow7 d6
      (by rw [stepD.2 7 (by omega)]; exact cValue7)
  have eFar7 : carry qE (nE-7)=0 := by
    have far := nongrowing_far_zero qE nE 6 rowE.2.1 (by omega) eZero
      (by rw [eImage6,e6,eLow6])
    simpa only [show nE-1-6=nE-7 by omega] using far
  have eValue7 : qE 7≤5 :=
    nongrowing_one_small qE nE roomE rowE.2.1 eZero eLow7 eFar7
      (by rw [stepE.2 7 (by omega)]; exact dValue7.1)
      (by rw [stepE.2 7 (by omega)]; exact dValue7.2)
  have fLower : 8≤nextColumns qF nF 7 :=
    growing_eighteen_lower qF nF roomF rowF.2.1 fOne f6
  rw [stepF.2 7 (by omega)] at fLower
  omega

#print axioms saved_bridge_three_edges_impossible
#print axioms saved_cycle_four_edges_impossible
#print axioms SevenRow
#print axioms PhysicalStep
end Direct196Overflow.BSavedSevenPathEighthObstructions
