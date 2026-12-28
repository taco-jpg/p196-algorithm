import P196.W20ScalarT240.Terminal73WholeIncomingDefs

/-! Certificates for selected saved seven-row projection paths only.
No caps witness, arbitrary-width base160 witness, or reachability exclusion is
asserted. The first component represents phases5/6/7 without a crop; the middle
component represents7/8/9 with phase8 moving; the last represents9/10/11 without
a crop. At a joint cut i the first two A/B cuts are i and the last A/B/C cuts
are i-1. Row7 coefficients/cuts coincide exactly; row9 is delayed one column.
The final predicate appends the phase8 scalar and consumes it in one last column.
All finite letters below are copied from saved selected catalogue rows.
-/
namespace W20ScalarT240.Terminal5SevenRowProjection
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure JointState where
  first : State
  middle : State
  last : State
deriving DecidableEq, Repr

structure Letter where
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
  x9 : Nat
  x10 : Nat
  x11 : Nat
deriving DecidableEq, Repr

def Compatible (s : JointState) : Prop :=
  s.first.loC=s.middle.loA ∧ s.first.hiC=s.middle.hiA ∧
  s.middle.loC=s.last.loA ∧ s.middle.hiC=s.last.hiA

def JoinedColumn (s r : JointState) (l : Letter) : Prop :=
  Compatible s ∧ Compatible r ∧
  Column s.first r.first l.x5 l.x6 l.x7 ∧
  Column s.middle r.middle l.x7 l.x8 l.x9 ∧
  Column s.last r.last l.x9 l.x10 l.x11

def entry (d f : Nat) : JointState :=
  ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,d,1,1,5+d⟩,⟨1,1,1,f,0,0,f⟩⟩

def Entry (s : JointState) : Prop :=
  s=entry 0 0 ∨ s=entry 0 1 ∨ s=entry 1 0 ∨ s=entry 1 1

/-- Exact scalar exits of a nonmoving odd/even pair t,t+1. -/
def NonmovingEnd (t : Nat) (s : State) : Prop :=
  s.loA=scalarCarry t ∧ s.hiA=scalarCarry t ∧
  s.loB=scalarCarry (t+1) ∧ s.hiB=scalarCarry (t+1) ∧
  s.loC=scalarCarry (t+2) ∧ s.hiC=scalarCarry (t+2) ∧
  2*scalarDigit t=scalar (t+1) ∧
  scalarDigit (t+1)+s.prevB=scalar (t+2)

/-- First and middle rows stop at width. The middle moving scalar coefficient
is normalized at its shared row9 cut and consumed by exactly one final9/10/11
column. The last scalar equations then close the same last triple. -/
def Finish (base : Nat) (s : JointState) (r : State) (y z : Nat) : Prop :=
  Compatible s ∧ NonmovingEnd (base+5) s.first ∧
  s.middle.loA=scalarCarry (base+7) ∧ s.middle.hiA=scalarCarry (base+7) ∧
  s.middle.loB=scalarCarry (base+8) ∧ s.middle.hiB=scalarCarry (base+8) ∧
  2*scalarDigit (base+7)=scalar (base+8) ∧
  (scalarDigit (base+8)+s.middle.prevB+s.middle.loC)/10=scalarCarry (base+9) ∧
  s.middle.hiC=(scalarDigit (base+8)+s.middle.prevB+scalarCarry (base+9))/10 ∧
  Column s.last r (scalarDigit (base+8)+s.middle.prevB) y z ∧
  NonmovingEnd (base+9) r

instance (s r : State) (x y z : Nat) : Decidable (Column s r x y z) := by
  unfold Column Bounded
  infer_instance
instance (s : JointState) : Decidable (Compatible s) := by
  unfold Compatible
  infer_instance
instance (s r : JointState) (l : Letter) : Decidable (JoinedColumn s r l) := by
  unfold JoinedColumn
  infer_instance
instance (s : JointState) : Decidable (Entry s) := by
  unfold Entry
  infer_instance
instance (t : Nat) (s : State) : Decidable (NonmovingEnd t s) := by
  unfold NonmovingEnd
  infer_instance
instance (base : Nat) (s : JointState) (r : State) (y z : Nat) : Decidable (Finish base s r y z) := by
  unfold Finish
  infer_instance

inductive Walk : Nat → JointState → JointState → Prop where
  | nil (s : JointState) : Walk 0 s s
  | cons {n : Nat} {s r z : JointState} (l : Letter)
      (edge : JoinedColumn s r l) (rest : Walk n r z) : Walk (n+1) s z

def ProjectionWitness (base n : Nat) : Prop :=
  ∃ s r : JointState, ∃ last : State, ∃ y z : Nat,
    Entry s ∧ Walk n s r ∧ Finish base r last y z

private def q199_636_601 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,1,1,1,6⟩,⟨1,1,1,1,0,0,1⟩⟩
private def q199_639_613 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,1,1,1,9⟩,⟨1,1,1,1,0,1,3⟩⟩
private def q199_639_639 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,1,1,1,9⟩,⟨1,1,1,1,1,1,9⟩⟩
private def q199_598_639 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,0,1,1,8⟩,⟨1,1,1,1,1,1,9⟩⟩
private def q395_518_627 : JointState := ⟨⟨1,0,0,1,1,1,5⟩,⟨1,1,0,0,1,1,8⟩,⟨1,1,1,1,1,0,7⟩⟩
private def q117_557_560 : JointState := ⟨⟨0,0,1,0,1,1,7⟩,⟨1,1,0,1,1,1,7⟩,⟨1,1,1,0,0,0,0⟩⟩
private def q38_635_484 : JointState := ⟨⟨0,0,0,0,1,1,8⟩,⟨1,1,1,1,1,1,5⟩,⟨1,1,0,0,0,0,4⟩⟩
private def q199_598_598 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,0,1,1,8⟩,⟨1,1,1,0,1,1,8⟩⟩
private def q393_504_398 : JointState := ⟨⟨1,0,0,1,1,1,3⟩,⟨1,1,0,0,1,0,4⟩,⟨1,0,0,1,1,1,8⟩⟩
private def q276_480_60 : JointState := ⟨⟨0,1,1,0,1,1,6⟩,⟨1,1,0,0,0,0,0⟩,⟨0,0,0,1,1,0,0⟩⟩
private def q556_486_133 : JointState := ⟨⟨1,1,0,1,1,1,6⟩,⟨1,1,0,0,0,0,6⟩,⟨0,0,1,1,0,1,3⟩⟩
private def q635_482_116 : JointState := ⟨⟨1,1,1,1,1,1,5⟩,⟨1,1,0,0,0,0,2⟩,⟨0,0,1,0,1,1,6⟩⟩
private def q199_595_560 : JointState := ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,0,1,1,5⟩,⟨1,1,1,0,0,0,0⟩⟩
private def q503_355_494 : JointState := ⟨⟨1,1,0,0,1,0,3⟩,⟨1,0,0,0,1,1,5⟩,⟨1,1,0,0,0,1,4⟩⟩
private def q480_37_516 : JointState := ⟨⟨1,1,0,0,0,0,0⟩,⟨0,0,0,0,1,1,7⟩,⟨1,1,0,0,1,1,6⟩⟩
private def q482_34_514 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,4⟩,⟨1,1,0,0,1,1,4⟩⟩
private def q482_38_557 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,0,1,1,1,7⟩⟩
private def q383_394_480 : JointState := ⟨⟨1,0,0,1,1,0,3⟩,⟨1,0,0,1,1,1,4⟩,⟨1,1,0,0,0,0,0⟩⟩
private def q285_156_480 : JointState := ⟨⟨0,1,1,1,0,0,5⟩,⟨0,0,1,1,1,1,6⟩,⟨1,1,0,0,0,0,0⟩⟩
private def q561_114_494 : JointState := ⟨⟨1,1,1,0,0,0,1⟩,⟨0,0,1,0,1,1,4⟩,⟨1,1,0,0,0,1,4⟩⟩
private def q482_38_559 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,0,1,1,1,9⟩⟩
private def q503_386_374 : JointState := ⟨⟨1,1,0,0,1,0,3⟩,⟨1,0,0,1,1,0,6⟩,⟨1,0,0,1,0,1,4⟩⟩
private def q482_91_266 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,1,0,0,1,1⟩,⟨0,1,1,0,1,0,6⟩⟩
private def q482_38_522 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,0,1,0,0,2⟩⟩
private def q482_38_615 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,1,1,0,1,5⟩⟩
private def q342_353_480 : JointState := ⟨⟨1,0,0,0,1,0,2⟩,⟨1,0,0,0,1,1,3⟩,⟨1,1,0,0,0,0,0⟩⟩
private def q203_39_537 : JointState := ⟨⟨0,1,0,1,0,0,3⟩,⟨0,0,0,0,1,1,9⟩,⟨1,1,0,1,0,1,7⟩⟩
private def q561_38_637 : JointState := ⟨⟨1,1,1,0,0,0,1⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,1,1,1,1,7⟩⟩
private def q482_38_635 : JointState := ⟨⟨1,1,0,0,0,0,2⟩,⟨0,0,0,0,1,1,8⟩,⟨1,1,1,1,1,1,5⟩⟩

/-- Saved transition indices 3803,12058,11449. -/
private def arc0 : Letter := ⟨9,9,18,18,15,12,4⟩
private theorem arc0_valid : JoinedColumn q199_636_601 q199_639_613 arc0 := by decide

/-- Saved transition indices 3803,12159,11612. -/
private def arc1 : Letter := ⟨9,9,18,18,18,18,12⟩
private theorem arc1_valid : JoinedColumn q199_639_613 q199_639_639 arc1 := by decide

/-- Saved transition indices 3803,12157,12159. -/
private def arc2 : Letter := ⟨9,9,18,18,18,18,18⟩
private theorem arc2_valid : JoinedColumn q199_639_639 q199_598_639 arc2 := by decide

/-- Saved transition indices 3821,11360,12150. -/
private def arc3 : Letter := ⟨12,4,13,8,17,16,16⟩
private theorem arc3_valid : JoinedColumn q199_598_639 q395_518_627 arc3 := by decide

/-- Saved transition indices 7463,9833,11950. -/
private def arc4 : Letter := ⟨8,17,12,6,14,10,8⟩
private theorem arc4_valid : JoinedColumn q395_518_627 q117_557_560 arc4 := by decide

/-- Saved transition indices 2206,10555,10656. -/
private def arc5 : Letter := ⟨4,8,16,14,11,4,5⟩
private theorem arc5_valid : JoinedColumn q117_557_560 q38_635_484 arc5 := by decide

/-- Saved transition indices 3803,12159,12159. -/
private def arc6 : Letter := ⟨9,9,18,18,18,18,18⟩
private theorem arc6_valid : JoinedColumn q199_639_639 q199_639_639 arc6 := by decide

/-- Saved transition indices 3803,12157,12157. -/
private def arc7 : Letter := ⟨9,9,18,18,18,18,18⟩
private theorem arc7_valid : JoinedColumn q199_639_639 q199_598_598 arc7 := by decide

/-- Saved transition indices 3813,11343,11358. -/
private def arc8 : Letter := ⟨11,2,11,4,13,7,16⟩
private theorem arc8_valid : JoinedColumn q199_598_598 q393_504_398 arc8 := by decide

/-- Saved transition indices 7420,9627,7528. -/
private def arc9 : Letter := ⟨7,16,9,0,4,9,17⟩
private theorem arc9_valid : JoinedColumn q393_504_398 q276_480_60 arc9 := by decide

/-- Saved transition indices 5245,9144,1152. -/
private def arc10 : Letter := ⟨12,5,12,6,6,12,2⟩
private theorem arc10_valid : JoinedColumn q276_480_60 q556_486_133 arc10 := by decide

/-- Saved transition indices 10527,9295,2482. -/
private def arc11 : Letter := ⟨16,14,10,2,8,16,10⟩
private theorem arc11_valid : JoinedColumn q556_486_133 q635_482_116 arc11 := by decide

/-- Saved transition indices 3814,11258,10657. -/
private def arc12 : Letter := ⟨11,3,12,5,11,4,5⟩
private theorem arc12_valid : JoinedColumn q199_595_560 q503_355_494 arc12 := by decide

/-- Saved transition indices 9601,6663,9347. -/
private def arc13 : Letter := ⟨9,0,3,7,12,6,10⟩
private theorem arc13_valid : JoinedColumn q503_355_494 q480_37_516 arc13 := by decide

/-- Saved transition indices 9128,671,9763. -/
private def arc14 : Letter := ⟨10,2,2,4,11,4,10⟩
private theorem arc14_valid : JoinedColumn q480_37_516 q482_34_514 arc14 := by decide

/-- Saved transition indices 9199,615,9729. -/
private def arc15 : Letter := ⟨10,2,4,8,12,6,10⟩
private theorem arc15_valid : JoinedColumn q482_34_514 q482_38_557 arc15 := by decide

/-- Saved transition indices 3812,11252,10640. -/
private def arc16 : Letter := ⟨11,2,11,3,9,0,1⟩
private theorem arc16_valid : JoinedColumn q199_595_560 q383_394_480 arc16 := by decide

/-- Saved transition indices 7320,7435,9120. -/
private def arc17 : Letter := ⟨6,14,7,15,9,0,0⟩
private theorem arc17_valid : JoinedColumn q383_394_480 q285_156_480 arc17 := by decide

/-- Saved transition indices 5516,2920,9137. -/
private def arc18 : Letter := ⟨15,11,7,14,11,4,4⟩
private theorem arc18_valid : JoinedColumn q285_156_480 q561_114_494 arc18 := by decide

/-- Saved transition indices 10684,2128,9357. -/
private def arc19 : Letter := ⟨10,2,4,8,13,8,12⟩
private theorem arc19_valid : JoinedColumn q561_114_494 q482_38_559 arc19 := by decide

/-- Saved transition indices 3814,11259,10655. -/
private def arc20 : Letter := ⟨11,3,12,5,11,3,4⟩
private theorem arc20_valid : JoinedColumn q199_595_560 q503_386_374 arc20 := by decide

/-- Saved transition indices 9609,7373,7036. -/
private def arc21 : Letter := ⟨10,2,5,11,7,16,10⟩
private theorem arc21_valid : JoinedColumn q503_386_374 q482_91_266 arc21 := by decide

/-- Saved transition indices 9199,1706,5136. -/
private def arc22 : Letter := ⟨10,2,4,8,10,1,8⟩
private theorem arc22_valid : JoinedColumn q482_91_266 q482_38_522 arc22 := by decide

/-- Saved transition indices 9199,719,9970. -/
private def arc23 : Letter := ⟨10,2,4,8,16,14,6⟩
private theorem arc23_valid : JoinedColumn q482_38_522 q482_38_615 arc23 := by decide

/-- Saved transition indices 3810,11251,10640. -/
private def arc24 : Letter := ⟨11,2,11,3,9,0,1⟩
private theorem arc24_valid : JoinedColumn q199_595_560 q342_353_480 arc24 := by decide

/-- Saved transition indices 6510,6631,9147. -/
private def arc25 : Letter := ⟨0,2,4,9,12,6,6⟩
private theorem arc25_valid : JoinedColumn q342_353_480 q203_39_537 arc25 := by decide

/-- Saved transition indices 3940,755,10183. -/
private def arc26 : Letter := ⟨15,11,4,8,17,16,13⟩
private theorem arc26_valid : JoinedColumn q203_39_537 q561_38_637 arc26 := by decide

/-- Saved transition indices 10684,719,12072. -/
private def arc27 : Letter := ⟨10,2,4,8,16,14,12⟩
private theorem arc27_valid : JoinedColumn q561_38_637 q482_38_635 arc27 := by decide

theorem entry_common : Entry q199_636_601 := by decide
theorem entry_one_sixty : Entry q199_595_560 := by decide

theorem saved_loop : JoinedColumn q199_639_639 q199_639_639 arc6 := arc6_valid

theorem pad_loop (n k : Nat) (z : JointState) (h : Walk n q199_639_639 z) :
    Walk (n+k) q199_639_639 z := by
  induction k with
  | zero => exact h
  | succ k ih => exact Walk.cons arc6 saved_loop ih

private theorem prepend_two (n : Nat) (z : JointState) (h : Walk n q199_639_639 z) :
    Walk (n+2) q199_636_601 z := by
  exact Walk.cons arc0 arc0_valid (Walk.cons arc1 arc1_valid h)

theorem suffix_zero : Walk 4 q199_639_639 q38_635_484 := by
  apply Walk.cons arc2 arc2_valid
  apply Walk.cons arc3 arc3_valid
  apply Walk.cons arc4 arc4_valid
  exact Walk.cons arc5 arc5_valid (Walk.nil q38_635_484)

theorem finish_zero : Finish 0 q38_635_484 ⟨1,1,0,0,0,0,2⟩ 2 6 := by decide

theorem padded_zero (k : Nat) : ProjectionWitness 0 (6+k) := by
  refine ⟨q199_636_601,q38_635_484,⟨1,1,0,0,0,0,2⟩,2,6,entry_common,?_,finish_zero⟩
  have h := prepend_two (4+k) q38_635_484
    (pad_loop 4 k q38_635_484 suffix_zero)
  have length : (4+k)+2=6+k := by omega
  simpa only [length] using h

theorem all_lengths_zero (n : Nat) (hn : 6≤n) : ProjectionWitness 0 n := by
  have length : 6+(n-6)=n := by omega
  simpa only [length] using padded_zero (n-6)

theorem suffix_eighty : Walk 5 q199_639_639 q635_482_116 := by
  apply Walk.cons arc7 arc7_valid
  apply Walk.cons arc8 arc8_valid
  apply Walk.cons arc9 arc9_valid
  apply Walk.cons arc10 arc10_valid
  exact Walk.cons arc11 arc11_valid (Walk.nil q635_482_116)

theorem finish_eighty : Finish 80 q635_482_116 ⟨0,0,0,0,1,1,8⟩ 8 15 := by decide

theorem padded_eighty (k : Nat) : ProjectionWitness 80 (7+k) := by
  refine ⟨q199_636_601,q635_482_116,⟨0,0,0,0,1,1,8⟩,8,15,entry_common,?_,finish_eighty⟩
  have h := prepend_two (5+k) q635_482_116
    (pad_loop 5 k q635_482_116 suffix_eighty)
  have length : (5+k)+2=7+k := by omega
  simpa only [length] using h

theorem all_lengths_eighty (n : Nat) (hn : 7≤n) : ProjectionWitness 80 n := by
  have length : 7+(n-7)=n := by omega
  simpa only [length] using padded_eighty (n-7)

theorem saved_one_sixty_0 : Walk 4 q199_595_560 q482_38_557 := by
  apply Walk.cons arc12 arc12_valid
  apply Walk.cons arc13 arc13_valid
  apply Walk.cons arc14 arc14_valid
  exact Walk.cons arc15 arc15_valid (Walk.nil q482_38_557)

theorem finish_one_sixty_0 : Finish 160 q482_38_557 ⟨1,1,1,1,1,1,5⟩ 14 11 := by decide

theorem finite_one_sixty_0 : ProjectionWitness 160 4 := by
  exact ⟨q199_595_560,q482_38_557,⟨1,1,1,1,1,1,5⟩,14,11,entry_one_sixty,
    saved_one_sixty_0,finish_one_sixty_0⟩

theorem saved_one_sixty_1 : Walk 4 q199_595_560 q482_38_559 := by
  apply Walk.cons arc16 arc16_valid
  apply Walk.cons arc17 arc17_valid
  apply Walk.cons arc18 arc18_valid
  exact Walk.cons arc19 arc19_valid (Walk.nil q482_38_559)

theorem finish_one_sixty_1 : Finish 160 q482_38_559 ⟨1,1,1,1,1,1,5⟩ 14 13 := by decide

theorem finite_one_sixty_1 : ProjectionWitness 160 4 := by
  exact ⟨q199_595_560,q482_38_559,⟨1,1,1,1,1,1,5⟩,14,13,entry_one_sixty,
    saved_one_sixty_1,finish_one_sixty_1⟩

theorem saved_one_sixty_2 : Walk 4 q199_595_560 q482_38_615 := by
  apply Walk.cons arc20 arc20_valid
  apply Walk.cons arc21 arc21_valid
  apply Walk.cons arc22 arc22_valid
  exact Walk.cons arc23 arc23_valid (Walk.nil q482_38_615)

theorem finish_one_sixty_2 : Finish 160 q482_38_615 ⟨1,1,1,1,1,1,5⟩ 14 10 := by decide

theorem finite_one_sixty_2 : ProjectionWitness 160 4 := by
  exact ⟨q199_595_560,q482_38_615,⟨1,1,1,1,1,1,5⟩,14,10,entry_one_sixty,
    saved_one_sixty_2,finish_one_sixty_2⟩

theorem saved_one_sixty_3 : Walk 4 q199_595_560 q482_38_635 := by
  apply Walk.cons arc24 arc24_valid
  apply Walk.cons arc25 arc25_valid
  apply Walk.cons arc26 arc26_valid
  exact Walk.cons arc27 arc27_valid (Walk.nil q482_38_635)

theorem finish_one_sixty_3 : Finish 160 q482_38_635 ⟨1,1,1,1,1,1,5⟩ 14 10 := by decide

theorem finite_one_sixty_3 : ProjectionWitness 160 4 := by
  exact ⟨q199_595_560,q482_38_635,⟨1,1,1,1,1,1,5⟩,14,10,entry_one_sixty,
    saved_one_sixty_3,finish_one_sixty_3⟩

/-- Base160 has only the selected finite witnesses here; no eventual language is claimed. -/
theorem selected_allowed_bases : ProjectionWitness 0 6 ∧ ProjectionWitness 80 7 ∧ ProjectionWitness 160 4 := by
  exact ⟨padded_zero 0,padded_eighty 0,finite_one_sixty_0⟩

#print axioms saved_loop
#print axioms pad_loop
#print axioms all_lengths_zero
#print axioms all_lengths_eighty
#print axioms finite_one_sixty_0
#print axioms finite_one_sixty_1
#print axioms finite_one_sixty_2
#print axioms finite_one_sixty_3
#print axioms selected_allowed_bases
end W20ScalarT240.Terminal5SevenRowProjection
