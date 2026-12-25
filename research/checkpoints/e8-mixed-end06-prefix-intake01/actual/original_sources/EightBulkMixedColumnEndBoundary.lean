import P196.NeutralNineCap.EightBulkLocalColumns

/-! A boundary restriction on the SAME complete E8 right-cap return.
The original crop-following window starting at phase0 has anchor10 on
rows0--7 and anchor9 on rows8--9. Its last two observed cells are therefore
the actual cap heads. The phase8 edge fixes every such head below9.

Both reverse carries below come from the SAME omitted source tail and
the original exterior high inlet. The complete positive304*k return and
its closing edge are retained. No ten-head relabeling, arbitrary-start
placement exclusion, D13 cycle exclusion, or cap nonexistence follows.

EightBulkLocalColumns is an explicitly pending source dependency.
This source has not been compiled. -/
namespace NeutralNineCap.EightBulkMixedColumnEndBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMixedEndEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingMixedEndWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingMixedEndPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingMixedEndSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingMixedEndAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))
macro "existingMixedEndHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingMixedEndHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

/-- The actual cap head, with the full original return used periodically. -/
def capHead (k : Nat) (R : Nat → List Nat) (i : Nat) : Nat :=
  (periodicRow (304*k) R i).getD 0 0

/-- Original phase0 crop-following anchor for the ten displayed rows. -/
def mixedAnchor (i : Nat) : Nat := if i<8 then 10 else 9

/-- Second cap cell on rows0--7, then cap head on rows8--9. -/
def mixedValue (k : Nat) (R : Nat → List Nat) (i : Nat) : Nat :=
  column k R 0 mixedAnchor i 1

private theorem head_readout (k : Nat) (R : Nat → List Nat) (i : Nat) :
    cell (fullRow k R i) 8=capHead k R i := by
  have h := existingMixedEndAppendGet (word i) (periodicRow (304*k) R i) 0
  have hw : (word i).length=8 := (existingMixedEndPorts i).1
  simpa only [hw,Nat.add_zero,cell,fullRow,capHead] using h

private theorem crop_eight :
    (rightFrameAt 8).targetLeft.length=0 := by
  have hs := (existingMixedEndSchedule (show Fin 304 from ⟨8,by decide⟩)).2.1
  have hb := (existingMixedEndSchedule (show Fin 304 from ⟨8,by decide⟩)).2.2.2
  change (1:Nat)=(1+(tableFrame 8).targetLeft.length)%8 at hs
  change (tableFrame 8).targetLeft.length<2 at hb
  have hz : (tableFrame 8).targetLeft.length=0 := by omega
  simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hz

private theorem word_eight_low (k : Nat) (R : Nat → List Nat) :
    lowAt (fullRow k R 8) (rightFrameAt 8).lowIn 8=0 := by
  have h := ((existingMixedEndPorts 8).2.2.2.2.1
    (show Fin 2 from ⟨0,by decide⟩)).1
  change exitCarry (word 8) 0=0
  exact h

private theorem word_eight_last (k : Nat) (R : Nat → List Nat) :
    cell (fullRow k R 8) 7=0 := by
  rfl

private theorem head_carry_eight (k : Nat) (R : Nat → List Nat) :
    highAt (fullRow k R 8) (rightFrameAt 8).highIn 9=
      omittedCarry 1 (304*k) R 8 := by
  rfl

/-- Exact phase8 head update, including the actual binary omitted-tail
carry. Width1 is included, with the original exterior as that carry. -/
theorem phase_eight_head_response (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) :
    omittedCarry 1 (304*k) R 8<=1 ∧
    capHead k R 9=capHead k R 8%10+
      (capHead k R 8+omittedCarry 1 (304*k) R 8)/10 := by
  have hedge : Accept (rightFrameAt 8) (fullRow k R 8) (fullRow k R 9) :=
    existingMixedEndEdge k R hk h 8
  have hlen (i : Nat) : 9<=(fullRow k R i).length := by
    have hw : (word i).length=8 := (existingMixedEndPorts i).1
    have hr := existingMixedEndWidth k R hk h i
    simp only [fullRow,List.length_append,hw,hr]
    omega
  have hhi : (rightFrameAt 8).highIn<=1 := by
    exact (N76UniformCapGluing.table_shape 8 (by decide)).highIn
  have hb9 := existingMixedEndHighBound (fullRow k R 8) hedge.1
    (rightFrameAt 8).highIn 9 hhi
  have hb8 := existingMixedEndHighBound (fullRow k R 8) hedge.1
    (rightFrameAt 8).highIn 8 hhi
  have hb : omittedCarry 1 (304*k) R 8<=1 := by
    simpa only [head_carry_eight] using hb9
  have hs := existingMixedEndHighSucc (fullRow k R 8)
    (rightFrameAt 8).highIn 8 (by have hh := hlen 8; omega)
  rw [head_readout k R 8,head_carry_eight k R] at hs
  have hstep := right_cap_interior_step 8 8 (fullRow k R 8) (fullRow k R 9)
    hedge (by decide) (by have hh := hlen 8; omega)
    (by rw [crop_eight]; omega)
    (by rw [crop_eight]; have hh := hlen 9; omega)
  have heven : (8:Nat)%2=0 := by decide
  have heq :
      cell (fullRow k R 9) 8=
        (cell (fullRow k R 8) 8+
          lowAt (fullRow k R 8) (rightFrameAt 8).lowIn 8)%10+
        (cell (fullRow k R 8) 7+
          highAt (fullRow k R 8) (rightFrameAt 8).highIn 8)%10 := by
    simpa only [crop_eight,Nat.sub_zero,heven,ite_true,cell] using hstep
  rw [head_readout k R 9,head_readout k R 8,
    word_eight_low k R,word_eight_last k R] at heq
  have hb10 : highAt (fullRow k R 8) (rightFrameAt 8).highIn 8<10 := by omega
  simp only [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt hb10] at heq
  refine ⟨hb,?_⟩
  exact heq.trans (congrArg (fun z : Nat => capHead k R 8%10+z) hs)

/-- Every actual head from0 through8 is fixed across this specific
original phase8 edge. No independent reverse inlet is assumed. -/
theorem phase_eight_small_head_fixed (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) (hsmall : capHead k R 8<=8) :
    capHead k R 9=capHead k R 8 := by
  obtain ⟨hb,he⟩ := phase_eight_head_response k R hk h hwidth
  omega

/-- A family of mixed-column placement exclusions: its last two values
cannot differ when the row8 value is below9. The earlier eight observed
coefficients and every low-bit observation are unrestricted. -/
theorem mixed_last_pair_fixed (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 2<=(R 0).length) (hsmall : mixedValue k R 8<=8) :
    mixedValue k R 9=mixedValue k R 8 := by
  have h8 : mixedValue k R 8=capHead k R 8 := by
    change cell (fullRow k R 8) 8=capHead k R 8
    exact head_readout k R 8
  have h9 : mixedValue k R 9=capHead k R 9 := by
    change cell (fullRow k R 9) 8=capHead k R 9
    exact head_readout k R 9
  have hs : capHead k R 8<=8 := by simpa only [h8] using hsmall
  have hr := phase_eight_small_head_fixed k R hk h (by omega) hs
  simpa only [h8,h9] using hr

#print axioms phase_eight_head_response
#print axioms phase_eight_small_head_fixed
#print axioms mixed_last_pair_fixed

end NeutralNineCap.EightBulkMixedColumnEndBoundary
