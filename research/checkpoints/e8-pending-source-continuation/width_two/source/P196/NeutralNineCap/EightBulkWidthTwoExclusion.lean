import P196.NeutralNineCap.EightBulkPhaseOneMassCover
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction
import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenCharge

/-! A proposed physical width-two exclusion for the SAME complete return.
Every source row, exterior inlet and scan carry comes from the original
positive 304*k return, including its closing edge. The odd last-cell law
reuses accepted LocalColumns at an interior index. The even terminal law
uses the separate complete-window boundary theorem.

DEPENDENT SOURCE ONLY: MassCover, EvenTerminalBoundary and the scalar
obstruction are uncompiled prerequisites. LocalColumns and EvenCharge
are accepted separately; an actual compatible input containing both is
still required. Their separate original615+one-target maps are not a
materialized617 union. This file makes no native acceptance claim.
-/
namespace NeutralNineCap.EightBulkWidthTwoExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open Agent2Exterior PaperMod11
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkMass
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "savedWidthTwoEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "savedWidthTwoWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "savedWidthTwoPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "savedWidthTwoSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "savedWidthTwoCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "savedWidthTwoLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "savedWidthTwoLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "savedWidthTwoAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))
macro "savedWidthTwoHighLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_prefix_length))

private def firstCell (k : Nat) (R : Nat → List Nat) (t : Nat) : Nat :=
  cell (periodicRow (304*k) R t) 0

private def lastCell (k : Nat) (R : Nat → List Nat) (t : Nat) : Nat :=
  cell (periodicRow (304*k) R t) 1

/-- The actual forward carry before the last cell of a width-two cap. -/
private def actualLow (k : Nat) (R : Nat → List Nat) (t : Nat) : Nat :=
  lowAt (fullRow k R t) (lowIn t) 9

private def fixedHigh1 : Nat := (tableFrame 1).highIn
private def fixedHigh2 : Nat := (tableFrame 2).highIn
private def fixedTerminal : Nat :=
  (tableFrame 2).targetRight.headD 0-(tableFrame 2).lowHead0.headD 0

private theorem drop_all (Q : List Nat) : Q.drop Q.length=[] := by
  induction Q with
  | nil => rfl
  | cons _a Q ih => exact ih

private theorem take_all (Q : List Nat) : Q.take Q.length=Q := by
  induction Q with
  | nil => rfl
  | cons a Q ih =>
      change a::Q.take Q.length=a::Q
      exact congrArg (List.cons a) ih

private theorem list_two (Q : List Nat) (hQ : Q.length=2) :
    Q=[Q.getD 0 0,Q.getD 1 0] := by
  cases Q with
  | nil => simp only [List.length_nil] at hQ <;> omega
  | cons _a Q =>
      cases Q with
      | nil => simp only [List.length_cons,List.length_nil] at hQ <;> omega
      | cons _b Q =>
          cases Q with
          | nil => rfl
          | cons _c Q =>
              simp only [List.length_cons,List.length_nil] at hQ <;> omega

private theorem cap_length (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    (periodicRow (304*k) R t).length=2 :=
  (savedWidthTwoWidth k R hk h t).trans hw

private theorem full_length (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    (fullRow k R t).length=10 := by
  simp only [fullRow,List.length_append,(savedWidthTwoPorts t).1,
    cap_length k R hk h hw t]

private theorem cap_bounded (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (t : Nat) :
    bounded (periodicRow (304*k) R t) := by
  intro x hx
  exact (savedWidthTwoEdge k R hk h t).1 x
    (List.mem_append_right (word t) hx)

private theorem first_bound (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (t : Nat) :
    firstCell k R t<=18 :=
  savedWidthTwoCellBound _ (cap_bounded k R hk h t) 0

private theorem last_bound (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (t : Nat) :
    lastCell k R t<=18 :=
  savedWidthTwoCellBound _ (cap_bounded k R hk h t) 1

private theorem actual_low_bound (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (t : Nat) :
    actualLow k R t<=1 :=
  savedWidthTwoLowBound (fullRow k R t) (savedWidthTwoEdge k R hk h t).1
    (lowIn t) 9 (low_in_le t)

private theorem cap_as_pair (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    periodicRow (304*k) R t=[firstCell k R t,lastCell k R t] := by
  simpa only [firstCell,lastCell,cell] using
    list_two (periodicRow (304*k) R t) (cap_length k R hk h hw t)

private theorem full_last_cell (k : Nat) (R : Nat → List Nat) (t : Nat) :
    cell (fullRow k R t) 9=lastCell k R t := by
  have hg := savedWidthTwoAppendGet (word t) (periodicRow (304*k) R t) 1
  change (word t++periodicRow (304*k) R t).getD 9 0=
    (periodicRow (304*k) R t).getD 1 0
  simpa only [(savedWidthTwoPorts t).1] using hg

private theorem full_last_reverse (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    (fullRow k R t).reverse.headD 0=lastCell k R t := by
  change (word t++periodicRow (304*k) R t).reverse.headD 0=_
  rw [cap_as_pair k R hk h hw t]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.headD]

private theorem full_high_terminal (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t hi : Nat) :
    highAt (fullRow k R t) hi 10=hi := by
  change exitCarry ((fullRow k R t).drop 10).reverse hi=hi
  rw [← full_length k R hk h hw t,drop_all] <;> rfl

private theorem full_exit_last (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    exitCarry (fullRow k R t) (lowIn t)=
      (lastCell k R t+actualLow k R t)/10 := by
  have hs := savedWidthTwoLowSucc (fullRow k R t) (lowIn t) 9
    (show 9<(fullRow k R t).length by rw [full_length k R hk h hw t]; decide)
  have ht : lowAt (fullRow k R t) (lowIn t) 10=
      exitCarry (fullRow k R t) (lowIn t) := by
    change exitCarry ((fullRow k R t).take 10) (lowIn t)=_
    rw [← full_length k R hk h hw t,take_all]
  rw [ht,full_last_cell k R t] at hs
  exact hs

private theorem fixed_high1_bound : fixedHigh1<=1 :=
  (table_shape 1 (by decide)).highIn

private theorem fixed_high2_bound : fixedHigh2<=1 :=
  (table_shape 2 (by decide)).highIn

private theorem crop_small (q : Nat) (hq : q=1 ∨ q=2) :
    (tableFrame q).targetLeft.length=0 := by
  have hs := (savedWidthTwoSchedule (show Fin 304 from ⟨q,by omega⟩)).2.1
  have hb := (savedWidthTwoSchedule (show Fin 304 from ⟨q,by omega⟩)).2.2.2
  have h0 : shift q=0 := by
    unfold shift phase
    omega
  have h1 : shift (NeutralNineCap.EightBulkRotation.next q)=0 := by
    unfold shift phase NeutralNineCap.EightBulkRotation.next
    omega
  have h76 : q%76=q := Nat.mod_eq_of_lt (by omega)
  rw [h0,h1,h76,Nat.zero_add] at hs
  rw [h76] at hb
  omega

private theorem table_crop (q j : Nat) (hq : q=1 ∨ q=2) :
    (tableFrame ((q+304*j)%76)).targetLeft.length=0 := by
  have h76 : (q+304*j)%76=q := by omega
  simpa only [h76] using crop_small q hq

private theorem actual_crop (q j : Nat) (hq : q=1 ∨ q=2) :
    (rightFrameAt (q+304*j)).targetLeft.length=0 := by
  simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
    using table_crop q j hq

private theorem phase_two_high_length (j : Nat) :
    (tableFrame ((2+304*j)%76)).highLeft0.length=1 := by
  have he : (2+304*j)%2=0 := by omega
  simpa only [he,Nat.sub_zero] using savedWidthTwoHighLength (2+304*j)

/-- The odd edge uses the actual last-cell inlet from the same source row. -/
private theorem odd_equation (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (j : Nat) :
    lastCell k R (2+304*j)=
      (lastCell k R (1+304*j)+actualLow k R (1+304*j))%10+
      (lastCell k R (1+304*j)+fixedHigh1)%10 := by
  let t := 1+304*j
  have hc : (rightFrameAt t).targetLeft.length=0 :=
    actual_crop 1 j (Or.inl rfl)
  have ho : t%2≠0 := by dsimp only [t]; omega
  have hs := right_cap_interior_step t 9
    (fullRow k R t) (fullRow k R (t+1)) (savedWidthTwoEdge k R hk h t)
    (by decide)
    (by rw [full_length k R hk h hw t]; decide)
    (by rw [hc]; decide)
    (by rw [hc,full_length k R hk h hw (t+1)]; decide)
  simp only [hc,Nat.sub_zero,ho,ite_false] at hs
  change cell (fullRow k R (t+1)) 9=
    (cell (fullRow k R t) 9+lowAt (fullRow k R t) (rightFrameAt t).lowIn 9)%10+
    (cell (fullRow k R t) 9+highAt (fullRow k R t) (rightFrameAt t).highIn 10)%10 at hs
  rw [full_last_cell k R (t+1),full_last_cell k R t,
    full_high_terminal k R hk h hw t (rightFrameAt t).highIn] at hs
  change lastCell k R (t+1)=
    (lastCell k R t+actualLow k R t)%10+
    (lastCell k R t+(tableFrame (t%76)).highIn)%10 at hs
  have hn : t+1=2+304*j := by dsimp only [t]; omega
  have hf : t%76=1 := by dsimp only [t]; omega
  simpa only [hn,hf,t,fixedHigh1] using hs

/-- The even edge uses the complete terminal output, not an interior extrapolation. -/
private theorem terminal_equation (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (j : Nat) :
    fixedTerminal=
      (lastCell k R (2+304*j)+actualLow k R (2+304*j))/10+
      (lastCell k R (2+304*j)+fixedHigh2)%10 := by
  let t := 2+304*j
  have hs := EightBulkEvenTerminalBoundary.even_edge_last_output t
    (periodicRow (304*k) R t) (fullRow k R (t+1))
    (by rw [cap_length k R hk h hw t]; decide)
    (savedWidthTwoEdge k R hk h t)
    (table_crop 2 j (Or.inr rfl))
    (phase_two_high_length j)
    ((full_length k R hk h hw t).trans (full_length k R hk h hw (t+1)).symm)
  change (tableFrame (t%76)).targetRight.headD 0=
    (tableFrame (t%76)).lowHead0.headD 0+
      exitCarry (fullRow k R t) (lowIn t)+
      ((fullRow k R t).reverse.headD 0+(tableFrame (t%76)).highIn)%10 at hs
  have hf : t%76=2 := by dsimp only [t]; omega
  rw [full_exit_last k R hk h hw t,full_last_reverse k R hk h hw t,hf] at hs
  dsimp only [t] at hs
  dsimp only [fixedTerminal,fixedHigh2]
  omega

private theorem cap_sum (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (t : Nat) :
    (periodicRow (304*k) R t).sum=firstCell k R t+lastCell k R t := by
  rw [cap_as_pair k R hk h hw t]
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero]

private theorem common_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hw : (R 0).length=2) (j : Nat) :
    (firstCell k R (1+304*j)+22-lastCell k R (1+304*j))%11=
      (firstCell k R 1+22-lastCell k R 1)%11 := by
  have hc := phase_one_lap_charge k R hk h j
  rw [cap_as_pair k R hk h hw 1,cap_as_pair k R hk h hw (1+304*j)] at hc
  simp only [alternatingSum,Int.sub_zero] at hc
  have hb0 := last_bound k R hk h 1
  have hbj := last_bound k R hk h (1+304*j)
  omega

/-- A complete physical E8 right cap cannot have width two.
The return period remains the original positive 304*k. No selected
inlet, reference-prefix premise or independently periodic row is used. -/
theorem returning_right_caps_width_ne_two (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    (R 0).length≠2 := by
  intro hw
  classical
  have hmass : ∀ r : Fin 9, ∃ j : Fin 9,
      (periodicRow (304*k) R (1+304*j.val)).sum%9=r.val := by
    intro r
    exact EightBulkPhaseOneMassCover.phase_one_mass_covers_mod9 k R hk h r
  let pick : Fin 9 → Fin 9 := fun r => Classical.choose (hmass r)
  have hpick (r : Fin 9) :
      (periodicRow (304*k) R (1+304*(pick r).val)).sum%9=r.val :=
    Classical.choose_spec (hmass r)
  let a : Fin 9 → Nat := fun r => firstCell k R (1+304*(pick r).val)
  let b : Fin 9 → Nat := fun r => lastCell k R (1+304*(pick r).val)
  let x : Fin 9 → Nat := fun r => lastCell k R (2+304*(pick r).val)
  let l : Fin 9 → Nat := fun r => actualLow k R (1+304*(pick r).val)
  let l2 : Fin 9 → Nat := fun r => actualLow k R (2+304*(pick r).val)
  apply EightBulkWidthTwoScalarObstruction.nine_residue_family_impossible
    ((firstCell k R 1+22-lastCell k R 1)%11)
    fixedTerminal fixedHigh1 fixedHigh2
    fixed_high1_bound fixed_high2_bound a b x l l2
  · intro r
    exact first_bound k R hk h (1+304*(pick r).val)
  · intro r
    exact last_bound k R hk h (1+304*(pick r).val)
  · intro r
    exact last_bound k R hk h (2+304*(pick r).val)
  · intro r
    exact actual_low_bound k R hk h (1+304*(pick r).val)
  · intro r
    exact actual_low_bound k R hk h (2+304*(pick r).val)
  · intro r
    exact odd_equation k R hk h hw (pick r).val
  · intro r
    exact terminal_equation k R hk h hw (pick r).val
  · intro r
    exact common_charge k R hk h hw (pick r).val
  · intro r
    have hm := hpick r
    rw [cap_sum k R hk h hw (1+304*(pick r).val)] at hm
    exact hm

#print axioms returning_right_caps_width_ne_two

end NeutralNineCap.EightBulkWidthTwoExclusion
