import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

The first-cap ports below belong to one actual positive 304*k return.
They are obtained from the accepted bulk rows and the actual adjacent
edge, rather than from independently selected reverse inlets.

A cut inside the cap carries the original prefix transport. In particular,
the reverse port at the cut is not itself set to the first-cap constant.
For the shifted four-edge coordinates, phase three has its coefficient
and low scan at 7+r, but its reverse-next scan at 8+r.

No interval occurrence, closed walk, or exclusion of a local cycle is
asserted. The final endpoint is conditional on the actual first phase-six
coefficient being at most eight. All five endpoints remain uncompiled.
-/
namespace NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingPhaseTwoSixEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingPhaseTwoSixWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingPhaseTwoSixFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingPhaseTwoSixPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingPhaseTwoSixHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingPhaseTwoSixHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private theorem full_length
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (word u).length=8 := (existingPhaseTwoSixPorts u).1
  have width := existingPhaseTwoSixWidth k R hk h u
  simp only [fullRow,List.length_append,hw,width]

private theorem even_port_scalar (h7 h8 : Nat)
    (b8 : h8≤1)
    (edge : 4=(14+h7)%10) (scan : h7=(9+h8)/10) :
    h7=0 ∧ h8=0 := by
  omega

private theorem odd_port_scalar (h8 : Nat) (b8 : h8≤1)
    (edge : 9=4+(4+h8)%10) : h8=1 := by
  omega

private theorem even_bulk_reverse
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u : Nat) (hu : u=2 ∨ u=4 ∨ u=6) :
    highAt (fullRow k R u) (rightFrameAt u).highIn 7=0 ∧
    highAt (fullRow k R u) (rightFrameAt u).highIn 8=0 := by
  have actual := existingPhaseTwoSixEdge k R hk h u
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have parity : u%2=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have a6 : cell (fullRow k R u) 6=14 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have a7 : cell (fullRow k R u) 7=9 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have l7 : lowAt (fullRow k R u) (rightFrameAt u).lowIn 7=1 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have target : cell (fullRow k R (u+1)) 7=4 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have edge := right_cap_interior_step u 7
    (fullRow k R u) (fullRow k R (u+1)) actual (by omega)
    (by rw [full_length k R hk h]; omega) (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,full_length k R hk h]; omega)
  rw [if_pos parity,crop,Nat.sub_zero] at edge
  change cell (fullRow k R (u+1)) 7=
    (cell (fullRow k R u) 7+
      lowAt (fullRow k R u) (rightFrameAt u).lowIn 7)%10+
    (cell (fullRow k R u) 6+
      highAt (fullRow k R u) (rightFrameAt u).highIn 7)%10 at edge
  rw [target,a7,l7,a6] at edge
  change 4=0+(14+highAt (fullRow k R u) (rightFrameAt u).highIn 7)%10 at edge
  rw [Nat.zero_add] at edge
  have scan := existingPhaseTwoSixHighSucc (fullRow k R u)
    (rightFrameAt u).highIn 7 (by rw [full_length k R hk h]; omega)
  rw [a7] at scan
  exact even_port_scalar _ _
    (existingPhaseTwoSixHighBound _ actual.1 _ 8
      (existingPhaseTwoSixFrameHigh u)) edge scan

private theorem odd_bulk_reverse
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u : Nat) (hu : u=3 ∨ u=5) :
    highAt (fullRow k R u) (rightFrameAt u).highIn 8=1 := by
  have actual := existingPhaseTwoSixEdge k R hk h u
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases hu with rfl | rfl <;> rfl
  have parity : ¬u%2=0 := by
    rcases hu with rfl | rfl <;> decide
  have a7 : cell (fullRow k R u) 7=4 := by
    rcases hu with rfl | rfl <;> rfl
  have l7 : lowAt (fullRow k R u) (rightFrameAt u).lowIn 7=0 := by
    rcases hu with rfl | rfl <;> rfl
  have target : cell (fullRow k R (u+1)) 7=9 := by
    rcases hu with rfl | rfl <;> rfl
  have edge := right_cap_interior_step u 7
    (fullRow k R u) (fullRow k R (u+1)) actual (by omega)
    (by rw [full_length k R hk h]; omega) (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,full_length k R hk h]; omega)
  rw [if_neg parity,crop,Nat.sub_zero] at edge
  change cell (fullRow k R (u+1)) 7=
    (cell (fullRow k R u) 7+
      lowAt (fullRow k R u) (rightFrameAt u).lowIn 7)%10+
    (cell (fullRow k R u) 7+
      highAt (fullRow k R u) (rightFrameAt u).highIn 8)%10 at edge
  rw [target,a7,l7] at edge
  exact odd_port_scalar _
    (existingPhaseTwoSixHighBound _ actual.1 _ 8
      (existingPhaseTwoSixFrameHigh u)) edge

/-- Exact first-cap low and reverse ports on the SAME return. -/
theorem returning_phase_two_six_left_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u : Nat) (hlo : 2≤u) (hhi : u≤6) :
    lowAt (fullRow k R u) (rightFrameAt u).lowIn 8=
      (if u%2=0 then 1 else 0) ∧
    highAt (fullRow k R u) (rightFrameAt u).highIn 8=
      (if u%2=0 then 0 else 1) := by
  have hcases : u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl,(even_bulk_reverse k R hk h 2 (Or.inl rfl)).2⟩
  · exact ⟨rfl,odd_bulk_reverse k R hk h 3 (Or.inl rfl)⟩
  · exact ⟨rfl,(even_bulk_reverse k R hk h 4 (Or.inr (Or.inl rfl))).2⟩
  · exact ⟨rfl,odd_bulk_reverse k R hk h 5 (Or.inr rfl)⟩
  · exact ⟨rfl,(even_bulk_reverse k R hk h 6 (Or.inr (Or.inr rfl))).2⟩

private theorem low_append_cut (P Q : List Nat) (li r : Nat) :
    lowAt (P++Q) li (P.length+r)=
      exitCarry (Q.take r) (exitCarry P li) := by
  induction P generalizing li with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add, lowAt, exitCarry]
  | cons a P ih =>
    have index : (a::P).length+r=(P.length+r)+1 := by
      simp only [List.length_cons]
      omega
    rw [index]
    change lowAt (P++Q) ((a+li)/10) (P.length+r)=
      exitCarry (Q.take r) (exitCarry P ((a+li)/10))
    exact ih ((a+li)/10)

private theorem high_append_cut (P Q : List Nat) (hi r : Nat) :
    highAt (P++Q) hi (P.length+r)=highAt Q hi r := by
  induction P with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a P ih =>
    have index : (a::P).length+r=(P.length+r)+1 := by
      simp only [List.length_cons]
      omega
    rw [index]
    change highAt (P++Q) hi (P.length+r)=highAt Q hi r
    exact ih

private theorem reverse_prefix_cut (Q : List Nat) (hi r : Nat) :
    exitCarry (Q.take r).reverse (highAt Q hi r)=highAt Q hi 0 := by
  have split := congrArg (fun Z : List Nat => exitCarry Z.reverse hi)
    (List.take_append_drop r Q)
  simpa only [List.reverse_append,exit_append,highAt,List.drop_zero] using split

private theorem actual_low_prefix
    (k : Nat) (R : Nat → List Nat) (u r : Nat) :
    lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+r)=
      exitCarry ((periodicRow (304*k) R u).take r) (lowIn u) := by
  have hw : (word u).length=8 := (existingPhaseTwoSixPorts u).1
  have base : exitCarry (word u) (rightFrameAt u).lowIn=lowIn u :=
    ((existingPhaseTwoSixPorts u).2.2.2.2.1
      ⟨lowIn u,by have hb := low_in_le u; omega⟩).1
  simpa only [fullRow,hw,base] using
    low_append_cut (word u) (periodicRow (304*k) R u)
      (rightFrameAt u).lowIn r

private theorem actual_reverse_prefix
    (k : Nat) (R : Nat → List Nat) (u r : Nat) :
    exitCarry ((periodicRow (304*k) R u).take r).reverse
      (highAt (fullRow k R u) (rightFrameAt u).highIn (8+r))=
      highAt (fullRow k R u) (rightFrameAt u).highIn 8 := by
  have hw : (word u).length=8 := (existingPhaseTwoSixPorts u).1
  have cut := high_append_cut (word u) (periodicRow (304*k) R u)
    (rightFrameAt u).highIn r
  have base := high_append_cut (word u) (periodicRow (304*k) R u)
    (rightFrameAt u).highIn 0
  simp only [hw,Nat.add_zero] at cut base
  change exitCarry ((periodicRow (304*k) R u).take r).reverse
    (highAt (word u++periodicRow (304*k) R u) (rightFrameAt u).highIn (8+r))=
    highAt (word u++periodicRow (304*k) R u) (rightFrameAt u).highIn 8
  rw [cut,base]
  exact reverse_prefix_cut _ _ r

/-- The actual cap prefix transports each first-cap port to the supplied
cut. The reverse cut scan remains the actual scan of the omitted suffix. -/
theorem returning_phase_two_six_prefix_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u r : Nat) (hlo : 2≤u) (hhi : u≤6) (hr : r≤(R 0).length) :
    ((periodicRow (304*k) R u).take r).length=r ∧
    lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+r)=
      exitCarry ((periodicRow (304*k) R u).take r)
        (if u%2=0 then 1 else 0) ∧
    exitCarry ((periodicRow (304*k) R u).take r).reverse
      (highAt (fullRow k R u) (rightFrameAt u).highIn (8+r))=
      (if u%2=0 then 0 else 1) := by
  have ports := returning_phase_two_six_left_ports k R hk h u hlo hhi
  have inlet : lowIn u=(if u%2=0 then 1 else 0) :=
    (actual_low_prefix k R u 0).symm.trans ports.1
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_take,existingPhaseTwoSixWidth k R hk h u,
      Nat.min_eq_left hr]
  · rw [actual_low_prefix,inlet]
  · exact (actual_reverse_prefix k R u r).trans ports.2

/-- The two short-prefix cases in the coordinates used by the reviewed
four-edge relation. The reverse-next phase-three entry is at index eight. -/
theorem returning_first_shifted_coordinates
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    [cell (fullRow k R 2) 6,
      lowAt (fullRow k R 2) (rightFrameAt 2).lowIn 6,
      highAt (fullRow k R 2) (rightFrameAt 2).highIn 6,
      cell (fullRow k R 3) 7,
      lowAt (fullRow k R 3) (rightFrameAt 3).lowIn 7,
      highAt (fullRow k R 3) (rightFrameAt 3).highIn 8,
      lowAt (fullRow k R 4) (rightFrameAt 4).lowIn 7,
      highAt (fullRow k R 4) (rightFrameAt 4).highIn 7,
      lowAt (fullRow k R 5) (rightFrameAt 5).lowIn 8,
      highAt (fullRow k R 5) (rightFrameAt 5).highIn 8]
        =[14,1,1,4,0,1,1,0,0,1] ∧
    [cell (fullRow k R 2) 7,
      lowAt (fullRow k R 2) (rightFrameAt 2).lowIn 7,
      highAt (fullRow k R 2) (rightFrameAt 2).highIn 7,
      lowAt (fullRow k R 3) (rightFrameAt 3).lowIn 8,
      lowAt (fullRow k R 4) (rightFrameAt 4).lowIn 8,
      highAt (fullRow k R 4) (rightFrameAt 4).highIn 8]
        =[9,1,0,0,1,0] := by
  have p3 := returning_phase_two_six_left_ports k R hk h 3 (by decide) (by decide)
  have p4 := returning_phase_two_six_left_ports k R hk h 4 (by decide) (by decide)
  have p5 := returning_phase_two_six_left_ports k R hk h 5 (by decide) (by decide)
  have e2 := even_bulk_reverse k R hk h 2 (Or.inl rfl)
  have e4 := even_bulk_reverse k R hk h 4 (Or.inr (Or.inl rfl))
  have a6 : cell (fullRow k R 2) 6=14 := rfl
  have hi6 := existingPhaseTwoSixHighSucc (fullRow k R 2)
    (rightFrameAt 2).highIn 6 (by rw [full_length k R hk h]; omega)
  rw [a6,e2.1] at hi6
  have hi6value : highAt (fullRow k R 2) (rightFrameAt 2).highIn 6=1 := hi6
  constructor
  · rw [hi6value,p3.2,e4.1,p5.2]
    rfl
  · rw [e2.1,p3.1,p4.1,p4.2]
    rfl

/-- Exact transported ports at a supplied shifted interval start.
The interval margin does not assert an occurrence or a closed walk.
The phase-three reverse prefix has length r, not r-1. -/
theorem returning_shifted_interval_start_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hr : 2≤r) (hmargin : r+n≤(R 0).length) :
    lowAt (fullRow k R 2) (rightFrameAt 2).lowIn (6+r)=
      exitCarry ((periodicRow (304*k) R 2).take (r-2)) 1 ∧
    exitCarry ((periodicRow (304*k) R 2).take (r-2)).reverse
      (highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+r))=0 ∧
    lowAt (fullRow k R 3) (rightFrameAt 3).lowIn (7+r)=
      exitCarry ((periodicRow (304*k) R 3).take (r-1)) 0 ∧
    exitCarry ((periodicRow (304*k) R 3).take r).reverse
      (highAt (fullRow k R 3) (rightFrameAt 3).highIn (8+r))=1 ∧
    lowAt (fullRow k R 4) (rightFrameAt 4).lowIn (7+r)=
      exitCarry ((periodicRow (304*k) R 4).take (r-1)) 1 ∧
    exitCarry ((periodicRow (304*k) R 4).take (r-1)).reverse
      (highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+r))=0 ∧
    lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r)=
      exitCarry ((periodicRow (304*k) R 5).take r) 0 ∧
    exitCarry ((periodicRow (304*k) R 5).take r).reverse
      (highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r))=1 ∧
    lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=
      exitCarry ((periodicRow (304*k) R 6).take r) 1 ∧
    exitCarry ((periodicRow (304*k) R 6).take r).reverse
      (highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r))=0 := by
  have p2 := returning_phase_two_six_prefix_ports k R hk h 2 (r-2)
    (by decide) (by decide) (by omega)
  have p3 := returning_phase_two_six_prefix_ports k R hk h 3 (r-1)
    (by decide) (by decide) (by omega)
  have p3next := returning_phase_two_six_prefix_ports k R hk h 3 r
    (by decide) (by decide) (by omega)
  have p4 := returning_phase_two_six_prefix_ports k R hk h 4 (r-1)
    (by decide) (by decide) (by omega)
  have p5 := returning_phase_two_six_prefix_ports k R hk h 5 r
    (by decide) (by decide) (by omega)
  have p6 := returning_phase_two_six_prefix_ports k R hk h 6 r
    (by decide) (by decide) (by omega)
  have index2 : 8+(r-2)=6+r := by omega
  have index3 : 8+(r-1)=7+r := by omega
  refine ⟨?_,?_,?_,p3next.2.2,?_,?_,p5.2.1,p5.2.2,p6.2.1,p6.2.2⟩
  · simpa only [index2] using p2.2.1
  · simpa only [index2] using p2.2.2
  · simpa only [index3] using p3.2.1
  · simpa only [index3] using p4.2.1
  · simpa only [index3] using p4.2.2

private theorem first_cell_update
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) (u : Nat) (hlo : 2≤u) (hhi : u≤5) :
    cell (fullRow k R (u+1)) 8=
      if u%2=0 then
        (cell (fullRow k R u) 8+1)%10+9
      else
        cell (fullRow k R u) 8%10+
          (cell (fullRow k R u) 8+
            highAt (fullRow k R u) (rightFrameAt u).highIn 9)%10 := by
  have actual := existingPhaseTwoSixEdge k R hk h u
  have ports := returning_phase_two_six_left_ports k R hk h u hlo (by omega)
  have hcases : u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl
  have a7 : cell (fullRow k R u) 7=(if u%2=0 then 9 else 4) := by
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl
  have edge := right_cap_interior_step u 8
    (fullRow k R u) (fullRow k R (u+1)) actual (by omega)
    (by rw [full_length k R hk h]; omega) (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,full_length k R hk h]; omega)
  rw [crop,Nat.sub_zero] at edge
  by_cases even : u%2=0
  · rw [if_pos even] at edge ⊢
    change cell (fullRow k R (u+1)) 8=
      (cell (fullRow k R u) 8+
        lowAt (fullRow k R u) (rightFrameAt u).lowIn 8)%10+
      (cell (fullRow k R u) 7+
        highAt (fullRow k R u) (rightFrameAt u).highIn 8)%10 at edge
    rw [ports.1,ports.2,a7] at edge
    simpa only [if_pos even] using edge
  · rw [if_neg even] at edge ⊢
    change cell (fullRow k R (u+1)) 8=
      (cell (fullRow k R u) 8+
        lowAt (fullRow k R u) (rightFrameAt u).lowIn 8)%10+
      (cell (fullRow k R u) 8+
        highAt (fullRow k R u) (rightFrameAt u).highIn 9)%10 at edge
    rw [ports.1] at edge
    simpa only [if_neg even,Nat.add_zero] using edge

private theorem zero_quotient_bound (a b : Nat) (scan : 0=(a+b)/10) :
    a≤9 := by
  omega

private theorem odd_first_decode (a y e : Nat)
    (he : e≤1) (hy : y≤8)
    (scan : (a+e)/10=1) (out : y=a%10+(a+e)%10) :
    a=10+y/2 ∧ e=y%2 := by
  omega

private theorem even_first_decode (a b : Nat)
    (ha : a≤9) (hb : 10≤b) (out : b=(a+1)%10+9) :
    b=10+a := by
  omega

private theorem half_le_eight (d : Nat) (hd : d≤8) : d/2≤8 := by
  omega

private theorem quarter_of_half (d : Nat) : (d/2)/2=d/4 := by
  omega

/-- A small actual first phase-six coefficient fixes the preceding first
coefficients and the two actual reverse-next bits. The parameter is the
actual coefficient, not its residue. This conditional profile asserts
neither an interval occurrence nor a closed walk. -/
theorem returning_phase_six_small_first_cap_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) (hsmall : cell (fullRow k R 6) 8≤8) :
    cell (fullRow k R 2) 8=cell (fullRow k R 6) 8/4 ∧
    cell (fullRow k R 3) 8=10+cell (fullRow k R 6) 8/4 ∧
    cell (fullRow k R 4) 8=cell (fullRow k R 6) 8/2 ∧
    cell (fullRow k R 5) 8=10+cell (fullRow k R 6) 8/2 ∧
    highAt (fullRow k R 3) (rightFrameAt 3).highIn 9=
      (cell (fullRow k R 6) 8/2)%2 ∧
    highAt (fullRow k R 5) (rightFrameAt 5).highIn 9=
      cell (fullRow k R 6) 8%2 := by
  let a2 := cell (fullRow k R 2) 8
  let a3 := cell (fullRow k R 3) 8
  let a4 := cell (fullRow k R 4) 8
  let a5 := cell (fullRow k R 5) 8
  let d := cell (fullRow k R 6) 8
  let b3 := highAt (fullRow k R 3) (rightFrameAt 3).highIn 9
  let b5 := highAt (fullRow k R 5) (rightFrameAt 5).highIn 9
  have p2 := returning_phase_two_six_left_ports k R hk h 2 (by decide) (by decide)
  have p3 := returning_phase_two_six_left_ports k R hk h 3 (by decide) (by decide)
  have p4 := returning_phase_two_six_left_ports k R hk h 4 (by decide) (by decide)
  have p5 := returning_phase_two_six_left_ports k R hk h 5 (by decide) (by decide)
  have e2 := first_cell_update k R hk h hw 2 (by decide) (by decide)
  have e3 := first_cell_update k R hk h hw 3 (by decide) (by decide)
  have e4 := first_cell_update k R hk h hw 4 (by decide) (by decide)
  have e5 := first_cell_update k R hk h hw 5 (by decide) (by decide)
  change a3=(a2+1)%10+9 at e2
  change a4=a3%10+(a3+b3)%10 at e3
  change a5=(a4+1)%10+9 at e4
  change d=a5%10+(a5+b5)%10 at e5
  have hi2 := existingPhaseTwoSixHighSucc (fullRow k R 2)
    (rightFrameAt 2).highIn 8 (by rw [full_length k R hk h]; omega)
  have hi3 := existingPhaseTwoSixHighSucc (fullRow k R 3)
    (rightFrameAt 3).highIn 8 (by rw [full_length k R hk h]; omega)
  have hi4 := existingPhaseTwoSixHighSucc (fullRow k R 4)
    (rightFrameAt 4).highIn 8 (by rw [full_length k R hk h]; omega)
  have hi5 := existingPhaseTwoSixHighSucc (fullRow k R 5)
    (rightFrameAt 5).highIn 8 (by rw [full_length k R hk h]; omega)
  rw [p2.2] at hi2
  rw [p3.2] at hi3
  rw [p4.2] at hi4
  rw [p5.2] at hi5
  change 0=(a2+highAt (fullRow k R 2) (rightFrameAt 2).highIn 9)/10 at hi2
  change 1=(a3+b3)/10 at hi3
  change 0=(a4+highAt (fullRow k R 4) (rightFrameAt 4).highIn 9)/10 at hi4
  change 1=(a5+b5)/10 at hi5
  have a2b := zero_quotient_bound a2 _ hi2
  have a4b := zero_quotient_bound a4 _ hi4
  have actual3 := existingPhaseTwoSixEdge k R hk h 3
  have actual5 := existingPhaseTwoSixEdge k R hk h 5
  have b3b : b3≤1 := existingPhaseTwoSixHighBound _ actual3.1 _ 9
    (existingPhaseTwoSixFrameHigh 3)
  have b5b : b5≤1 := existingPhaseTwoSixHighBound _ actual5.1 _ 9
    (existingPhaseTwoSixFrameHigh 5)
  have dec5 := odd_first_decode a5 d b5 b5b hsmall hi5.symm e5
  have a5ten : 10≤a5 := by rw [dec5.1]; omega
  have ev4 := even_first_decode a4 a5 a4b a5ten e4
  have half4 : a4=d/2 := Nat.add_left_cancel (ev4.symm.trans dec5.1)
  have a4small : a4≤8 := by
    rw [half4]
    exact half_le_eight d hsmall
  have dec3 := odd_first_decode a3 a4 b3 b3b a4small hi3.symm e3
  have a3ten : 10≤a3 := by rw [dec3.1]; omega
  have ev2 := even_first_decode a2 a3 a2b a3ten e2
  have half2 : a2=a4/2 := Nat.add_left_cancel (ev2.symm.trans dec3.1)
  have quarter2 : a2=d/4 := by rw [half2,half4,quarter_of_half]
  have third : a3=10+d/4 := by rw [ev2,quarter2]
  have bit3 : b3=(d/2)%2 := by rw [dec3.2,half4]
  exact ⟨quarter2,third,half4,dec5.1,bit3,dec5.2⟩

#print axioms returning_phase_two_six_left_ports
#print axioms returning_phase_two_six_prefix_ports
#print axioms returning_first_shifted_coordinates
#print axioms returning_shifted_interval_start_ports
#print axioms returning_phase_six_small_first_cap_profile

end NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
