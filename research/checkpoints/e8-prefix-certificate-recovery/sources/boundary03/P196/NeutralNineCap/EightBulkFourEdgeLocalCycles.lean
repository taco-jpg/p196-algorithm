import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

The extra edge is the actual even phase-two edge, before the previously
reviewed odd3/even4/odd5 strip. At complete index K=6+r+i, a state stores
phase2 at K, phase3/4 at K+1, and phase5/6 at K+2. The phase3 reverse
scan is shifted to K+2; its successor equation uses the next coefficient.
All four target-left crops are the original zero crops.

The first endpoint supplies six finite local closed walks. These are
counterexamples to an interior-acyclicity argument, not complete rows,
Accept witnesses, fixed boundary ports, or positive returning histories.
The second endpoint attaches exactly the same relation to one actual
positive304*k return. It does not assert that any displayed local cycle
occurs in that return. The frozen six-module cohort is unchanged.
-/
namespace NeutralNineCap.EightBulkFourEdgeLocalCycles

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

macro "existingFourEdgeCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingFourEdgeLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingFourEdgeHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingFourEdgeLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingFourEdgeHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingFourEdgeFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingFourEdgeActual" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingFourEdgeWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingFourEdgePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

/-- Two source coefficients and the eight actual scan coordinates.
The names refer to the phase, not to a separately selected inlet. -/
structure FourEdgeState where
  a2 : Nat
  l2 : Nat
  h2 : Nat
  a3 : Nat
  l3 : Nat
  h3next : Nat
  l4 : Nat
  h4 : Nat
  l5 : Nat
  h5 : Nat

def FourEdgeBounded (s : FourEdgeState) : Prop :=
  s.a2<=18 ∧ s.a3<=18 ∧
  s.l2<=1 ∧ s.h2<=1 ∧ s.l3<=1 ∧ s.h3next<=1 ∧
  s.l4<=1 ∧ s.h4<=1 ∧ s.l5<=1 ∧ s.h5<=1

private def phaseFour (s : FourEdgeState) : Nat :=
  (s.a3+s.l3)%10+(s.a3+s.h3next)%10

private def phaseFive (s t : FourEdgeState) : Nat :=
  (phaseFour t+t.l4)%10+(phaseFour s+t.h4)%10

/-- The complete phase2,3,4,5 interior equations. The final label is
the actual phase-six coefficient modulo9. -/
def FourEdgeStep (s t : FourEdgeState) (d : Nat) : Prop :=
  t.l2=(s.a2+s.l2)/10 ∧
  s.h2=(s.a2+t.h2)/10 ∧
  s.a3=(t.a2+t.l2)%10+(s.a2+t.h2)%10 ∧
  t.l3=(s.a3+s.l3)/10 ∧
  s.h3next=(t.a3+t.h3next)/10 ∧
  t.l4=(phaseFour s+s.l4)/10 ∧
  s.h4=(phaseFour s+t.h4)/10 ∧
  t.l5=(phaseFive s t+s.l5)/10 ∧
  s.h5=(phaseFive s t+t.h5)/10 ∧
  ((phaseFive s t+s.l5)%10+(phaseFive s t+t.h5)%10)%9=d

private def decode (u : Nat) : FourEdgeState :=
  ⟨u/4864,u/2432%2,u/1216%2,
    (u%1216)/64,(u%1216)/32%2,(u%1216)/16%2,
    (u%1216)/8%2,(u%1216)/4%2,(u%1216)/2%2,u%2⟩

def fourEdgeArc (u v d : Nat) : Bool :=
  @decide (FourEdgeStep (decode u) (decode v) d)
    (by unfold FourEdgeStep; infer_instance)

/-- A positive even closed local walk. No physical endpoint ports are
imposed here; the actual-return attachment below supplies necessary
local steps only. -/
def fourEdgeClosedWalk (d : Nat) (xs : List Nat) : Bool :=
  decide (0<xs.length ∧ xs.length%2=0) &&
  xs.all (fun u => @decide (u<92416 ∧ FourEdgeBounded (decode u))
    (by unfold FourEdgeBounded; infer_instance)) &&
  (List.range xs.length).all (fun i =>
    fourEdgeArc (xs.getD i 0) (xs.getD ((i+1)%xs.length) 0)
      (if i%2=0 then d else 9-d))

/-- Adding the preceding actual even-edge relation does not make the
interior graph acyclic for any of the six remaining nonzero parameters.
This theorem supplies abstract finite local walks only. -/
theorem remaining_parameter_has_four_edge_closed_walk (d : Nat)
    (hd : d=1 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=8) :
    ∃ xs : List Nat, fourEdgeClosedWalk d xs=true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[598,89732,76988,46920,7652,19852,9881,598,44821,34875,25187,84407,47051,17267],by decide⟩
  · exact ⟨[5462,39892,34857,24807,9931,5318,74524,46809,47067,17778,39924,34792,19877,9947],by decide⟩
  · exact ⟨[32233,59771,47318,37112,10417,39846,74548,47245,32191,10443,44390,500,34696,59761,47043,17318,5381,34639,54810,47236],by decide⟩
  · exact ⟨[59771,47318,37112,10417,39846,74548,47245,32191,10443,44390,500,34696,59761,47043,17318,5381,34639,54810,47236,32233],by decide⟩
  · exact ⟨[39892,34857,24807,9931,5318,74524,46809,47067,17778,39924,34792,19877,9947,5462],by decide⟩
  · exact ⟨[89732,76988,46920,7652,19852,9881,598,44821,34875,25187,84407,47051,17267,598],by decide⟩

/-- A single state from the SAME physical history. The phase2 coordinate
is6+r; phase3/4 use7+r; phase5 uses8+r. -/
def actualFourEdgeState (k : Nat) (R : Nat → List Nat) (r : Nat) :
    FourEdgeState :=
  ⟨cell (fullRow k R 2) (6+r),
    lowAt (fullRow k R 2) (rightFrameAt 2).lowIn (6+r),
    highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+r),
    cell (fullRow k R 3) (7+r),
    lowAt (fullRow k R 3) (rightFrameAt 3).lowIn (7+r),
    highAt (fullRow k R 3) (rightFrameAt 3).highIn (8+r),
    lowAt (fullRow k R 4) (rightFrameAt 4).lowIn (7+r),
    highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+r),
    lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r),
    highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r)⟩

private theorem actual_state_bounded
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (r : Nat) :
    FourEdgeBounded (actualFourEdgeState k R r) := by
  have e2 := existingFourEdgeActual k R hk h 2
  have e3 := existingFourEdgeActual k R hk h 3
  have e4 := existingFourEdgeActual k R hk h 4
  have e5 := existingFourEdgeActual k R hk h 5
  exact ⟨existingFourEdgeCellBound _ e2.1 (6+r),
    existingFourEdgeCellBound _ e3.1 (7+r),
    existingFourEdgeLowBound _ e2.1 _ (6+r) (low_in_le 2),
    existingFourEdgeHighBound _ e2.1 _ (6+r) (existingFourEdgeFrameHigh 2),
    existingFourEdgeLowBound _ e3.1 _ (7+r) (low_in_le 3),
    existingFourEdgeHighBound _ e3.1 _ (8+r) (existingFourEdgeFrameHigh 3),
    existingFourEdgeLowBound _ e4.1 _ (7+r) (low_in_le 4),
    existingFourEdgeHighBound _ e4.1 _ (7+r) (existingFourEdgeFrameHigh 4),
    existingFourEdgeLowBound _ e5.1 _ (8+r) (low_in_le 5),
    existingFourEdgeHighBound _ e5.1 _ (8+r) (existingFourEdgeFrameHigh 5)⟩

private theorem actual_four_edge_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hr : r<(R 0).length) :
    FourEdgeStep (actualFourEdgeState k R r)
      (actualFourEdgeState k R (r+1))
      (cell (fullRow k R 6) (8+r)%9) := by
  have edge2 := existingFourEdgeActual k R hk h 2
  have edge3 := existingFourEdgeActual k R hk h 3
  have edge4 := existingFourEdgeActual k R hk h 4
  have edge5 := existingFourEdgeActual k R hk h 5
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingFourEdgePorts u).1
    have width := existingFourEdgeWidth k R hk h u
    simp only [fullRow,List.length_append,hw,width]
  let s := actualFourEdgeState k R r
  let t := actualFourEdgeState k R (r+1)
  have shift6 : 6+(r+1)=7+r := by omega
  have shift7 : 7+(r+1)=8+r := by omega
  have shift8 : 8+(r+1)=9+r := by omega
  have next6 : 6+r+1=7+r := by omega
  have next7 : 7+r+1=8+r := by omega
  have next8 : 8+r+1=9+r := by omega
  have prev7 : 7+r-1=6+r := by omega
  have prev8 : 8+r-1=7+r := by omega
  have lo2 : t.l2=(s.a2+s.l2)/10 := by
    have e := existingFourEdgeLowSucc (fullRow k R 2)
      (rightFrameAt 2).lowIn (6+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift6,next6] using e
  have hi2 : s.h2=(s.a2+t.h2)/10 := by
    have e := existingFourEdgeHighSucc (fullRow k R 2)
      (rightFrameAt 2).highIn (6+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift6,next6] using e
  have row2 : s.a3=(t.a2+t.l2)%10+(s.a2+t.h2)%10 := by
    have crop : (rightFrameAt 2).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 2 (7+r)
      (fullRow k R 2) (fullRow k R 3) edge2 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_pos (show 2%2=0 from rfl),crop,Nat.sub_zero] at e
    simpa only [s,t,actualFourEdgeState,shift6,prev7,cell] using e
  have lo3 : t.l3=(s.a3+s.l3)/10 := by
    have e := existingFourEdgeLowSucc (fullRow k R 3)
      (rightFrameAt 3).lowIn (7+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift7,next7] using e
  have hi3 : s.h3next=(t.a3+t.h3next)/10 := by
    have e := existingFourEdgeHighSucc (fullRow k R 3)
      (rightFrameAt 3).highIn (8+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift7,shift8,next8] using e
  have four_s : phaseFour s=cell (fullRow k R 4) (7+r) := by
    have crop : (rightFrameAt 3).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 3 (7+r)
      (fullRow k R 3) (fullRow k R 4) edge3 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬3%2=0 from by decide),crop,Nat.sub_zero] at e
    simpa only [phaseFour,s,actualFourEdgeState,next7,cell] using e.symm
  have four_t : phaseFour t=cell (fullRow k R 4) (8+r) := by
    have crop : (rightFrameAt 3).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 3 (8+r)
      (fullRow k R 3) (fullRow k R 4) edge3 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬3%2=0 from by decide),crop,Nat.sub_zero] at e
    simpa only [phaseFour,t,actualFourEdgeState,shift7,shift8,next8,cell] using e.symm
  have lo4 : t.l4=(phaseFour s+s.l4)/10 := by
    rw [four_s]
    have e := existingFourEdgeLowSucc (fullRow k R 4)
      (rightFrameAt 4).lowIn (7+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift7,next7] using e
  have hi4 : s.h4=(phaseFour s+t.h4)/10 := by
    rw [four_s]
    have e := existingFourEdgeHighSucc (fullRow k R 4)
      (rightFrameAt 4).highIn (7+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift7,next7] using e
  have five : phaseFive s t=cell (fullRow k R 5) (8+r) := by
    have crop : (rightFrameAt 4).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 4 (8+r)
      (fullRow k R 4) (fullRow k R 5) edge4 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_pos (show 4%2=0 from rfl),crop,Nat.sub_zero] at e
    unfold phaseFive
    rw [four_s, four_t]
    simpa only [t,actualFourEdgeState,shift7,prev8,cell] using e.symm
  have lo5 : t.l5=(phaseFive s t+s.l5)/10 := by
    rw [five]
    have e := existingFourEdgeLowSucc (fullRow k R 5)
      (rightFrameAt 5).lowIn (8+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift8,next8] using e
  have hi5 : s.h5=(phaseFive s t+t.h5)/10 := by
    rw [five]
    have e := existingFourEdgeHighSucc (fullRow k R 5)
      (rightFrameAt 5).highIn (8+r) (by rw [hlen]; omega)
    simpa only [s,t,actualFourEdgeState,shift8,next8] using e
  have residue :
      ((phaseFive s t+s.l5)%10+(phaseFive s t+t.h5)%10)%9=
        cell (fullRow k R 6) (8+r)%9 := by
    rw [five]
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 5 (8+r)
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬5%2=0 from by decide),crop,Nat.sub_zero] at e
    have output :
        (cell (fullRow k R 5) (8+r)+s.l5)%10+
          (cell (fullRow k R 5) (8+r)+t.h5)%10=
        cell (fullRow k R 6) (8+r) := by
      simpa only [s,t,actualFourEdgeState,shift8,next8,cell] using e.symm
    exact congrArg (fun z : Nat => z%9) output
  exact ⟨lo2,hi2,row2,lo3,hi3,lo4,hi4,lo5,hi5,residue⟩

/-- Every finite phase-six cap interval in one SAME positive return
induces this four-edge relation. All eight carries are actual scans.
This is a necessary local path, not a closed-walk or occurrence claim. -/
theorem returning_phase_six_four_edge_steps
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hmargin : r+n<=(R 0).length) :
    (∀ i, i<=n → FourEdgeBounded (actualFourEdgeState k R (r+i))) ∧
    (∀ i, i<n →
      FourEdgeStep (actualFourEdgeState k R (r+i))
        (actualFourEdgeState k R (r+(i+1)))
        (cell (fullRow k R 6) (8+r+i)%9)) := by
  constructor
  · intro i _hi
    exact actual_state_bounded k R hk h (r+i)
  · intro i hi
    have step := actual_four_edge_step k R hk h (r+i) (by omega)
    simpa only [Nat.add_assoc] using step

end NeutralNineCap.EightBulkFourEdgeLocalCycles

#print axioms NeutralNineCap.EightBulkFourEdgeLocalCycles.remaining_parameter_has_four_edge_closed_walk
#print axioms NeutralNineCap.EightBulkFourEdgeLocalCycles.returning_phase_six_four_edge_steps
