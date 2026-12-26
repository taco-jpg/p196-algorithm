import P196.NeutralNineCap.EightBulkD13CoordinateTransport

/-!
SOURCE ONLY, UNCOMPILED.

Moving the absolute observation with displacement keeps one fixed cap
coordinate and restores the four visible endpoint readouts. Its actual
one-step update is sheared: the source coordinate advances by the crop.
This source identifies that shear and the exact target coefficient
matching condition. It does not assert an original MWEdge checker,
Fields.Laws, a normalized graph edge, a supplied core index, First228,
or original196 Entry.

The local countercontrol has bounded equal-length source and target,
actual scans from one source, and every odd interior crop equation.
It has no full Accept or ReturningRightCaps premise or conclusion.
-/
namespace NeutralNineCap.EightBulkD13MovingObservation

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing N76AssemblyMod11
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkD13CoordinateTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMovingObservationPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingMovingObservationEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingMovingObservationLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkD13CoordinateTransport
    `NeutralNineCap.EightBulkD13CoordinateTransport.complete_row_length))
macro "existingMovingObservationRows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkD13CoordinateTransport
    `NeutralNineCap.EightBulkD13CoordinateTransport.rows_three_laps))
macro "existingMovingObservationLowPeriod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkD13CoordinateTransport
    `NeutralNineCap.EightBulkD13CoordinateTransport.low_in_three_laps))
macro "existingMovingObservationAppend" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

/-- Absolute observation attached to one cap-relative coordinate. -/
def movingK (u r : Nat) : Nat := displacement u+8+r

/-- Exactly the D13 coefficient readout on original fixture DATA. -/
def coefficient (k : Nat) (R : Nat → List Nat) (u K : Nat) : Nat :=
  N76PhysicalBridge.coeff (originalEdge k R u) (K-N76UniformTwoCap.origin u)

/-- Exactly the D13 FORWARD inlet readout on the same fixture DATA. -/
def inlet (k : Nat) (R : Nat → List Nat) (u K : Nat) : Nat :=
  N76PhysicalBridge.lowCarry (originalEdge k R u) (K-N76UniformTwoCap.origin u)

/-- The accepted local interior expression, with both carries taken from
the same complete source. This definition chooses no column-wise carry. -/
def interiorValue (u : Nat) (Q : List Nat) (li hi j : Nat) : Nat :=
  if u%2=0 then
    (cell Q j+lowAt Q li j)%10+
      (cell Q (j-1)+highAt Q hi j)%10
  else
    (cell Q j+lowAt Q li j)%10+
      (cell Q j+highAt Q hi (j+1))%10

private theorem moving_readouts (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u r : Nat) (hr : r<(R 0).length) :
    coefficient k R u (movingK u r)=(periodicRow (304*k) R u).getD r 0 ∧
    inlet k R u (movingK u r)=
      exitCarry ((periodicRow (304*k) R u).take r) (lowIn u) := by
  have he := right_cap_readouts k R hk h u (movingK u r)
    (by unfold movingK; omega) (by unfold movingK; omega)
  have hi : capIndex u (movingK u r)=r := by
    unfold capIndex movingK
    omega
  rw [hi] at he
  exact ⟨he.1,he.2.1⟩

/-- A moving absolute observation restores all four actual endpoint
readouts on the original complete three-lap return. No graph edge or
fixed-absolute-column endpoint equality is asserted. -/
theorem returning_moving_readouts (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t r : Nat) (hr : r+2<(R 0).length) :
    (∀ d, d≤2 →
      coefficient k R (t+3*(304*k)) (movingK (t+3*(304*k)) (r+d))=
        coefficient k R t (movingK t (r+d))) ∧
    inlet k R (t+3*(304*k)) (movingK (t+3*(304*k)) r)=
      inlet k R t (movingK t r) := by
  have hrow := existingMovingObservationRows t k R
  have hlow := existingMovingObservationLowPeriod t k
  constructor
  · intro d hd
    rw [(moving_readouts k R hk h (t+3*(304*k)) (r+d) (by omega)).1,
      (moving_readouts k R hk h t (r+d) (by omega)).1,hrow]
  · rw [(moving_readouts k R hk h (t+3*(304*k)) r (by omega)).2,
      (moving_readouts k R hk h t r (by omega)).2,hrow,hlow]

private theorem full_row_get (k : Nat) (R : Nat → List Nat) (u r : Nat) :
    (fullRow k R u).getD (8+r) 0=(periodicRow (304*k) R u).getD r 0 := by
  have hw : (EightBulkRotation.word u).length=8 :=
    (existingMovingObservationPorts u).1
  change (EightBulkRotation.word u++periodicRow (304*k) R u).getD (8+r) 0=_
  rw [← hw,existingMovingObservationAppend]

/-- The exact sheared update of one fixed cap coordinate. The target
coordinate r comes from source coordinate r+crop, not generally r.
The strict source margin excludes the terminal coefficient; no interior
formula is extended beyond its accepted range. -/
theorem moving_cap_step (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u r : Nat)
    (hr : r+(rightFrameAt u).targetLeft.length<(R 0).length) :
    (periodicRow (304*k) R (u+1)).getD r 0=
      interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
        (rightFrameAt u).highIn (8+r+(rightFrameAt u).targetLeft.length) ∧
    ((periodicRow (304*k) R (u+1)).getD r 0=
       interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
         (rightFrameAt u).highIn (8+r) ↔
     interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
         (rightFrameAt u).highIn (8+r+(rightFrameAt u).targetLeft.length)=
       interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
         (rightFrameAt u).highIn (8+r)) := by
  let crop := (rightFrameAt u).targetLeft.length
  let j := 8+r+crop
  have he := existingMovingObservationEdge k R hk h u
  change Accept (rightFrameAt u) (fullRow k R u) (fullRow k R (u+1)) at he
  have hsource := existingMovingObservationLength k R hk h u
  have htarget := existingMovingObservationLength k R hk h (u+1)
  have hj : j-crop=8+r := by dsimp only [j]; omega
  have hs := right_cap_interior_step u j (fullRow k R u)
    (fullRow k R (u+1)) he
    (by dsimp only [j]; omega)
    (by dsimp only [j,crop]; omega)
    (by dsimp only [j]; omega)
    (by change j-crop<(fullRow k R (u+1)).length; rw [hj]; omega)
  change (fullRow k R (u+1)).getD (j-crop) 0=
    interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
      (rightFrameAt u).highIn j at hs
  rw [hj,full_row_get] at hs
  change (periodicRow (304*k) R (u+1)).getD r 0=
    interiorValue u (fullRow k R u) (rightFrameAt u).lowIn
      (rightFrameAt u).highIn (8+r+(rightFrameAt u).targetLeft.length) at hs
  exact ⟨hs,by rw [hs]⟩

/-- At a crop0 step the two target triples coincide automatically.
At crop1, their equality is exactly a four-cell plateau in the SAME
actual target cap. This is an equivalence for coordinate matching;
it is only a sufficient route for reusing D13's fixed-K edge theorem,
not a claimed necessary condition for every compressed graph edge. -/
theorem moving_target_match_iff (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u r : Nat) (hr0 : 1≤r) (hr : r+2<(R 0).length) :
    (∀ d, d≤2 →
      coefficient k R (u+1) (movingK (u+1) (r+d))=
        coefficient k R (u+1) (movingK u (r+d))) ↔
    ((rightFrameAt u).targetLeft.length=0 ∨
      ((rightFrameAt u).targetLeft.length=1 ∧
        (periodicRow (304*k) R (u+1)).getD (r-1) 0=
          (periodicRow (304*k) R (u+1)).getD r 0 ∧
        (periodicRow (304*k) R (u+1)).getD r 0=
          (periodicRow (304*k) R (u+1)).getD (r+1) 0 ∧
        (periodicRow (304*k) R (u+1)).getD (r+1) 0=
          (periodicRow (304*k) R (u+1)).getD (r+2) 0)) := by
  let crop := (rightFrameAt u).targetLeft.length
  have hcrop : crop=displacement (u+1)-displacement u :=
    right_crop_displacement u
  have hmono : displacement u≤displacement (u+1) := by
    unfold displacement
    omega
  have hstep : displacement (u+1)=displacement u+crop := by omega
  have hbound : crop≤1 := by
    rw [hcrop]
    unfold displacement
    omega
  have hfixed : ∀ d, d≤2 →
      coefficient k R (u+1) (movingK u (r+d))=
        (periodicRow (304*k) R (u+1)).getD (r-crop+d) 0 := by
    intro d hd
    have he := right_cap_readouts k R hk h (u+1) (movingK u (r+d))
      (by unfold movingK; omega) (by unfold movingK; omega)
    have hi : capIndex (u+1) (movingK u (r+d))=r-crop+d := by
      unfold capIndex movingK
      omega
    rw [hi] at he
    exact he.1
  have hmatch :
      (∀ d, d≤2 →
        coefficient k R (u+1) (movingK (u+1) (r+d))=
          coefficient k R (u+1) (movingK u (r+d))) ↔
      (∀ d, d≤2 →
        (periodicRow (304*k) R (u+1)).getD (r+d) 0=
          (periodicRow (304*k) R (u+1)).getD (r-crop+d) 0) := by
    constructor <;> intro hh d hd
    · rw [← (moving_readouts k R hk h (u+1) (r+d) (by omega)).1,
        ← hfixed d hd]
      exact hh d hd
    · rw [(moving_readouts k R hk h (u+1) (r+d) (by omega)).1,
        hfixed d hd]
      exact hh d hd
  rw [hmatch]
  change (∀ d, d≤2 →
      (periodicRow (304*k) R (u+1)).getD (r+d) 0=
        (periodicRow (304*k) R (u+1)).getD (r-crop+d) 0) ↔
    (crop=0 ∨ (crop=1 ∧
      (periodicRow (304*k) R (u+1)).getD (r-1) 0=
        (periodicRow (304*k) R (u+1)).getD r 0 ∧
      (periodicRow (304*k) R (u+1)).getD r 0=
        (periodicRow (304*k) R (u+1)).getD (r+1) 0 ∧
      (periodicRow (304*k) R (u+1)).getD (r+1) 0=
        (periodicRow (304*k) R (u+1)).getD (r+2) 0))
  have hcases : crop=0 ∨ crop=1 := by omega
  rcases hcases with hc | hc
  · constructor
    · intro _hh
      exact Or.inl hc
    · intro _hh d _hd
      rw [hc,Nat.sub_zero]
  · have h1 : r-1+1=r := by omega
    have h2 : r-1+2=r+1 := by omega
    constructor
    · intro hh
      rw [hc] at hh
      have ha := hh 0 (by omega)
      have hb := hh 1 (by omega)
      have hc2 := hh 2 (by omega)
      refine Or.inr ⟨hc,?_,?_,?_⟩
      · simpa only [Nat.add_zero] using ha.symm
      · simpa only [h1] using hb.symm
      · simpa only [h2] using hc2.symm
    · intro hh
      rcases hh with hz | ⟨_hc,ha,hb,hc2⟩
      · omega
      · intro d hd
        have hd3 : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases hd3 with rfl | rfl | rfl
        · simpa only [hc,Nat.add_zero] using ha.symm
        · simpa only [hc,h1] using hb.symm
        · simpa only [hc,h2] using hc2.symm

/-- A countercontrol to the LOCAL unshifted inference only.
All carries below are the actual lowAt/highAt scans of Q with inlets0.
Every retained odd interior crop1 equation holds and lengths match.
The same-index target update at1 fails. No complete frame acceptance,
Fields.Laws, normalized graph membership or physical return is asserted. -/
theorem local_one_crop_countercontrol :
    let Q : List Nat := [0,2,3,0]
    let Z : List Nat := [4,6,0,0]
    bounded Q ∧ bounded Z ∧ Q.length=Z.length ∧ Q.length=4 ∧
      (∀ j, 0<j → j<Q.length →
        Z.getD (j-1) 0=interiorValue 1 Q 0 0 j) ∧
      Z.getD 1 0≠interiorValue 1 Q 0 0 1 := by
  dsimp only
  refine ⟨?_,?_,rfl,rfl,?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · intro j hj hlen
    change j<4 at hlen
    have hc : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hc with rfl | rfl | rfl <;> rfl
  · change (6 : Nat)≠4
    omega

#print axioms returning_moving_readouts
#print axioms moving_cap_step
#print axioms moving_target_match_iff
#print axioms local_one_crop_countercontrol

end NeutralNineCap.EightBulkD13MovingObservation
