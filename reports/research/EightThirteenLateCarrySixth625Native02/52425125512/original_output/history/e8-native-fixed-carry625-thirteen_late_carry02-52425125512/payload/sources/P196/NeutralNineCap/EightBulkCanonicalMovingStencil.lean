import P196.NeutralNineCap.EightBulkLocalColumns

/-! Canonical finite moving columns for one SAME complete E8 right-cap return.
The anchor starts at the last coefficient of the complete source row and
subtracts the actual target-left crops. Width at least seven supplies the
accepted ten-row interior margins. Width at least fifteen additionally
keeps every displayed depth from zero through five inside the actual cap.
No chosen anchor, modified carry, shorter return, pattern occurrence,
global Fields realization, or cap exclusion is assumed or concluded.
SOURCE ONLY: this module has not been compiled.
-/
namespace NeutralNineCap.EightBulkCanonicalMovingStencil

open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMovingSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingMovingPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingMovingWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

/-- The sum of the original crops, with no clock or carry replacement. -/
def cumulativeCrop (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length

/-- Absolute complete-row coordinate, fixed by the actual initial width. -/
def rightAnchor (R : Nat → List Nat) (t i : Nat) : Nat :=
  8+(R 0).length-1-cumulativeCrop t i

private theorem crop_le_one (u : Nat) :
    (rightFrameAt u).targetLeft.length≤1 := by
  have hs := (existingMovingSchedule
    (show Fin 304 from ⟨u%304,Nat.mod_lt _ (by omega)⟩)).2.2.2
  have h76 : (u%304)%76=u%76 :=
    Nat.mod_mod_of_dvd u (show 76∣304 from ⟨4,rfl⟩)
  change (tableFrame ((u%304)%76)).targetLeft.length<2 at hs
  rw [h76] at hs
  have hb : (tableFrame (u%76)).targetLeft.length≤1 := by omega
  simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hb

private theorem cumulativeCrop_le (t i : Nat) : cumulativeCrop t i≤i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    have hb := crop_le_one (t+i)
    change cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length≤i+1
    omega

private theorem fullRow_length (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (word u).length=8 := (existingMovingPorts u).1
  have hr := existingMovingWidth k R hk h u
  simp only [fullRow,List.length_append,hw,hr]

private theorem rightAnchor_margin (R : Nat → List Nat) (t i : Nat)
    (hw : 7≤(R 0).length) (hi : i≤9) :
    5≤rightAnchor R t i ∧ rightAnchor R t i<8+(R 0).length := by
  have hc := cumulativeCrop_le t i
  unfold rightAnchor
  omega

private theorem rightAnchor_crop (R : Nat → List Nat) (t i : Nat)
    (hw : 7≤(R 0).length) (hi : i≤8) :
    rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
      rightAnchor R t i := by
  have hc : cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length≤i+1 :=
    cumulativeCrop_le t (i+1)
  change 8+(R 0).length-1-
      (cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length)+
      (rightFrameAt (t+i)).targetLeft.length=
    8+(R 0).length-1-cumulativeCrop t i
  omega

/-- One canonical ten-row stencil of the SAME full positive304*k return.
The first two conclusions expose the supplied geometry. The third retains
the optional strict-cap margin. All five coefficient/carry laws are the
existing LocalColumns result applied to this explicit anchor.
-/
theorem returning_canonical_stencil (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length) (t : Nat) (heven : t%2=0) :
    (∀ i, i≤9 →
      5≤rightAnchor R t i ∧ rightAnchor R t i<(fullRow k R (t+i)).length) ∧
    (∀ i, i≤8 →
      rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
        rightAnchor R t i) ∧
    (15≤(R 0).length → ∀ i, i≤9 → ∀ d, d≤5 →
      8≤rightAnchor R t i-d) ∧
    (∀ i, i≤8 → ∀ d,
      column k R t (rightAnchor R t) i d≤18 ∧
      lowColumn k R t (rightAnchor R t) i d≤1 ∧
      highColumn k R t (rightAnchor R t) i d≤1) ∧
    (∀ i, i≤8 → ∀ d, 1≤d → d≤3 →
      lowColumn k R t (rightAnchor R t) i d=
        (column k R t (rightAnchor R t) i (d+1)+
          lowColumn k R t (rightAnchor R t) i (d+1))/10) ∧
    (∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
      highColumn k R t (rightAnchor R t) i d=
        (column k R t (rightAnchor R t) i d+
          highColumn k R t (rightAnchor R t) i (d-1))/10) ∧
    (∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤4 →
      column k R t (rightAnchor R t) (i+1) d=
        (column k R t (rightAnchor R t) i d+
          lowColumn k R t (rightAnchor R t) i d)%10+
        (column k R t (rightAnchor R t) i (d+1)+
          highColumn k R t (rightAnchor R t) i d)%10) ∧
    (∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤4 →
      column k R t (rightAnchor R t) (i+1) d=
        (column k R t (rightAnchor R t) i d+
          lowColumn k R t (rightAnchor R t) i d)%10+
        (column k R t (rightAnchor R t) i d+
          highColumn k R t (rightAnchor R t) i (d-1))%10) := by
  have hm : ∀ i, i≤9 →
      5≤rightAnchor R t i ∧ rightAnchor R t i<(fullRow k R (t+i)).length := by
    intro i hi
    rw [fullRow_length k R hk h (t+i)]
    exact rightAnchor_margin R t i hw hi
  have hc : ∀ i, i≤8 →
      rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
        rightAnchor R t i := by
    intro i hi
    exact rightAnchor_crop R t i hw hi
  have hs : 15≤(R 0).length → ∀ i, i≤9 → ∀ d, d≤5 →
      8≤rightAnchor R t i-d := by
    intro hw15 i hi d hd
    have hb := cumulativeCrop_le t i
    unfold rightAnchor
    omega
  exact ⟨hm,hc,hs,
    returning_local_stencil k R hk h t heven (rightAnchor R t) hm hc⟩

#print axioms returning_canonical_stencil
end NeutralNineCap.EightBulkCanonicalMovingStencil
