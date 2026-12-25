import P196.NeutralNineCap.EightBulkTwoColumnCycles
import P196.NeutralNineCap.EightBulkPrefixReturn

/-! The exact saved spliceWalk has no coupled third-column extension:
its phase59 and phase60 prefix edges already contradict each other.
This excludes fourth-column extensions of this SAME full parent cycle,
not other cycles through the selected phase-one vertex or physical caps. -/
namespace NeutralNineCap.EightBulkSpliceExtensionObstruction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkTwoColumnGraph (clock)
open NeutralNineCap.EightBulkTwoColumnCycles (spliceWalk)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def thirdRows (z : Nat → Nat) (t : Nat) : List Nat :=
  [(spliceWalk t).state.x.val,(spliceWalk t).state.y.val,z t]

def fourthRows (z w : Nat → Nat) (t : Nat) : List Nat :=
  thirdRows z t ++ [w t]

/-- Resolve only the saved parent state, before transporting a Step. -/
private theorem splice_state59 :
    (spliceWalk 59).state =
      (⟨4,10,0⟩ : NeutralNineCap.EightBulkTwoColumnGraph.State) := by
  decide +kernel

private theorem splice_state60 :
    (spliceWalk 60).state =
      (⟨9,0,0⟩ : NeutralNineCap.EightBulkTwoColumnGraph.State) := by
  decide +kernel

private theorem splice_state61 :
    (spliceWalk 61).state =
      (⟨10,0,0⟩ : NeutralNineCap.EightBulkTwoColumnGraph.State) := by
  decide +kernel

private theorem thirdRows_length (z : Nat → Nat) (t : Nat) :
    (thirdRows z t).length = 3 := by
  rfl

private theorem raw59 (z d : Nat) :
    (prefixFrame (rightFrameAt 59) (word 59++[4,10,z]) d).getD 10 0 =
      (z+1)%10+(z+d)%10 := by
  simp only [prefixFrame,rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  rfl

private theorem raw60 (z d : Nat) :
    (prefixFrame (rightFrameAt 60) (word 60++[9,0,z]) d).getD 10 0 =
      z%10+(0+(z+d)/10)%10 := by
  simp only [prefixFrame,rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  rfl

/-- The actual phase60 crop keeps target second coefficient0; its next
third coefficient is outside the observed prefix. -/
theorem two_edge_third_obstruction (z Z W d e : Nat)
    (hc59 : (z+d)/10=0) (hc60 : (Z+e)/10=0)
    (h59 : Step ⟨59,by decide⟩ [4,10,z] [9,0,Z] d)
    (h60 : Step ⟨60,by decide⟩ [9,0,Z] [10,0,W] e) : False := by
  change prefixFrame (rightFrameAt 59) (word 59++[4,10,z]) d =
    ((rightFrameAt 59).targetLeft++word 60++[9,0,Z]).take 11 at h59
  change prefixFrame (rightFrameAt 60) (word 60++[9,0,Z]) e =
    ((rightFrameAt 60).targetLeft++word 61++[10,0,W]).take 11 at h60
  have e59 := congrArg (fun L : List Nat => L.getD 10 0) h59
  have e60 := congrArg (fun L : List Nat => L.getD 10 0) h60
  change (prefixFrame (rightFrameAt 59) (word 59++[4,10,z]) d).getD 10 0=Z at e59
  change (prefixFrame (rightFrameAt 60) (word 60++[9,0,Z]) e).getD 10 0=0 at e60
  rw [raw59] at e59
  rw [raw60] at e60
  omega

/-- Literal parent rows59,60,61 already preclude an all-time lift. -/
theorem no_third_extension_of_splice (z d : Nat → Nat)
    (hcarry : ∀ t, (z t+d t)/10=(spliceWalk t).state.b.val)
    (hedge : ∀ t, Step (clock t) (thirdRows z t) (thirdRows z (t+1)) (d t)) :
    False := by
  have hc59 := hcarry 59
  have hc60 := hcarry 60
  have h59 := hedge 59
  have h60 := hedge 60
  change Step (clock 59) (thirdRows z 59) (thirdRows z 60) (d 59) at h59
  change Step (clock 60) (thirdRows z 60) (thirdRows z 61) (d 60) at h60
  simp only [splice_state59] at hc59
  simp only [splice_state60] at hc60
  simp only [thirdRows,splice_state59,splice_state60] at h59
  simp only [thirdRows,splice_state60,splice_state61] at h60
  change (z 59+d 59)/10=0 at hc59
  change (z 60+d 60)/10=0 at hc60
  change Step ⟨59,by decide⟩ [4,10,z 59] [9,0,z 60] (d 59) at h59
  change Step ⟨60,by decide⟩ [9,0,z 60] [10,0,z 61] (d 60) at h60
  exact two_edge_third_obstruction (z 59) (z 60) (z 61) (d 59) (d 60)
    hc59 hc60 h59 h60

/-- Every positive304*k period is retained. The same fourth row erases
to the forbidden third row with its actual coupled inward carry. -/
theorem no_periodic_fourth_extension_of_splice
    (k : Nat) (_hk : 0<k) (z w b : Nat → Nat)
    (hcarry : ∀ t, (z t+(w t+b t)/10)/10=(spliceWalk t).state.b.val)
    (hwalk : PeriodicPrefixWalk 4 k (fourthRows z w) b) : False := by
  apply no_third_extension_of_splice z (fun t => (w t+b t)/10) hcarry
  intro t
  have hstep := hwalk.2.1 t
  simp only [fourthRows] at hstep
  have hlen : (thirdRows z t).length = (thirdRows z (t+1)).length := by
    rw [thirdRows_length,thirdRows_length]
  have herased : Step (clock t) (thirdRows z t) (thirdRows z (t+1))
      ((w t+b t)/10) :=
    erase_last_cell (clock t) (thirdRows z t) (thirdRows z (t+1))
      (w t) (w (t+1)) (b t) hlen hstep
  exact herased

#print axioms two_edge_third_obstruction
#print axioms no_third_extension_of_splice
#print axioms no_periodic_fourth_extension_of_splice

end NeutralNineCap.EightBulkSpliceExtensionObstruction
