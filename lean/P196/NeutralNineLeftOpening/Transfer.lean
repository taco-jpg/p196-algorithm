import P196.N152CarrySeparation.ShortRenewalGate
import P196.NeutralNineLeftCharge.Data

/-!
Reusable consumer interface for the actual neutral LEFT frame. The six-field
checker equality and Geometry transport are the same definitional adapter
already checked by d13 and in NeutralNineLeftPrefix1730.Core. The existing
ShortRenewalGate.transfer theorem supplies all prefix reasoning; no finite
certificate or transition relation is recomputed here.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stepCheck_leftFrame (f : Frame) (cR lowB highB vFirst : Nat)
    (S D : List (List Nat)) :
    stepCheck (PeriodicCapGluing.leftFrame f cR lowB highB vFirst) S D =
      stepCheck f S D := rfl

/-- Transport an existing table certificate through the actual neutral LEFT
frame. Its inlet is exactly 1-c; full synthetic acceptance remains a premise. -/
theorem transfer_left (t c : Nat) (S D : List (List Nat)) (Q Z : List Nat)
    (geom : RenewalPrefixBarrier.Geometry (tableFrame (t%76)))
    (lens : S.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (cert : stepCheck (tableFrame (t%76)) S D = true)
    (hp : HasPrefix S Q) (hE : Accept (leftFrameAt t c) Q Z) :
    HasPrefix D Z := by
  have hg : RenewalPrefixBarrier.Geometry (leftFrameAt t c) := by
    rcases geom with ⟨_,_,h00,_,h10,_,ht⟩
    simp only [RenewalPrefixBarrier.Geometry, leftFrameAt,
      PeriodicCapGluing.leftFrame, List.length_cons, List.length_nil,
      List.length_replicate]
    exact ⟨True.intro,True.intro,h00,h00,h10,h10,ht⟩
  have hi : (leftFrameAt t c).highIn ≤ 1 := by
    change 1-c ≤ 1
    omega
  apply transfer (leftFrameAt t c) S D Q Z hg hi lens ?_ hp hE
  simpa only [leftFrameAt,stepCheck_leftFrame] using cert

def lapWord (P : Nat → List Nat) (k : Fin 3) (i : Nat) : List Nat :=
  P (76*k.val+i) ++ [9,9]

def lapCarry (P : Nat → List Nat) (k : Fin 3) (i : Nat) : Nat :=
  leftCarry (P (76*k.val+i)) (76*k.val+i)

/-- Internal opening edges of each independent lap, with their actual carries.
This does not equate any of the three lap words or assume a RIGHT cap. -/
theorem lap_accept (P : Nat → List Nat) (hL : LeftCaps228 P) (k : Fin 3)
    (i : Nat) (hi : i<75) :
    Accept (leftFrameAt i (lapCarry P k i)) (lapWord P k i)
      (lapWord P k (i+1)) := by
  have hk := k.isLt
  have ht : 76*k.val+i < 228 := by omega
  have hn : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76 = i%76 := by omega
  have he := hL (76*k.val+i) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [lapWord,lapCarry,leftFrameAt,hm,Nat.add_assoc] using he

#print axioms transfer_left
#print axioms lap_accept
end NeutralNineLeftOpening
