import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Core
import P196.Boundaries.Seam76.LiteralBridge.CarryCountCuts
import P196.Boundaries.UniformCaps.UniformCapAccounting.Phase

/-! Exact right-frame mass accounting before any fixed collar is removed.
This generalizes the existing spatial-four balance to an arbitrary bounded
accepted word and keeps every actual outgoing carry in the equation. -/
namespace PeriodicCapGluing.Mass
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.CarryCountCuts N76UniformCapAccounting
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def frameOffset (f : PeriodicCapGluing.CapFrame) (cL cR d v : Nat) : Int :=
  (cL:Int)-(cR:Int)+(f.highIn:Int)+(f.lowHead0.headD 0:Int)+
    (f.highRight0.sum:Int)-(f.targetRight.sum:Int)+
    (f.highLeft0.length:Int)*(d:Int)-(f.targetLeft.length:Int)*(v:Int)

theorem right_frame_balance (f : PeriodicCapGluing.CapFrame)
    (X Y : List Nat) (cL cR d v : Nat)
    (hf : N76UniformCapGluing.Shape f) (hF : RightFields f)
    (hc : cL≤1) (hHigh : exitCarry X.reverse f.highIn=cR)
    (h : Accept (PeriodicCapGluing.rightFrame f cL d v) X Y) :
    (Y.sum:Int)+9*((outgoingCount X cL:Int)+
      (outgoingCount X.reverse f.highIn:Int)) =
      2*(X.sum:Int)+frameOffset f cL cR d v := by
  have he : exitCarry X cL≤1 := exit_bound X cL hc h.1
  have hpad : (if exitCarry X cL=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X cL] := by
    have hb : exitCarry X cL=0 ∨ exitCarry X cL=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hlen : (digits X cL++[f.lowHead0.headD 0+exitCarry X cL]).length=
      (List.replicate f.highLeft0.length d++
        ((digits X.reverse f.highIn).reverse++f.highRight0)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_reverse,List.length_replicate,digits_length]
    have hh := hf.highSum
    omega
  have hwin := h.2.2.1
  change window X cL f.highIn
    (if exitCarry X cL=0 then f.lowHead0 else f.lowHead1)
    (if exitCarry X.reverse f.highIn=0 then List.replicate f.highLeft0.length d
      else List.replicate f.highLeft0.length d)
    (if exitCarry X cL=0 then f.highRight0 else f.highRight1)=
      List.replicate f.targetLeft.length v++Y++f.targetRight at hwin
  simp only [ite_self,hpad,hF.2.2] at hwin
  have hs := congrArg List.sum hwin
  unfold window at hs
  rw [Agent2Exterior.sum_zipWith_add _ _ hlen] at hs
  simp only [Agent2Exterior.sum_append,Agent2Exterior.sum_reverse] at hs
  have hl := normalization_balance X cL
  have hh := normalization_balance X.reverse f.highIn
  rw [Agent2Exterior.sum_reverse,hHigh] at hh
  have hhs := hf.highSum
  have hts := hf.targetSum
  have hHL : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by omega
  have hTL : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by omega
  unfold frameOffset
  rcases hHL with hHL | hHL <;> rcases hTL with hTL | hTL <;>
    simp only [hHL,hTL,List.replicate,List.sum_cons,List.sum_nil,
      Nat.add_zero,Int.ofNat_zero,Int.ofNat_one,Int.zero_mul,Int.one_mul,
      Int.mul_zero,Int.mul_one] at hs ⊢ <;> omega

theorem right_frame_mod9 (f : PeriodicCapGluing.CapFrame)
    (X Y : List Nat) (cL cR d v : Nat)
    (hf : N76UniformCapGluing.Shape f) (hF : RightFields f)
    (hc : cL≤1) (hHigh : exitCarry X.reverse f.highIn=cR)
    (h : Accept (PeriodicCapGluing.rightFrame f cL d v) X Y) :
    (Y.sum:Int)%9=(2*((X.sum:Int)%9)+frameOffset f cL cR d v)%9 := by
  have he := congrArg (fun a : Int => a%9)
    (right_frame_balance f X Y cL cR d v hf hF hc hHigh h)
  simpa [Int.add_emod,Int.mul_emod] using he

#print axioms right_frame_balance
#print axioms right_frame_mod9
end PeriodicCapGluing.Mass

