import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds

/-! Retain the full phase34 terminal10 while exposing the same remaining
word. The terminal14 specialization bounds its actual preceding cell. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyFourInterior
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase34Interior (W : List Nat) (d : Nat) : List Nat :=
  List.zipWith (·+·) (digits W 1++[(d+exitCarry W 1)%10])
    ((1+exitCarry W.reverse ((d+1)/10))::
      (digits W.reverse ((d+1)/10)).reverse)

/-- The same W and its actual forward/reverse carries occur on both sides.
This identity includes W=[] and both actual terminal choices5/14. -/
theorem phase34_five_fourteen_terminal_factor
    (W : List Nat) (d : Nat) (hW : bounded W) (hd : d=5 ∨ d=14) :
    phase34Prefix (W++[d])=phase34Interior W d++[10] := by
  have hc : exitCarry W 1≤1 := exit_bound W 1 (by decide) hW
  have hlo : digits (W++[d]) 1=digits W 1++[(d+exitCarry W 1)%10] := by
    simp only [digits_append,digits,List.append_nil]
  have hhi : (digits (W++[d]).reverse 1).reverse=
      (digits W.reverse ((d+1)/10)).reverse++[(d+1)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,digits,List.reverse_cons]
  have hex : exitCarry (W++[d]).reverse 1=
      exitCarry W.reverse ((d+1)/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry]
  have hcout : exitCarry (W++[d]) 1=(d+exitCarry W 1)/10 := by
    simp only [exit_append,exitCarry]
  have hterm : 4+(d+exitCarry W 1)/10+(d+1)%10=10 := by
    rcases hd with rfl|rfl <;> omega
  have hlen : (digits W 1++[(d+exitCarry W 1)%10]).length=
      ((1+exitCarry W.reverse ((d+1)/10))::
        (digits W.reverse ((d+1)/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+(d+exitCarry W 1)/10]) (l₂' := [(d+1)%10]) hlen
  unfold phase34Prefix
  rw [hlo,hhi,hex,hcout]
  simpa only [phase34Interior,List.append_assoc,List.cons_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,hterm] using hj

/-- If the actual source terminal is14, the full image preceding terminal10
has last coefficient at most14. The nonempty W is retained explicitly. -/
theorem phase34_fourteen_last_le_fourteen
    (W Z : List Nat) (hW : bounded W) (hne : W≠[])
    (hmap : phase34Prefix (W++[14])=Z++[10]) :
    Z.getLastD 0≤14 := by
  have hf := phase34_five_fourteen_terminal_factor W 14 hW (Or.inr rfl)
  have hZ : phase34Interior W 14=Z :=
    List.append_cancel_right (hf.symm.trans hmap)
  have hc : exitCarry W 1≤1 := exit_bound W 1 (by decide) hW
  have he := phase14_shifted_last W 1 1 ((14+exitCarry W 1)%10)
    (1+exitCarry W.reverse 1) hne
  change (phase34Interior W 14).getLastD 0=
    (14+exitCarry W 1)%10+(W.getLastD 0+1)%10 at he
  rw [hZ] at he
  have hm : (14+exitCarry W 1)%10=4+exitCarry W 1 := by omega
  rw [hm] at he
  have hr := Nat.mod_lt (W.getLastD 0+1) (by decide : 0<10)
  omega

#print axioms phase34_five_fourteen_terminal_factor
#print axioms phase34_fourteen_last_le_fourteen
end UniformCapLeftTailDynamics.PhaseThirtyFourInterior
