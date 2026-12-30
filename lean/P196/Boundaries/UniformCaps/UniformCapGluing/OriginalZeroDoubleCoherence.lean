import P196.Boundaries.UniformCaps.UniformCapGluing.OriginalSpatialCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroDoubleCoherence

/-! Exact two-zero classification on original First228 words.
This reuses the accepted original-word freezing bridge unchanged.
Both outer carries remain the carries of the same actual source word. -/
namespace N76OriginalZeroDoubleCoherence
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapPrefixGraph
open N76RightInteriorCoherence N76RightZeroDoubleCoherence
open N76OriginalSpatialCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The three alternatives, including their exact carry requirements,
hold on the actual successor word, without a uniform-cap assumption. -/
theorem first228_high_stationary_zero_double
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Fin 228) (hH : Six.high t=true) (hM : Six.moving t=false)
    (P T : List Nat) (a b c : Nat)
    (hQ : Q t=P++a::b::c::T)
    (hZ : P.length+2<(Q (nextPhase t)).length)
    (z1 : coeff (Q (nextPhase t)) (P.length+1)=0)
    (z2 : coeff (Q (nextPhase t)) (P.length+2)=0) :
    (a=0 ∧ b=0 ∧ c=0) ∨
    (a=9 ∧ b=9 ∧ c=9 ∧
      exitCarry P (tableFrame (t.val%76)).lowIn=1 ∧
      exitCarry T.reverse (tableFrame (t.val%76)).highIn=1) ∨
    (a=9 ∧ b=10 ∧ c=9 ∧
      exitCarry P (tableFrame (t.val%76)).lowIn=0 ∧
      exitCarry T.reverse (tableFrame (t.val%76)).highIn=0) := by
  let f := tableFrame (t.val%76)
  have hf : Shape f := table_shape _ (Nat.mod_lt _ (by decide))
  have literal := (literal_first228_iff_original Q).mpr h
  have edge : Accept f (Q t) (Q (nextPhase t)) := by
    simpa only [Nat.mod_eq_of_lt t.isLt] using literal t.val t.isLt
  have frozen := actual_accept_frozen_left f (Q t) (Q (nextPhase t)) hf edge
  have gh : f.highLeft0.length=1 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm : f.targetLeft.length=0 := by
    simpa [f,hM] using (original_prefix_geometry t).2
  rw [hQ] at frozen
  exact physical_high_stationary_zero_double f P T (Q (nextPhase t))
    a b c f.lowIn ((hiPad f (P++a::b::c::T)).headD 0)
    (f.targetLeft.headD 0) hf.lowIn hf.highIn gh gm hZ z1 z2 frozen

#print axioms first228_high_stationary_zero_double
end N76OriginalZeroDoubleCoherence
