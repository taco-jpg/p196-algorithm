import P196.NeutralNineCap.EightBulkTwoColumnGraph
import Lean.PrivateName

/-! Exact finite-prefix projection for the original eight-band clock.
The omitted-tail inlet is shared by all displayed cells. Erasing a final
displayed cell absorbs that SAME coefficient into the reverse inlet.
No graph census or physical cap existence is asserted.
-/
namespace NeutralNineCap.EightBulkPrefixLift

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingPrefixWordLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTwoColumnGraph
    `NeutralNineCap.EightBulkTwoColumnGraph.word_length))
macro "existingPrefixWordClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTwoColumnGraph
    `NeutralNineCap.EightBulkTwoColumnGraph.word_clock))
macro "existingPrefixFrameClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTwoColumnGraph
    `NeutralNineCap.EightBulkTwoColumnGraph.frame_clock))
macro "existingPrefixNextWordClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTwoColumnGraph
    `NeutralNineCap.EightBulkTwoColumnGraph.next_word_clock))

def Step (t : Fin 304) (P Q : List Nat) (b : Nat) : Prop :=
  prefixFrame (rightFrameAt t.val) (word t.val++P) b =
    ((rightFrameAt t.val).targetLeft++
      word (EightBulkRotation.next t.val)++Q).take (8+P.length)

instance (t : Fin 304) (P Q : List Nat) (b : Nat) :
    Decidable (Step t P Q b) := by
  unfold Step
  infer_instance

/-- Reuse the complete-window prefix theorem twice. The temporary highIn
field is a calculation device; no modified-frame acceptance is assumed. -/
theorem prefixFrame_take_append (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (b : Nat) :
    (prefixFrame f (P++T) b).take P.length =
      prefixFrame f P (exitCarry T.reverse b) := by
  let g : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame := { f with highIn := b }
  have hfull := take_window_prefix g (P++T) []
  simp only [List.append_nil,List.reverse_nil,exitCarry] at hfull
  change (frameWindow g (P++T)).take (P++T).length =
    prefixFrame f (P++T) b at hfull
  have hshort := take_window_prefix g P T
  change (frameWindow g (P++T)).take P.length =
    prefixFrame f P (exitCarry T.reverse b) at hshort
  have hh := congrArg (List.take P.length) hfull
  have hlen : P.length≤(P++T).length := by
    simp only [List.length_append]
    omega
  rw [List.take_take,Nat.min_eq_left hlen,hshort] at hh
  exact hh.symm

/-- Every complete actual edge projects at any displayed prefix depth.
Both tails are arbitrary, including empty lists. The inlet belongs to
the SAME omitted source tail, and the target crop remains unchanged. -/
theorem actual_prefix_step (t : Nat) (P Q T U : List Nat) (b : Nat)
    (hlen : P.length=Q.length)
    (ha : Accept (rightFrameAt t)
      (word t++(P++T)) (word (t+1)++(Q++U)))
    (hb : exitCarry T.reverse (rightFrameAt t).highIn=b) :
    Step (EightBulkTwoColumnGraph.clock t) P Q b := by
  have hp := take_window_prefix (rightFrameAt t) (word t++P) T
  rw [List.append_assoc,ha.2.2.1,hb] at hp
  have hs : (word t++P).length=8+P.length := by
    simp only [List.length_append,existingPrefixWordLength]
  rw [hs] at hp
  have he : (rightFrameAt t).targetLeft++(word (t+1)++(Q++U))++
      (rightFrameAt t).targetRight =
      ((rightFrameAt t).targetLeft++word (t+1)++Q)++
        (U++(rightFrameAt t).targetRight) := by
    simp only [List.append_assoc]
  rw [he,List.take_append_of_le_length (by
    simp only [List.length_append,existingPrefixWordLength]
    omega)] at hp
  change prefixFrame (rightFrameAt (t%304)) (word (t%304)++P) b =
    ((rightFrameAt (t%304)).targetLeft++
      word (EightBulkRotation.next (t%304))++Q).take (8+P.length)
  rw [existingPrefixFrameClock t,existingPrefixWordClock t,
    existingPrefixNextWordClock t]
  exact hp.symm

/-- A deeper edge projects to the preceding depth using its actual
last displayed coefficient. The independent next inlet is unchanged by
this statement and is bound only when the next row becomes a source. -/
theorem erase_last_cell (t : Fin 304) (P Q : List Nat) (z Z d : Nat)
    (hlen : P.length=Q.length)
    (h : Step t (P++[z]) (Q++[Z]) d) :
    Step t P Q ((z+d)/10) := by
  unfold Step at h ⊢
  have hleft :
      (prefixFrame (rightFrameAt t.val) (word t.val++(P++[z])) d).take
        (8+P.length) =
      prefixFrame (rightFrameAt t.val) (word t.val++P) ((z+d)/10) := by
    have hh := prefixFrame_take_append (rightFrameAt t.val)
      (word t.val++P) [z] d
    simpa only [List.append_assoc,List.length_append,existingPrefixWordLength,
      List.reverse_cons,List.reverse_nil,exitCarry] using hh
  have hh := congrArg (List.take (8+P.length)) h
  rw [hleft,List.take_take,Nat.min_eq_left (by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega)] at hh
  have he : (rightFrameAt t.val).targetLeft++
      word (EightBulkRotation.next t.val)++(Q++[Z]) =
      ((rightFrameAt t.val).targetLeft++
        word (EightBulkRotation.next t.val)++Q)++[Z] := by
    simp only [List.append_assoc]
  rw [he,List.take_append_of_le_length (by
    simp only [List.length_append,existingPrefixWordLength]
    omega)] at hh
  exact hh

/-- The depth-two instance is exactly the previously checked graph
relation, including its independently supplied target state bit. -/
theorem two_cell_step_iff (t : Fin 304)
    (s s' : EightBulkTwoColumnGraph.State) :
    Step t [s.x.val,s.y.val] [s'.x.val,s'.y.val] s.b.val ↔
      EightBulkTwoColumnGraph.Step t s s' := by
  rfl

#print axioms prefixFrame_take_append
#print axioms actual_prefix_step
#print axioms erase_last_cell
#print axioms two_cell_step_iff

end NeutralNineCap.EightBulkPrefixLift
