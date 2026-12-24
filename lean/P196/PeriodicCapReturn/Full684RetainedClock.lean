import P196.PeriodicCapReturn.Full684RetainedPrefix

/-! Only the coefficient/frame lookup clock is reduced modulo228.
The retained source and target lists remain arbitrary original-row values.
No equality of cap rows separated by228 steps is asserted. -/
namespace PeriodicCapReturn.Full684RetainedClock
open N228SpatialThreeBulk
open PeriodicCapReturn.Full684RetainedPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cell_mod228 (t s : Nat) :
    cell (t%228) s=cell t s := by
  have hm : (t%228)%114=t%114 := by omega
  simp only [cell,hm]

private theorem cell_next_mod228 (t s : Nat) :
    cell (t%228+1) s=cell (t+1) s := by
  have hm : (t%228+1)%114=(t+1)%114 := by omega
  simp only [cell,hm]

theorem word_next_mod228 (t s : Nat) :
    word (t%228+1) s=word (t+1) s := by
  simp only [word,cell_next_mod228]

theorem right_frame_mod228 (t s : Nat) :
    rightFrameAt (t%228) s=rightFrameAt t s := by
  have hm : (t%228)%76=t%76 := by omega
  simp only [right_frame_formula,hm,N228SpatialThreeBulk.lowIn,
    N228SpatialThreeBulk.highDigit,N228SpatialThreeBulk.highIn,
    cell_mod228,cell_next_mod228]

theorem target_prefix_mod228 (s t : Nat) (B : List Nat) :
    targetPrefix s (t%228) B=targetPrefix s t B := by
  simp only [targetPrefix,right_frame_mod228,word_next_mod228]

/-- The exact original necessary edge depends only on its table phase.
A and B can be distinct lists from any two actual cap rows. -/
theorem edge_mod228 (s t : Nat) (A B : List Nat) :
    Edge s (t%228) A B ↔ Edge s t A B := by
  simp only [Edge,right_frame_mod228,word_mod228,target_prefix_mod228]

/-- Actual684 closure has the expected table successor, including683-to0.
This is an index identity, not a shorter cap-return assertion. -/
theorem successor_phase684 (t : Nat) :
    ((t+1)%684)%228=(t%228+1)%228 := by
  omega

#print axioms cell_mod228
#print axioms word_next_mod228
#print axioms right_frame_mod228
#print axioms target_prefix_mod228
#print axioms edge_mod228
#print axioms successor_phase684
end PeriodicCapReturn.Full684RetainedClock
