import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.Caps
import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.HalfShift
import P196.UniformCapGluing.Right114

/-! Actual RIGHT cap transport under the verified 114-time / four-cell
covariance. All cap rows remain independent. The original physical RIGHT
frame period38 is reused, rather than recertified or assumed for LEFT.
-/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem physical_right_time114 (t c d v : Nat) :
    PeriodicCapGluing.rightFrame (tableFrame ((t+114)%76)) c d v=
      PeriodicCapGluing.rightFrame (tableFrame (t%76)) c d v := by
  change N76UniformCapGluing.rightFrame (tableFrame ((t+114)%76)) c d v=
    N76UniformCapGluing.rightFrame (tableFrame (t%76)) c d v
  rw [N76UniformCapGluing.rightFrame_reduce38,
    N76UniformCapGluing.rightFrame_reduce38]
  have hm : (t+114)%38=t%38 := by omega
  rw [hm]

/-- Every actual physical field is preserved. This includes the original
exit-selected right pads and suffix guards, not only the collar values. -/
theorem rightFrameAt_time114 (t s : Nat) :
    rightFrameAt (t+114) s=rightFrameAt t (s+4) := by
  simp only [right_frame_formula,lowIn,lastDigit,highIn]
  rw [show t+114+1=(t+1)+114 from by omega]
  simp only [cell_time114]
  exact physical_right_time114 t _ _ _

theorem rightFrameAt_mod228 (t s : Nat) :
    rightFrameAt (t%228) s=rightFrameAt t s := by
  have hm : t%228%76=t%76 := by omega
  have hn : (t%228+1)%228=(t+1)%228 := by omega
  simp only [right_frame_formula,lowIn,lastDigit,highIn,cell,
    Nat.mod_mod,hm,hn]

theorem rightFrameAt_mod8 (t s : Nat) :
    rightFrameAt t (s%8)=rightFrameAt t s := by
  have hs (k : Nat) : (s%8+k)%8=(s+k)%8 := by omega
  simp only [right_frame_formula,lowIn,lastDigit,highIn,cell,Nat.mod_mod,hs]

private theorem word_time_eq (u v s : Nat) (h : u%228=v%228) :
    word u s=word v s := by
  rw [←word_mod228 u s,←word_mod228 v s,h]

def shiftRight114 (R : Nat → List Nat) (t : Nat) : List Nat :=
  R ((t+114)%228)

/-- Shift every independent cap row by114 and shift the spatial cut by4.
The closing edge is the same actual cyclic edge under reindexing. -/
theorem rightCaps228_time114 (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) :
    RightCaps228 (shiftRight114 R) (s+4) := by
  intro t ht
  have hh := h ((t+114)%228) (Nat.mod_lt _ (by decide))
  change Accept (rightFrameAt ((t+114)%228) s)
    (word ((t+114)%228) s++R ((t+114)%228))
    (word (((t+114)%228)+1) s++R ((((t+114)%228)+1)%228)) at hh
  change Accept (rightFrameAt t (s+4))
    (word t (s+4)++shiftRight114 R t)
    (word (t+1) (s+4)++shiftRight114 R ((t+1)%228))
  have hw : word (((t+114)%228)+1) s=word (t+1) (s+4) := by
    calc
      _=word ((t+1)+114) s := word_time_eq _ _ s (by omega)
      _=word (t+1) (s+4) := word_time114 (t+1) s
  have hn : (((t+114)%228)+1)%228=(((t+1)%228)+114)%228 := by omega
  simpa only [rightFrameAt_mod228,rightFrameAt_time114,word_mod228,
    word_time114,hw,hn,shiftRight114] using hh

theorem rightCaps228_mod8 (R : Nat → List Nat) (s : Nat) :
    RightCaps228 R (s%8) ↔ RightCaps228 R s := by
  constructor <;> intro h t ht <;> have hh := h t ht
  · change Accept (rightFrameAt t (s%8)) (word t (s%8)++R t)
      (word (t+1) (s%8)++R ((t+1)%228)) at hh
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%228))
    simpa only [rightFrameAt_mod8,word_mod8] using hh
  · change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%228)) at hh
    change Accept (rightFrameAt t (s%8)) (word t (s%8)++R t)
      (word (t+1) (s%8)++R ((t+1)%228))
    simpa only [rightFrameAt_mod8,word_mod8] using hh

#print axioms rightFrameAt_time114
#print axioms rightCaps228_time114
#print axioms rightCaps228_mod8
end N228SpatialEightB
