import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Core
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Collars
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Boundary
import P196.Boundaries.UniformCaps.UniformCapGluing.First228

/-! Complete physical cap checks for the verified spatial-four bulk.
Both seam carries are forced by the actual normalization through a full
tile. No internal carry is freely chosen in these concrete statements. -/
namespace PeriodicCapGluing.SpatialFour
open N228SpatialFourBulk N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def leftFrameAt (t s : Nat) :=
  PeriodicCapGluing.leftFrame (tableFrame (t%76))
    (N228SpatialFourBulk.highIn t s) (lowDigit t s) (highDigit t s)
    (cell (t+1) s)

def rightFrameAt (t s : Nat) :=
  PeriodicCapGluing.rightFrame (tableFrame (t%76))
    (N228SpatialFourBulk.lowIn t s) (highDigit t (s+3))
    (cell (t+1) (s+3))

/-- Two complete accepted spatial-four caps produce one exact original
edge. Source and target free cap widths are not prescribed. -/
theorem collar_accept (t s : Nat) (P R P' R' : List Nat)
    (hL : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s))
    (hR : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++R')) :
    Accept (tableFrame (t%76))
      ((P++word t s)++(word t s++R))
      ((P'++word (t+1) s)++(word (t+1) s++R')) := by
  have hbP : bounded P := by
    intro x hx
    exact hL.1 x (List.mem_append_left _ hx)
  have hbR : bounded R := by
    intro x hx
    exact hR.1 x (List.mem_append_right _ hx)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  obtain ⟨hA,hB,hDR,hHR,hHL⟩ :=
    collar_interfaces (tableFrame (t%76)) P R t s hf hbP hbR
  exact PeriodicCapGluing.accept_join (tableFrame (t%76))
    (P++word t s) (word t s++R) (P'++word (t+1) s) (word (t+1) s++R')
    (N228SpatialFourBulk.lowIn t s) (N228SpatialFourBulk.highIn t s)
    (lowDigit t s) (highDigit t s) (highDigit t (s+3))
    (cell (t+1) s) (cell (t+1) (s+3))
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hA hB hDR hHR hHL ⟨_,rfl⟩ hL hR

/-- At an aligned left cut the two synthetic cap checks are necessary
and sufficient for the complete physical edge. The discarded overlap
coefficient is restored from the existing exact bulk-window theorem. -/
theorem collar_accept_iff (t s : Nat) (P R P' R' : List Nat)
    (hlen : P.length=P'.length) :
    Accept (tableFrame (t%76))
      ((P++word t s)++(word t s++R))
      ((P'++word (t+1) s)++(word (t+1) s++R')) ↔
    Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s) ∧
    Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++R') := by
  constructor
  · intro h
    have hbP : bounded P := by
      intro x hx
      exact h.1 x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))
    have hbR : bounded R := by
      intro x hx
      exact h.1 x (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hx))))
    have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
    obtain ⟨hA,hB,hDR,hHR,hHL⟩ :=
      collar_interfaces (tableFrame (t%76)) P R t s hf hbP hbR
    exact (PeriodicCapGluing.accept_iff (tableFrame (t%76))
      (P++word t s) (word t s++R) (P'++word (t+1) s) (word (t+1) s++R')
      (N228SpatialFourBulk.lowIn t s) (N228SpatialFourBulk.highIn t s)
      (lowDigit t s) (highDigit t s) (highDigit t (s+3))
      (cell (t+1) s) (cell (t+1) (s+3))
      hf.highLeft hf.highRight hf.highSum hf.targetSum
      hA hB hDR hHR hHL ⟨_,rfl⟩
      (by simp only [List.length_append,word,List.length_cons,List.length_nil,hlen])
      (boundary_coefficient t s)).mp h
  · rintro ⟨hL,hR⟩
    exact collar_accept t s P R P' R' hL hR

#print axioms collar_accept
#print axioms collar_accept_iff
end PeriodicCapGluing.SpatialFour
