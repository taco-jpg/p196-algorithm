import P196.Boundaries.Seam228.OddRowSupport.OriginalRow
import P196.Boundaries.Scalar240.Charges.ChargeSupport
import P196.Boundaries.Scalar240.Core.JointPhysical

/-! Joint physical-carry/source-charge support for actual clock-zero W20 edges.
The unchanged generic Paths algorithm supplies support correctness. The same
eight-field physical tuple supplies both carries and the coefficient charge.
This module does not define a constructor search or a JavaScript verifier. -/
namespace W20ScalarT240.JointChargeSupport
open Agent2Exterior N228OddCellJoin N228OddRowSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure Cell where
  physical : List Nat
  sourceResidue : Nat
  targetResidue : Nat
  deriving DecidableEq

def source (cell : Cell) : Nat :=
  leftState cell.physical + 4 * cell.sourceResidue

def target (cell : Cell) : Nat :=
  rightState cell.physical + 4 * cell.targetResidue

def layer (allowed : Nat → Nat → Nat → Bool) (j : Nat) : List Cell :=
  (List.range 11).flatMap fun r =>
    (maskedRows (allowed j)).map fun physical =>
      ⟨physical, r, ChargeSupport.transition j r (physical.getD 0 0)⟩

def startStates (starts : List Nat) : List Nat :=
  starts.map fun p => p + 4 * 0

def endStates (ends : List Nat) (residue : Nat) : List Nat :=
  ends.map fun p => p + 4 * residue

def supportedValues (n residue : Nat) (allowed : Nat → Nat → Nat → Bool)
    (starts ends : List Nat) (j : Nat) (k : Fin 8) : List Nat :=
  (supportedRows source target
    (chainLayers (layer allowed) 0 j)
    (layer allowed j)
    (chainLayers (layer allowed) (j + 1) (n - (j + 1)))
    (startStates starts) (endStates ends residue)).map
      (fun cell => cell.physical.getD k.val 0)


def actualCell (Q : List Nat) (L H d e z : Nat → Nat) (j : Nat) : Cell :=
  ⟨rowAt (fun i => Q.getD i 0) L H d e z j,
    ChargeSupport.prefixResidue Q j,
    ChargeSupport.prefixResidue Q (j + 1)⟩

private theorem actual_cell_mem (Q : List Nat) (L H d e z : Nat → Nat)
    (allowed : Nat → Nat → Nat → Bool) (j : Nat) (hj : j < Q.length)
    (hc : OriginalCell (fun i => Q.getD i 0) L H d e z j)
    (hm : ∀ k, k < 8 →
      allowed j k ((rowAt (fun i => Q.getD i 0) L H d e z j).getD k 0) = true) :
    actualCell Q L H d e z j ∈ layer allowed j := by
  unfold layer
  apply List.mem_flatMap.mpr
  refine ⟨ChargeSupport.prefixResidue Q j,
    List.mem_range.mpr (ChargeSupport.prefixResidue_lt Q j), ?_⟩
  apply List.mem_map.mpr
  refine ⟨rowAt (fun i => Q.getD i 0) L H d e z j,
    rowAt_masked _ L H d e z j (allowed j) hc hm, ?_⟩
  change Cell.mk _ _ (ChargeSupport.transition j (ChargeSupport.prefixResidue Q j)
    (Q.getD j 0)) = Cell.mk _ _ (ChargeSupport.prefixResidue Q (j + 1))
  rw [ChargeSupport.prefixResidue_step Q j hj]

private theorem actual_segment_path (Q : List Nat) (L H d e z : Nat → Nat)
    (allowed : Nat → Nat → Nat → Bool) (first n : Nat)
    (hn : first + n ≤ Q.length)
    (hc : ∀ j, j < Q.length → OriginalCell (fun i => Q.getD i 0) L H d e z j)
    (hm : ∀ j, j < Q.length → ∀ k, k < 8 →
      allowed j k ((rowAt (fun i => Q.getD i 0) L H d e z j).getD k 0) = true) :
    RowPath source target (chainLayers (layer allowed) first n)
      (stateCode (L first) (H first) + 4 * ChargeSupport.prefixResidue Q first)
      (stateCode (L (first + n)) (H (first + n)) +
        4 * ChargeSupport.prefixResidue Q (first + n)) := by
  apply actual_chain_path source target (layer allowed) (actualCell Q L H d e z)
    (fun j => stateCode (L j) (H j) + 4 * ChargeSupport.prefixResidue Q j) first n
  · intro j hj
    exact actual_cell_mem Q L H d e z allowed (first + j) (by omega)
      (hc (first + j) (by omega)) (hm (first + j) (by omega))
  · intro j hj
    rfl
  · intro j hj
    rfl

/-- The complete actual physical assignment and its source charge give one
shared product path. No independent carry or residue witness is chosen. -/
theorem original_joint_path (Q : List Nat) (L H d e z : Nat → Nat)
    (residue : Nat) (hcharge : alternatingSum Q % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hc : ∀ j, j < Q.length → OriginalCell (fun i => Q.getD i 0) L H d e z j)
    (hm : ∀ j, j < Q.length → ∀ k, k < 8 →
      allowed j k ((rowAt (fun i => Q.getD i 0) L H d e z j).getD k 0) = true) :
    RowPath source target (chainLayers (layer allowed) 0 Q.length)
      (stateCode (L 0) (H 0))
      (stateCode (L Q.length) (H Q.length) + 4 * residue) := by
  have hp := actual_segment_path Q L H d e z allowed 0 Q.length (by omega) hc hm
  have he := ChargeSupport.concrete_row_end Q residue hcharge
  simpa only [Nat.zero_add, ChargeSupport.prefixResidue_zero, he,
    Nat.mul_zero, Nat.add_zero] using hp

/-- Every relation state in an allowed layer belongs to the44-state domain. -/
theorem layer_state_bounds (allowed : Nat → Nat → Nat → Bool) (j : Nat)
    (cell : Cell) (h : cell ∈ layer allowed j) :
    source cell < 44 ∧ target cell < 44 := by
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have hpr := (List.mem_filter.mp hp).1
  have hb := List.all_eq_true.mp joined_state_bounds p hpr
  have hbounds : leftState p < 4 ∧ rightState p < 4 := of_decide_eq_true hb
  have hrr : r < 11 := List.mem_range.mp hr
  have htr : ChargeSupport.transition j r (p.getD 0 0) < 11 :=
    Nat.mod_lt _ (by decide)
  change leftState p + 4 * r < 44 ∧
    rightState p + 4 * ChargeSupport.transition j r (p.getD 0 0) < 44
  omega


/-- Complete prefix/suffix support preserves every one of the eight actual
physical fields under the same source-charge constraint. -/
theorem original_joint_value_survives (Q : List Nat) (L H d e z : Nat → Nat)
    (residue : Nat) (hcharge : alternatingSum Q % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool) (starts ends : List Nat)
    (hs : stateCode (L 0) (H 0) ∈ starts)
    (ht : stateCode (L Q.length) (H Q.length) ∈ ends)
    (hc : ∀ i, i < Q.length → OriginalCell (fun a => Q.getD a 0) L H d e z i)
    (hm : ∀ i, i < Q.length → ∀ a, a < 8 →
      allowed i a ((rowAt (fun b => Q.getD b 0) L H d e z i).getD a 0) = true)
    (j : Nat) (hj : j < Q.length) (k : Fin 8) :
    (rowAt (fun i => Q.getD i 0) L H d e z j).getD k.val 0 ∈
      supportedValues Q.length residue allowed starts ends j k := by
  have he := ChargeSupport.concrete_row_end Q residue hcharge
  have hp : RowPath source target (chainLayers (layer allowed) 0 j)
      (stateCode (L 0) (H 0) + 4 * 0)
      (source (actualCell Q L H d e z j)) := by
    have hp' := actual_segment_path Q L H d e z allowed 0 j (by omega) hc hm
    change RowPath source target (chainLayers (layer allowed) 0 j)
      (stateCode (L 0) (H 0) + 4 * 0)
      (stateCode (L j) (H j) + 4 * ChargeSupport.prefixResidue Q j)
    simpa only [Nat.zero_add, ChargeSupport.prefixResidue_zero] using hp'
  have hq : RowPath source target
      (chainLayers (layer allowed) (j + 1) (Q.length - (j + 1)))
      (target (actualCell Q L H d e z j))
      (stateCode (L Q.length) (H Q.length) + 4 * residue) := by
    have hq' := actual_segment_path Q L H d e z allowed (j + 1)
      (Q.length - (j + 1)) (by omega) hc hm
    have hend : j + 1 + (Q.length - (j + 1)) = Q.length := by omega
    change RowPath source target
      (chainLayers (layer allowed) (j + 1) (Q.length - (j + 1)))
      (stateCode (L (j + 1)) (H (j + 1)) +
        4 * ChargeSupport.prefixResidue Q (j + 1))
      (stateCode (L Q.length) (H Q.length) + 4 * residue)
    simpa only [hend, he] using hq'
  have hs' : stateCode (L 0) (H 0) + 4 * 0 ∈ startStates starts :=
    List.mem_map.mpr ⟨stateCode (L 0) (H 0), hs, rfl⟩
  have ht' : stateCode (L Q.length) (H Q.length) + 4 * residue ∈
      endStates ends residue :=
    List.mem_map.mpr ⟨stateCode (L Q.length) (H Q.length), ht, rfl⟩
  exact retain_supported_value source target _ _ _
    (startStates starts) (endStates ends residue)
    (actualCell Q L H d e z j) (fun cell => cell.physical.getD k.val 0)
    (actual_cell_mem Q L H d e z allowed j hj (hc j hj) (hm j hj))
    (stateCode (L 0) (H 0) + 4 * 0)
    (stateCode (L Q.length) (H Q.length) + 4 * residue) hs' ht' hp hq

/-- The exact original clock-zero edge supplies the physical part of one path,
with its actual W20 and scalar boundary ports. -/
theorem edge_joint_path (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ j, j < width → ∀ k, k < 8 →
      allowed j k ((physicalRow t src dst j).getD k 0) = true) :
    RowPath source target (chainLayers (layer allowed) 0 width)
      (stateCode (leftLow t (cut t)) (leftHigh t (cut t)))
      (stateCode (scalarCarry t) (scalarCarry t) + 4 * residue) := by
  obtain ⟨hsrc, hdst, hL0, hH0, hLn, hHn⟩ := edge_physical_data width t src dst h
  have hp := original_joint_path src (lowCarry t src) (highCarry t src)
    (lowDigit t src) (highDigit t src) (fun j => dst.getD j 0)
    residue hcharge allowed
    (fun j hj => edge_original_cell width t src dst h hg j (by omega))
    (fun j hj k hk => hm j (by omega) k hk)
  simpa only [hsrc, hL0, hH0, hLn, hHn] using hp

/-- Both boundary-support passes retain every supplied actual edge. -/
theorem edge_joint_boundaries_survive (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ j, j < width → ∀ k, k < 8 →
      allowed j k ((physicalRow t src dst j).getD k 0) = true)
    (starts ends : List Nat)
    (hs : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ starts)
    (ht : stateCode (scalarCarry t) (scalarCarry t) ∈ ends) :
    stateCode (scalarCarry t) (scalarCarry t) + 4 * residue ∈
      forward source target (chainLayers (layer allowed) 0 width) (startStates starts) ∧
    stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈
      backward source target (chainLayers (layer allowed) 0 width) (endStates ends residue) := by
  have hp := edge_joint_path width t src dst h hg residue hcharge allowed hm
  have hs' : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ startStates starts := by
    exact List.mem_map.mpr ⟨_, hs, by simp⟩
  have ht' : stateCode (scalarCarry t) (scalarCarry t) + 4 * residue ∈ endStates ends residue :=
    List.mem_map.mpr ⟨_, ht, rfl⟩
  constructor
  · exact (mem_forward source target _ _ _).mpr ⟨_, hs', hp⟩
  · exact (mem_backward source target _ _ _).mpr ⟨_, ht', hp⟩


/-- Sound deletion for an arbitrary actual field, with original boundary masks. -/
theorem edge_joint_value_survives (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ a, a < 8 →
      allowed i a ((physicalRow t src dst i).getD a 0) = true)
    (starts ends : List Nat)
    (hs : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ starts)
    (ht : stateCode (scalarCarry t) (scalarCarry t) ∈ ends)
    (j : Nat) (hj : j < width) (k : Fin 8) :
    (physicalRow t src dst j).getD k.val 0 ∈
      supportedValues width residue allowed starts ends j k := by
  obtain ⟨hsrc, hdst, hL0, hH0, hLn, hHn⟩ := edge_physical_data width t src dst h
  have hs' : stateCode (lowCarry t src 0) (highCarry t src 0) ∈ starts := by
    rw [hL0, hH0]
    exact hs
  have ht' : stateCode (lowCarry t src src.length) (highCarry t src src.length) ∈ ends := by
    rw [hsrc, hLn, hHn]
    exact ht
  have hp := original_joint_value_survives src (lowCarry t src) (highCarry t src)
    (lowDigit t src) (highDigit t src) (fun i => dst.getD i 0)
    residue hcharge allowed starts ends hs' ht'
    (fun i hi => edge_original_cell width t src dst h hg i (by omega))
    (fun i hi a ha => hm i (by omega) a ha) j (by omega) k
  simpa only [hsrc, physicalRow] using hp

/-- The four-state boundary domains used by the measured44-state control contain
both actual ports as consequences of the original physical edge. -/
theorem edge_joint_value_survives_four (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ a, a < 8 →
      allowed i a ((physicalRow t src dst i).getD a 0) = true)
    (j : Nat) (hj : j < width) (k : Fin 8) :
    (physicalRow t src dst j).getD k.val 0 ∈
      supportedValues width residue allowed (List.range 4) (List.range 4) j k := by
  have hb := edge_boundary_codes_lt width t src dst h
  exact edge_joint_value_survives width t src dst h hg residue hcharge allowed hm
    (List.range 4) (List.range 4) (List.mem_range.mpr hb.1) (List.mem_range.mpr hb.2)
    j hj k

#print axioms original_joint_path
#print axioms layer_state_bounds
#print axioms original_joint_value_survives
#print axioms edge_joint_path
#print axioms edge_joint_boundaries_survive
#print axioms edge_joint_value_survives
#print axioms edge_joint_value_survives_four
end W20ScalarT240.JointChargeSupport
