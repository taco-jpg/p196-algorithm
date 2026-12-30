import P196.ScalarCapChecks240.PhaseCharge
import P196.ThreeLapSeamCycles.OddNormalization.RowSupport.Paths

/-!
Concrete coefficient-domain support for the original W20 T240 phase charge.
The layered-path algorithm and correctness are imported unchanged from d64b's
N228OddRowSupport.Paths (issue 481, comment 8022504958). Only the ordered
modulo-eleven coefficient transition and its binding to a concrete row are
supplied here. This is a necessary filter, not a construction witness, search
result, generic GAC-domination theorem, or JavaScript serialization proof.
-/

namespace W20ScalarT240.ChargeSupport

open Agent2Exterior N228OddRowSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- The source and target share one actual prefix residue. -/
structure Cell where
  source : Nat
  value : Nat
  target : Nat
  deriving DecidableEq

/-- Positions remain in the original low-normalization order. -/
def transition (j r v : Nat) : Nat :=
  (r + if j % 2 = 0 then v else 10 * v) % 11

/-- Exactly eleven possible source states; the coefficient domain is unchanged. -/
def layer (domains : Nat → List Nat) (j : Nat) : List Cell :=
  (List.range 11).flatMap fun r =>
    (domains j).map fun v => ⟨r, v, transition j r v⟩

/-- Alternating charge of the actual ordered prefix, represented in 0,...,10. -/
def prefixResidue (Q : List Nat) (j : Nat) : Nat :=
  (alternatingSum (Q.take j) % 11).toNat

def actualCell (Q : List Nat) (j : Nat) : Cell :=
  ⟨prefixResidue Q j, Q.getD j 0, prefixResidue Q (j + 1)⟩

def prescribedResidue (width t : Nat) : Nat :=
  (phaseCharge (paritySign width) t % 11).toNat

/-- Full-prefix/full-suffix support with the selected cell's states shared. -/
def supportedValues (n residue : Nat) (domains : Nat → List Nat)
    (j : Nat) : List Nat :=
  (supportedRows Cell.source Cell.target
    (chainLayers (layer domains) 0 j)
    (layer domains j)
    (chainLayers (layer domains) (j + 1) (n - (j + 1)))
    [0] [residue]).map Cell.value

private theorem prefixResidue_cast (Q : List Nat) (j : Nat) :
    (prefixResidue Q j : Int) = alternatingSum (Q.take j) % 11 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem prefixResidue_lt (Q : List Nat) (j : Nat) :
    prefixResidue Q j < 11 := by
  have hc := prefixResidue_cast Q j
  have hb := Int.emod_lt_of_pos (alternatingSum (Q.take j)) (by decide : (0 : Int) < 11)
  omega

theorem prefixResidue_zero (Q : List Nat) : prefixResidue Q 0 = 0 := rfl

/-- The only arithmetic adapter: the existing append-charge law yields each
actual coefficient's transition in the eleven-state relation. -/
theorem prefixResidue_step (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    transition j (prefixResidue Q j) (Q.getD j 0) = prefixResidue Q (j + 1) := by
  have hget : Q.getD j 0 = Q[j]'hj := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]
  have htake : Q.take (j + 1) = Q.take j ++ [Q.getD j 0] := by
    rw [List.take_succ_eq_append_getElem hj, hget]
  have hlen : (Q.take j).length = j :=
    List.length_take_of_le (Nat.le_of_lt hj)
  have hadd : alternatingSum (Q.take (j + 1)) =
      alternatingSum (Q.take j) + paritySign j * (Q.getD j 0 : Int) := by
    rw [htake, alternatingSum_append, hlen]
    simp only [alternatingSum, Int.sub_zero]
  have hc := prefixResidue_cast Q j
  have hn := prefixResidue_cast Q (j + 1)
  unfold transition
  by_cases he : j % 2 = 0
  · rw [if_pos he]
    rw [PaperMod11.paritySign_mod, if_pos he] at hadd
    simp only [Int.one_mul] at hadd
    omega
  · rw [if_neg he]
    rw [PaperMod11.paritySign_mod, if_neg he] at hadd
    simp only [Int.neg_one_mul] at hadd
    omega

private theorem actualCell_mem_layer (Q : List Nat) (domains : Nat → List Nat)
    (j : Nat) (hj : j < Q.length) (hv : Q.getD j 0 ∈ domains j) :
    actualCell Q j ∈ layer domains j := by
  unfold layer
  apply List.mem_flatMap.mpr
  refine ⟨prefixResidue Q j, List.mem_range.mpr (prefixResidue_lt Q j), ?_⟩
  apply List.mem_map.mpr
  refine ⟨Q.getD j 0, hv, ?_⟩
  simp only [actualCell, prefixResidue_step Q j hj]

private theorem actual_segment_path (Q : List Nat) (domains : Nat → List Nat)
    (first n : Nat) (hn : first + n ≤ Q.length)
    (hm : ∀ j, j < Q.length → Q.getD j 0 ∈ domains j) :
    RowPath Cell.source Cell.target (chainLayers (layer domains) first n)
      (prefixResidue Q first) (prefixResidue Q (first + n)) := by
  apply actual_chain_path Cell.source Cell.target (layer domains)
    (actualCell Q) (prefixResidue Q) first n
  · intro j hj
    exact actualCell_mem_layer Q domains (first + j) (by omega)
      (hm (first + j) (by omega))
  · intro j hj
    rfl
  · intro j hj
    rfl

theorem concrete_row_end (Q : List Nat) (residue : Nat)
    (hcharge : alternatingSum Q % 11 = (residue : Int)) :
    prefixResidue Q Q.length = residue := by
  unfold prefixResidue
  rw [List.take_length, hcharge]
  rfl

/-- A concrete row with the supplied charge follows the same ordered layers.
The charge may come from a full W20 cycle or from one accepted physical edge. -/
theorem coefficient_path (Q : List Nat) (residue : Nat)
    (hcharge : alternatingSum Q % 11 = (residue : Int))
    (domains : Nat → List Nat)
    (hm : ∀ j, j < Q.length → Q.getD j 0 ∈ domains j) :
    RowPath Cell.source Cell.target (chainLayers (layer domains) 0 Q.length)
      0 residue := by
  have hp := actual_segment_path Q domains 0 Q.length (by omega) hm
  have he := concrete_row_end Q residue hcharge
  simpa only [Nat.zero_add, prefixResidue_zero, he] using hp

/-- Neither inherited boundary pass can reject the supplied concrete row. -/
theorem coefficient_boundaries_survive (Q : List Nat) (residue : Nat)
    (hcharge : alternatingSum Q % 11 = (residue : Int))
    (domains : Nat → List Nat)
    (hm : ∀ j, j < Q.length → Q.getD j 0 ∈ domains j) :
    residue ∈ forward Cell.source Cell.target
      (chainLayers (layer domains) 0 Q.length) [0] ∧
    0 ∈ backward Cell.source Cell.target
      (chainLayers (layer domains) 0 Q.length) [residue] := by
  have hp := coefficient_path Q residue hcharge domains hm
  constructor
  · exact (mem_forward Cell.source Cell.target _ _ _).mpr ⟨0, by simp, hp⟩
  · exact (mem_backward Cell.source Cell.target _ _ _).mpr ⟨residue, by simp, hp⟩

/-- Every coefficient of the supplied concrete row survives the inherited
complete-prefix/complete-suffix support projection. -/
theorem coefficient_value_survives (Q : List Nat) (residue : Nat)
    (hcharge : alternatingSum Q % 11 = (residue : Int))
    (domains : Nat → List Nat)
    (hm : ∀ i, i < Q.length → Q.getD i 0 ∈ domains i)
    (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 ∈ supportedValues Q.length residue domains j := by
  have he := concrete_row_end Q residue hcharge
  have hp : RowPath Cell.source Cell.target (chainLayers (layer domains) 0 j)
      0 (Cell.source (actualCell Q j)) := by
    have hp' := actual_segment_path Q domains 0 j (by omega) hm
    simpa only [Nat.zero_add, prefixResidue_zero, actualCell] using hp'
  have hq : RowPath Cell.source Cell.target
      (chainLayers (layer domains) (j + 1) (Q.length - (j + 1)))
      (Cell.target (actualCell Q j)) residue := by
    have hq' := actual_segment_path Q domains (j + 1) (Q.length - (j + 1))
      (by omega) hm
    have hend : j + 1 + (Q.length - (j + 1)) = Q.length := by omega
    simpa only [hend, he, actualCell] using hq'
  exact retain_supported_value Cell.source Cell.target _ _ _ [0] [residue]
    (actualCell Q j) Cell.value (actualCell_mem_layer Q domains j hj (hm j hj))
    0 residue (by simp) (by simp) hp hq

private theorem accepted_row_length (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    (rows.getD t []).length = width := by
  have hc := h
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hs

private theorem prescribedResidue_cast (width t : Nat) :
    (prescribedResidue width t : Int) = phaseCharge (paritySign width) t % 11 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem accepted_row_charge (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    alternatingSum (rows.getD t []) % 11 = (prescribedResidue width t : Int) := by
  exact (caps_phase_charge width rows h t ht).trans
    (prescribedResidue_cast width t).symm

/-- The actual original W20 row survives both residue-boundary passes. -/
theorem caps_charge_boundaries_survive (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240)
    (domains : Nat → List Nat)
    (hm : ∀ j, j < width → (rows.getD t []).getD j 0 ∈ domains j) :
    prescribedResidue width t ∈
      forward Cell.source Cell.target (chainLayers (layer domains) 0 width) [0] ∧
    0 ∈ backward Cell.source Cell.target
      (chainLayers (layer domains) 0 width) [prescribedResidue width t] := by
  have hl := accepted_row_length width rows h t ht
  have hp := coefficient_boundaries_survive (rows.getD t [])
    (prescribedResidue width t) (accepted_row_charge width rows h t ht) domains
    (fun j hj => hm j (by omega))
  simpa only [hl] using hp

/-- Every actual W20 coefficient survives the ordered eleven-state filter.
No coefficient order, original phase, or shared residue is replaced. -/
theorem caps_coefficient_value_survives (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240)
    (domains : Nat → List Nat)
    (hm : ∀ i, i < width → (rows.getD t []).getD i 0 ∈ domains i)
    (j : Nat) (hj : j < width) :
    (rows.getD t []).getD j 0 ∈
      supportedValues width (prescribedResidue width t) domains j := by
  have hl := accepted_row_length width rows h t ht
  have hp := coefficient_value_survives (rows.getD t [])
    (prescribedResidue width t) (accepted_row_charge width rows h t ht) domains
    (fun i hi => hm i (by omega)) j (by omega)
  simpa only [hl] using hp

#print axioms prefixResidue_lt
#print axioms prefixResidue_step
#print axioms prefixResidue_zero
#print axioms concrete_row_end
#print axioms coefficient_path
#print axioms coefficient_boundaries_survive
#print axioms coefficient_value_survives
#print axioms caps_charge_boundaries_survive
#print axioms caps_coefficient_value_survives

end W20ScalarT240.ChargeSupport
