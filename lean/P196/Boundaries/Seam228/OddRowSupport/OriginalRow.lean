import P196.Boundaries.Seam228.OddRowSupport.Paths

namespace N228OddRowSupport
open N228OddCellJoin
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Encode the actual low/high carry pair without projecting either bit. -/
def stateCode (low high : Nat) : Nat := low+2*high
def leftState (r : List Nat) : Nat := stateCode (r.getD 1 0) (r.getD 6 0)
def rightState (r : List Nat) : Nat := stateCode (r.getD 3 0) (r.getD 4 0)

theorem stateCode_injective (l h l' h' : Nat)
    (hl : l<2) :
    (hh : h<2) →
    (hl' : l'<2) →
    (hh' : h'<2) →
    (stateCode l h=stateCode l' h' ↔ l=l' ∧ h=h') := fun _hh hl' _hh' => by
  unfold stateCode
  omega

theorem joined_state_bounds : joinedRows.all (fun r =>
    decide (leftState r<4 ∧ rightState r<4)) = true := by decide +kernel

def rowAt (q L H d e z : Nat → Nat) (j : Nat) : List Nat :=
  [q j,L j,d j,L (j+1),H (j+1),e j,H j,z j]

/-- All eight current masks are retained, including source, both digits,
target, both low carries, and both high carries. -/
def maskedRows (allowed : Nat → Nat → Bool) : List (List Nat) :=
  joinedRows.filter fun r => (List.range 8).all fun k => allowed k (r.getD k 0)

def OriginalCell (q L H d e z : Nat → Nat) (j : Nat) : Prop :=
  [q j,L j,d j,L (j+1)]∈normalizationRows ∧
  [q j,H (j+1),e j,H j]∈normalizationRows ∧
  [d j,e j,z j]∈sumRows

theorem rowAt_joined (q L H d e z : Nat → Nat) (j : Nat)
    (h : OriginalCell q L H d e z j) : rowAt q L H d e z j∈joinedRows :=
  (joined_iff_original _ _ _ _ _ _ _ _).mpr h

theorem rowAt_masked (q L H d e z : Nat → Nat) (j : Nat)
    (allowed : Nat → Nat → Bool) (h : OriginalCell q L H d e z j)
    (hm : ∀ k, k<8 → allowed k ((rowAt q L H d e z j).getD k 0)=true) :
    rowAt q L H d e z j∈maskedRows allowed := by
  apply List.mem_filter.mpr
  refine ⟨rowAt_joined q L H d e z j h,?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  exact hm k (List.mem_range.mp hk)

/-- The complete original low/high/sum strip gives one consistent path.
Both physical boundary states remain explicit in the conclusion. -/
theorem original_strip_path (q L H d e z : Nat → Nat)
    (allowed : Nat → Nat → Nat → Bool) (first n : Nat)
    (hc : ∀ j, j<n → OriginalCell q L H d e z (first+j))
    (hm : ∀ j, j<n → ∀ k, k<8 →
      allowed (first+j) k ((rowAt q L H d e z (first+j)).getD k 0)=true) :
    RowPath leftState rightState
      (chainLayers (fun j => maskedRows (allowed j)) first n)
      (stateCode (L first) (H first)) (stateCode (L (first+n)) (H (first+n))) := by
  apply actual_chain_path leftState rightState
    (fun j => maskedRows (allowed j)) (rowAt q L H d e z)
    (fun j => stateCode (L j) (H j)) first n
  · intro j hj
    exact rowAt_masked q L H d e z (first+j) (allowed (first+j))
      (hc j hj) (hm j hj)
  · intro j hj
    rfl
  · intro j hj
    rfl

/-- A genuine original strip cannot be rejected by the forward boundary
test, with its actual left boundary included in the supplied state mask. -/
theorem original_boundary_survives (q L H d e z : Nat → Nat)
    (allowed : Nat → Nat → Nat → Bool) (n : Nat) (starts : List Nat)
    (hs : stateCode (L 0) (H 0)∈starts)
    (hc : ∀ j, j<n → OriginalCell q L H d e z j)
    (hm : ∀ j, j<n → ∀ k, k<8 →
      allowed j k ((rowAt q L H d e z j).getD k 0)=true) :
    stateCode (L n) (H n)∈forward leftState rightState
      (chainLayers (fun j => maskedRows (allowed j)) 0 n) starts := by
  apply (mem_forward leftState rightState _ _ _).mpr
  refine ⟨stateCode (L 0) (H 0),hs,?_⟩
  simpa only [Nat.zero_add] using original_strip_path q L H d e z allowed 0 n
    (by simpa only [Nat.zero_add] using hc) (by simpa only [Nat.zero_add] using hm)

/-- Projecting supported rows preserves each of the eight actual values.
The prefix and suffix use the same two-component carry state of this cell. -/
theorem original_value_survives (q L H d e z : Nat → Nat)
    (allowed : Nat → Nat → Nat → Bool) (n j : Nat) (hj : j<n) (k : Fin 8)
    (starts ends : List Nat)
    (hs : stateCode (L 0) (H 0)∈starts) (ht : stateCode (L n) (H n)∈ends)
    (hc : ∀ i, i<n → OriginalCell q L H d e z i)
    (hm : ∀ i, i<n → ∀ a, a<8 →
      allowed i a ((rowAt q L H d e z i).getD a 0)=true) :
    (rowAt q L H d e z j).getD k.val 0 ∈
      (supportedRows leftState rightState
        (chainLayers (fun i => maskedRows (allowed i)) 0 j)
        (maskedRows (allowed j))
        (chainLayers (fun i => maskedRows (allowed i)) (j+1) (n-(j+1)))
        starts ends).map (fun r => r.getD k.val 0) := by
  have hp : RowPath leftState rightState
      (chainLayers (fun i => maskedRows (allowed i)) 0 j)
      (stateCode (L 0) (H 0)) (leftState (rowAt q L H d e z j)) := by
    have h := original_strip_path q L H d e z allowed 0 j
      (fun i hi => by simpa only [Nat.zero_add] using hc i (by omega))
      (fun i hi => by simpa only [Nat.zero_add] using hm i (by omega))
    simpa only [Nat.zero_add] using h
  have hq : RowPath leftState rightState
      (chainLayers (fun i => maskedRows (allowed i)) (j+1) (n-(j+1)))
      (rightState (rowAt q L H d e z j)) (stateCode (L n) (H n)) := by
    have h := original_strip_path q L H d e z allowed (j+1) (n-(j+1))
      (fun i hi => hc (j+1+i) (by omega))
      (fun i hi => hm (j+1+i) (by omega))
    have he : j+1+(n-(j+1))=n := by omega
    simpa only [he] using h
  exact retain_supported_value leftState rightState _ _ _ starts ends
    (rowAt q L H d e z j) (fun r => r.getD k.val 0)
    (rowAt_masked q L H d e z j (allowed j) (hc j hj) (hm j hj))
    (stateCode (L 0) (H 0)) (stateCode (L n) (H n)) hs ht hp hq

#print axioms stateCode_injective
#print axioms joined_state_bounds
#print axioms original_strip_path
#print axioms original_boundary_survives
#print axioms original_value_survives
end N228OddRowSupport
