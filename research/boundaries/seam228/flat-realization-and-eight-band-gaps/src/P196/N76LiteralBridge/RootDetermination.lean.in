import P196.N76LiteralBridge.PackedPhysical

/-! The 64 cells of the initial seam determine the whole bounded-address
valuation. This includes both carry blocks, with no claim on later cells. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem source_step (z : Nat → Nat) (h : FlatRows z)
    (t : Nat) (ht : t < 228) :
    MovingWall.mwedgeOK 10 (N76CycleLift.localEdge t (qCells z t)
      (qCells z (t+1))) = true := by
  have he := flat_rows_first228 z h t ht
  unfold edge228 at he
  simp only [← decoded_word, word64, Nat.mod_mod] at he ⊢
  exact he

theorem same_seams (z y : Nat → Nat) (hz : FlatRows z) (hy : FlatRows y)
    (h0 : qCells z 0 = qCells y 0) (t : Nat) (ht : t < 228) :
    qCells z t = qCells y t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have ht' : t < 228 := by omega
    have he := source_step z hz t ht'
    rw [ih ht'] at he
    exact N76Construction.accepted_successor_unique t (by omega) _ _ _ he
      (source_step y hy t ht')

private theorem same_q (z y : Nat → Nat) (hz : FlatRows z) (hy : FlatRows y)
    (h0 : qCells z 0 = qCells y 0) (t : Nat) (ht : t < 228)
    (j : Nat) (hj : j < 64) : qValue z t j = qValue y t j := by
  have h := congrArg (fun a : List Nat => a[j]?) (same_seams z y hz hy h0 t ht)
  simpa only [qCells, lookup_cell, if_pos hj, Nat.zero_add, Option.some.injEq] using h

theorem same_ports (z y : Nat → Nat) (hz : FlatRows z) (hy : FlatRows y)
    (h0 : qCells z 0 = qCells y 0) (t : Nat) (ht : t < 228)
    (j : Nat) (hj : j ≤ 64) :
    lowValue z t j = lowValue y t j ∧ highValue z t j = highValue y t j := by
  constructor
  · induction j with
    | zero => exact (hz.low_input t ht).trans (hy.low_input t ht).symm
    | succ j ih =>
      have h := ih (by omega)
      have q := same_q z y hz hy h0 t ht j (by omega)
      have a := hz.low_digit t ht j (by omega)
      have b := hy.low_digit t ht j (by omega)
      unfold lowResidual at a b
      omega
  · have hs : ∀ n : Nat, n ≤ 64 → highValue z t (64-n) = highValue y t (64-n) := by
      intro n hn
      induction n with
      | zero => exact (hz.high_input t ht).trans (hy.high_input t ht).symm
      | succ n ih =>
        have h := ih (by omega)
        have hj' : 64 - (n+1) < 64 := by omega
        have q := same_q z y hz hy h0 t ht (64-(n+1)) hj'
        have a := hz.high_digit t ht _ hj'
        have b := hy.high_digit t ht _ hj'
        unfold highResidual at a b
        rw [show 64 - (n+1) + 1 = 64 - n by omega] at a b
        omega
    have h := hs (64-j) (by omega)
    rwa [show 64-(64-j) = j by omega] at h

theorem root_determines_all (z y : Nat → Nat) (hz : FlatRows z) (hy : FlatRows y)
    (h0 : qCells z 0 = qCells y 0) : ∀ i, i < 44232 → z i = y i := by
  intro i hi
  by_cases hq : i < 14592
  · have ht : i / 64 < 228 := by omega
    have a := same_q z y hz hy h0 (i/64) ht (i%64) (by omega)
    unfold qValue qIndex at a
    rw [Nat.mod_eq_of_lt ht, show i/64*64+i%64=i by omega] at a
    exact a
  by_cases hl : i < 29412
  · have a := (same_ports z y hz hy h0 ((i-14592)/65) (by omega)
        ((i-14592)%65) (by omega)).1
    unfold lowValue lowIndex at a
    rwa [show 14592+65*((i-14592)/65)+(i-14592)%65=i by omega] at a
  · have a := (same_ports z y hz hy h0 ((i-29412)/65) (by omega)
        ((i-29412)%65) (by omega)).2
    unfold highValue highIndex at a
    rwa [show 29412+65*((i-29412)/65)+(i-29412)%65=i by omega] at a

/-- The explicit encoding is the unique addressed solution even among
solutions constrained only to agree at the initial 64-cell word. -/
theorem encoded_unique (Q : Nat → List Nat) (w : Width64 Q) (h : First228 Q) :
    FlatRows (encode Q) ∧ Reads (encode Q) Q ∧
      ∀ z, FlatRows z → qCells z 0 = Q 0 → ∀ i, i < 44232 → z i = encode Q i := by
  have he := encode_flat Q w h
  refine ⟨he, encode_reads Q w, ?_⟩
  intro z hz h0
  apply root_determines_all z _ hz he
  rw [read_word _ w]
  exact h0

#print axioms same_seams
#print axioms same_ports
#print axioms root_determines_all
#print axioms encoded_unique
end N76LiteralBridge.FlatComplete
