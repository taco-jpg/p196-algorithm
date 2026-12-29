import P196.N76LiteralBridge.AddressedRealization

/-! The entire frozen address space is a deterministic function of the
physical seams. The two carry blocks use opposite column orders. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Width64 (Q : Nat → List Nat) := ∀ t : Nat, (Q (t%228)).length = 64

def Reads (z : Nat → Nat) (Q : Nat → List Nat) :=
  ∀ t : Nat, word64 (decode z) t = Q (t%228)

/-- Only the first 44,232 cells are constrained. Outside that block choose zero. -/
def encode (Q : Nat → List Nat) (i : Nat) : Nat :=
  if i < 14592 then
    (Q (i/64)).getD (i%64) 0
  else if i < 29412 then
    let t := (i-14592)/65
    (Low (tableFrame (t%76)) (Q t)).getD ((i-14592)%65) 0
  else if i < 44232 then
    let t := (i-29412)/65
    (High (tableFrame (t%76)) (Q t)).reverse.getD ((i-29412)%65) 0
  else 0

private theorem extract (A : List Nat) (v : Nat → Nat) (n : Nat)
    (len : A.length = n) (h : ∀ j, j < n → v j = A.getD j 0) :
    cells v 0 n = A := by
  apply List.ext_getElem?
  intro i
  rw [lookup_cell, Nat.zero_add]
  split
  next hi =>
    rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < A.length by omega)]
    rfl
  next hi => rw [List.getElem?_eq_none (by omega)]

theorem read_word (Q : Nat → List Nat) (w : Width64 Q) (t : Nat) :
    qCells (encode Q) t = Q (t % 228) := by
  apply extract _ _ _ (w t)
  intro j hj
  unfold qValue encode
  rw [if_pos (qIndex_in_seam_block t j hj)]
  have hdiv : qIndex t j / 64 = t % 228 := by unfold qIndex; omega
  have hmod : qIndex t j % 64 = j := by unfold qIndex; omega
  rw [hdiv, hmod]

theorem read_low (Q : Nat → List Nat) (w : Width64 Q) (t : Nat) (ht : t < 228) :
    lowCarries (encode Q) t = Low (tableFrame (t%76)) (Q (t%228)) := by
  have len := w t
  apply extract _ _ _ (by rw [Low, trace_length, len])
  intro j hj
  obtain ⟨a, b, _, _⟩ := carry_address_bounds t j ht (by omega)
  have hdiv : (lowIndex t j - 14592) / 65 = t := by unfold lowIndex; omega
  have hmod : (lowIndex t j - 14592) % 65 = j := by unfold lowIndex; omega
  simp only [lowValue, encode, if_neg (Nat.not_lt.mpr a), if_pos b, hdiv, hmod,
    Nat.mod_eq_of_lt ht]

theorem read_high (Q : Nat → List Nat) (w : Width64 Q) (t : Nat) (ht : t < 228) :
    highCarries (encode Q) t = High (tableFrame (t%76)) (Q (t%228)) := by
  have len := w t
  unfold highCarries
  rw [backward_cells, ← List.reverse_inj, List.reverse_reverse]
  apply extract _ _ _ (by rw [List.length_reverse, High, trace_length, List.length_reverse, len])
  intro j hj
  obtain ⟨_, _, a, b⟩ := carry_address_bounds t j ht (by omega)
  have hg : ¬highIndex t j < 14592 := by omega
  have hdiv : (highIndex t j - 29412) / 65 = t := by unfold highIndex; omega
  have hmod : (highIndex t j - 29412) % 65 = j := by unfold highIndex; omega
  simp only [highValue, encode, if_neg hg, if_neg (Nat.not_lt.mpr a), if_pos b,
    hdiv, hmod, Nat.mod_eq_of_lt ht]

theorem encode_reads (Q : Nat → List Nat) (w : Width64 Q) : Reads (encode Q) Q := by
  intro t
  rw [decoded_word, read_word _ w]

theorem encode_flat (Q : Nat → List Nat) (w : Width64 Q) (h : First228 Q) :
    FlatRows (encode Q) := by
  apply aligned_flat
  intro t ht
  unfold Aligned
  rw [read_word _ w, read_word _ w, read_low _ w t ht, read_high _ w t ht]
  obtain ⟨p, l, r⟩ := frame_parameters (t%76) (Nat.mod_lt _ (by decide))
  exact accept_realized _ _ _ p l r ((literal_first228_iff_original Q).mpr h t ht)

theorem decoded_physical (Q : Nat → List Nat) (z : Nat → Nat) (h : FlatRows z)
    (hr : Reads z Q) : First228 Q ∧ Width64 Q := by
  constructor
  · intro t ht
    have he := flat_rows_first228 z h t ht
    unfold edge228 at *
    rw [hr, hr, Nat.mod_mod, Nat.mod_mod] at he
    exact he
  · intro t
    rw [← hr t]
    exact word64_length _ (by rw [decode_length]; decide) t

theorem flat_iff_original (Q : Nat → List Nat) :
    First228 Q ∧ Width64 Q ↔ ∃ z, FlatRows z ∧ Reads z Q := by
  constructor
  · rintro ⟨h, w⟩
    exact ⟨encode Q, encode_flat Q w h, encode_reads Q w⟩
  · rintro ⟨z, h, hr⟩
    exact decoded_physical Q z h hr

#print axioms read_word
#print axioms read_low
#print axioms read_high
#print axioms encode_reads
#print axioms encode_flat
#print axioms decoded_physical
#print axioms flat_iff_original
end N76LiteralBridge.FlatComplete
