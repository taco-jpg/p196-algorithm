import P196.N76LiteralBridge.IntegerRows

/-! A finite-vector word interface for the frozen width64/period228 region.
Only the original leading q block is decoded. The complete vector may also
contain carries and auxiliary variables. All row hypotheses below concern
these same decoded words; no Python, array, solver or search semantics are
asserted. The owned assignment literal is retained in its original order. -/
namespace N76LiteralBridge.FrozenVector

open N76LiteralBridge.IntegerRows

set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The exact q-column formula from the frozen integer formulation. -/
def qIndex (t j : Nat) : Nat := (t % 228) * 64 + j

/-- A complete, finite word slice in original column order. -/
def word64 (v : List Nat) (t : Nat) : List Nat :=
  (v.drop ((t % 228) * 64)).take 64

/-- The eight owned root-column assignments, without dropping the six
constraints that are additional to the leading pair17,4. -/
def ownedAssignments : List (Nat × Nat) :=
  [(62,1),(0,17),(61,5),(59,5),(58,10),(57,14),(56,9),(1,4)]

def Owned174 (v : List Nat) : Prop :=
  ∀ p ∈ ownedAssignments, v[p.1]? = some p.2

/-- The first228 words occupy the first14592 cells. The remaining cells
are unrestricted by this word interface. LinearRows retains its complete
carry witnesses, affine pads, both gates and both border equalities. -/
def VectorRows228 (v : List Nat) : Prop :=
  14592 ≤ v.length ∧
  ∀ t, t < 228 →
    LinearRows (tableFrame (t % 76)) (word64 v t) (word64 v (t + 1))

private theorem word64_mod (v : List Nat) (t : Nat) :
    word64 v (t % 228) = word64 v t := by
  have ht : t % 228 < 228 := Nat.mod_lt t (by decide)
  unfold word64
  rw [Nat.mod_eq_of_lt ht]

/-- Every requested column is the exact original q address. Optional
lookup keeps invalid indices visible instead of introducing a default. -/
theorem word64_slot (v : List Nat) (t j : Nat) (hj : j < 64) :
    (word64 v t)[j]? = v[qIndex t j]? := by
  unfold word64 qIndex
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem qIndex_in_seam_block (t j : Nat) (hj : j < 64) :
    qIndex t j < 14592 := by
  have ht : t % 228 < 228 := Nat.mod_lt _ (by decide)
  unfold qIndex
  omega

/-- The supplied finite vector contains every full width64 word. -/
theorem word64_length (v : List Nat) (hv : 14592 ≤ v.length) (t : Nat) :
    (word64 v t).length = 64 := by
  have ht : t % 228 < 228 := Nat.mod_lt _ (by decide)
  simp only [word64, List.length_take, List.length_drop]
  omega

/-- The three lap roots use separate q blocks at offsets0,4864,9728.
No equality between the three words is introduced. -/
theorem qIndex_lap (k : Fin 3) (j : Nat) :
    qIndex (76 * k.val) j = 4864 * k.val + j := by
  have hk : 76 * k.val < 228 := by
    have h := k.isLt
    omega
  simp only [qIndex, Nat.mod_eq_of_lt hk]
  omega

theorem vector_rows_integer_rows (v : List Nat) (h : VectorRows228 v) :
    IntegerRows228 (word64 v) := by
  intro t ht
  simpa only [word64_mod] using h.2 t ht

/-- The final row retains the actual phase75 edge into the same root word. -/
theorem vector_rows_last_edge (v : List Nat) (h : VectorRows228 v) :
    LinearRows (tableFrame 75) (word64 v 227) (word64 v 0) := by
  exact h.2 227 (by decide)

private theorem root_prefix_of_two_slots (v : List Nat)
    (h0 : v[0]? = some 17) (h1 : v[1]? = some 4) :
    ∃ T : List Nat, word64 v 0 = [17,4] ++ T := by
  cases v with
  | nil => simp at h0
  | cons a v =>
    cases v with
    | nil => simp at h1
    | cons b v =>
      have ha : a = 17 := by
        simpa only [List.getElem?_cons_zero, Option.some.injEq] using h0
      have hb : b = 4 := by
        simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] using h1
      subst a
      subst b
      exact ⟨v.take 62, rfl⟩

/-- The original eight assignments imply the leading pair on that same
decoded root, with its actual62-cell finite tail. -/
theorem owned_root_prefix (v : List Nat) (hv : 14592 ≤ v.length)
    (hown : Owned174 v) :
    ∃ T : List Nat, T.length = 62 ∧ word64 v 0 = [17,4] ++ T := by
  have h0 : v[0]? = some 17 :=
    hown (0,17) (by simp [ownedAssignments])
  have h1 : v[1]? = some 4 :=
    hown (1,4) (by simp [ownedAssignments])
  obtain ⟨T, hT⟩ := root_prefix_of_two_slots v h0 h1
  have hl := word64_length v hv 0
  rw [hT] at hl
  have ht : T.length = 62 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  exact ⟨T, ht, hT⟩

/-- Shared mathematical rows and the exact owned assignments give the
original First228 predicate and prefix on one and the same word function.
This is a conditional interface, not an existence or search result. -/
theorem owned_vector_first228_prefix (v : List Nat)
    (hrows : VectorRows228 v) (hown : Owned174 v) :
    N228Construction.First228 (word64 v) ∧
      ∃ T : List Nat, T.length = 62 ∧ word64 v 0 = [17,4] ++ T := by
  exact ⟨integer_rows228_original (word64 v)
      (vector_rows_integer_rows v hrows),
    owned_root_prefix v hrows.1 hown⟩

#print axioms word64_slot
#print axioms qIndex_in_seam_block
#print axioms word64_length
#print axioms qIndex_lap
#print axioms vector_rows_integer_rows
#print axioms vector_rows_last_edge
#print axioms owned_root_prefix
#print axioms owned_vector_first228_prefix

end N76LiteralBridge.FrozenVector
