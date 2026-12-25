import P196.N76LiteralBridge.FrozenVector

/-! Addressed rows for the frozen width64, period228 integer formulation.
The valuation is total on natural addresses; only addresses below44232 are
used. It is not a domain-mask array. The q, low-carry and high-carry blocks
are addressed independently. No LinearRows or VectorRows228 premise is used.
This is a mathematical valuation adapter, not Python/NumPy/CSP semantics. -/
namespace N76LiteralBridge.FlatValuation

open N76LiteralBridge.IntegerRows
open N76LiteralBridge.FrozenVector

set_option Elab.async false
set_option maxHeartbeats 8000000

abbrev LiteralFrame := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame

def lowIndex (t j : Nat) : Nat := 14592 + 65 * t + j
def highIndex (t j : Nat) : Nat := 29412 + 65 * t + j

def qValue (z : Nat → Nat) (t j : Nat) : Nat := z (qIndex t j)
def lowValue (z : Nat → Nat) (t j : Nat) : Nat := z (lowIndex t j)
def highValue (z : Nat → Nat) (t j : Nat) : Nat := z (highIndex t j)

/-- An exact finite slice, with no default lookup and no truncated zip. -/
def cells {α : Type} (f : Nat → α) (s : Nat) : Nat → List α
  | 0 => []
  | n + 1 => f s :: cells f (s + 1) n

/-- The same indexed values in descending order. -/
def backCells {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => f n :: backCells f n

def decode (z : Nat → Nat) : List Nat := cells z 0 44232
def qCells (z : Nat → Nat) (t : Nat) : List Nat := cells (qValue z t) 0 64
def lowCarries (z : Nat → Nat) (t : Nat) : List Nat := cells (lowValue z t) 0 65
def highCarries (z : Nat → Nat) (t : Nat) : List Nat := backCells (highValue z t) 65

def lowResidual (z : Nat → Nat) (t j : Nat) : Int :=
  (qValue z t j : Int) + (lowValue z t j : Int) -
    10 * (lowValue z t (j + 1) : Int)

def highResidual (z : Nat → Nat) (t j : Nat) : Int :=
  (qValue z t j : Int) + (highValue z t (j + 1) : Int) -
    10 * (highValue z t j : Int)

/-- The original dl plus lowHead affine columns, controlled by l(t,64). -/
def lowColumns (z : Nat → Nat) (t : Nat) : List Int :=
  let f := tableFrame (t % 76)
  cells (lowResidual z t) 0 64 ++
    linearPadding f.lowHead0 f.lowHead1 (lowValue z t 64)

/-- The original highLeft, dh, highRight columns in output order.
highLeft uses h(t,0); highRight uses l(t,64), as in the original rows. -/
def highColumns (z : Nat → Nat) (t : Nat) : List Int :=
  let f := tableFrame (t % 76)
  linearPadding f.highLeft0 f.highLeft1 (highValue z t 0) ++
    (cells (highResidual z t) 0 64 ++
      linearPadding f.highRight0 f.highRight1 (lowValue z t 64))

/-- Both literal borders and all64 addressed cells of the same next word. -/
def targetColumns (z : Nat → Nat) (t : Nat) : List Int :=
  let f := tableFrame (t % 76)
  castWord f.targetLeft ++
    (cells (fun j => (qValue z (t + 1) j : Int)) 0 64 ++
      castWord f.targetRight)

/-- One scalar equality per complete aligned output column. Any length
mismatch fails; a shortened zip cannot discharge this predicate. -/
def SumRows : List Int → List Int → List Int → Prop
  | [], [], [] => True
  | a :: A, b :: B, c :: C => a + b = c ∧ SumRows A B C
  | _, _, _ => False

/-- The independently addressed bounds and equations of the44232-cell
natural valuation. Exit conditions retain the original lower/upper bounds.
The output rows use addressed residuals, affine pads and the full next word. -/
structure FlatRows (z : Nat → Nat) : Prop where
  q_bound : ∀ t, t < 228 → ∀ j, j < 64 → qValue z t j ≤ 18
  low_bit : ∀ t, t < 228 → ∀ j, j ≤ 64 → lowValue z t j ≤ 1
  high_bit : ∀ t, t < 228 → ∀ j, j ≤ 64 → highValue z t j ≤ 1
  low_input : ∀ t, t < 228 → lowValue z t 0 = (tableFrame (t % 76)).lowIn
  high_input : ∀ t, t < 228 → highValue z t 64 = (tableFrame (t % 76)).highIn
  prefix_zero : ∀ t, t < 228 → (tableFrame (t % 76)).prefix0 = false →
    1 ≤ highValue z t 0
  prefix_one : ∀ t, t < 228 → (tableFrame (t % 76)).prefix1 = false →
    highValue z t 0 ≤ 0
  suffix_zero : ∀ t, t < 228 → (tableFrame (t % 76)).suffix0 = false →
    1 ≤ lowValue z t 64
  suffix_one : ∀ t, t < 228 → (tableFrame (t % 76)).suffix1 = false →
    lowValue z t 64 ≤ 0
  low_digit : ∀ t, t < 228 → ∀ j, j < 64 →
    0 ≤ lowResidual z t j ∧ lowResidual z t j ≤ 9
  high_digit : ∀ t, t < 228 → ∀ j, j < 64 →
    0 ≤ highResidual z t j ∧ highResidual z t j ≤ 9
  full_output : ∀ t, t < 228 →
    SumRows (lowColumns z t) (highColumns z t) (targetColumns z t)

/-- The exact eight ordered constraints act on values, not domain masks. -/
def FlatOwned174 (z : Nat → Nat) : Prop :=
  ∀ p ∈ ownedAssignments, z p.1 = p.2

private theorem cells_length {α : Type} (f : Nat → α) (s n : Nat) :
    (cells f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [cells, List.length_cons, ih]

private theorem cells_snoc {α : Type} (f : Nat → α) (s n : Nat) :
    cells f s (n + 1) = cells f s n ++ [f (s + n)] := by
  induction n generalizing s with
  | zero => simp [cells]
  | succ n ih =>
      change f s :: cells f (s + 1) (n + 1) =
        (f s :: cells f (s + 1) n) ++ [f (s + (n + 1))]
      have hs : (s + 1) + n = s + (n + 1) := by omega
      simpa only [hs] using congrArg (List.cons (f s)) (ih (s + 1))

private theorem cells_reverse {α : Type} (f : Nat → α) (n : Nat) :
    (cells f 0 n).reverse = backCells f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [cells_snoc, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        Nat.zero_add, ih, backCells, List.singleton_append]

private theorem cells_map {α β : Type} (f : Nat → α) (g : α → β) (s n : Nat) :
    (cells f s n).map g = cells (fun j => g (f j)) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [cells, List.map_cons, ih]

private theorem cells_shift {α : Type} (f : Nat → α) (a s n : Nat) :
    cells (fun j => f (a + j)) s n = cells f (a + s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [cells, ih, Nat.add_assoc]

private theorem take_cells {α : Type} (f : Nat → α) (s n k : Nat)
    (hk : k ≤ n) : (cells f s n).take k = cells f s k := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          change f s :: (cells f (s + 1) n).take k =
            f s :: cells f (s + 1) k
          exact congrArg (List.cons (f s)) (ih (s + 1) n (by omega))

private theorem drop_cells {α : Type} (f : Nat → α) (s n k : Nat)
    (hk : k ≤ n) :
    (cells f s n).drop k = cells f (s + k) (n - k) := by
  induction k generalizing s n with
  | zero => simp only [List.drop_zero, Nat.add_zero, Nat.sub_zero]
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          have hn : n + 1 - (k + 1) = n - k := by omega
          rw [hn]
          change (cells f (s + 1) n).drop k =
            cells f (s + (k + 1)) (n - k)
          have hs : (s + 1) + k = s + (k + 1) := by omega
          simpa only [hs] using ih (s + 1) n (by omega)

private theorem cells_slot {α : Type} (f : Nat → α) (s n j : Nat)
    (hj : j < n) : (cells f s n)[j]? = some (f (s + j)) := by
  induction j generalizing s n with
  | zero =>
      cases n with
      | zero => omega
      | succ n => rfl
  | succ j ih =>
      cases n with
      | zero => omega
      | succ n =>
          change (cells f (s + 1) n)[j]? = some (f (s + (j + 1)))
          have hs : (s + 1) + j = s + (j + 1) := by omega
          simpa only [hs] using ih (s + 1) n (by omega)

private theorem cells_forall {α : Type} (f : Nat → α) (s n : Nat)
    (P : α → Prop) (h : ∀ j, s ≤ j → j < s + n → P (f j)) :
    ∀ a ∈ cells f s n, P a := by
  induction n generalizing s with
  | zero =>
      intro a ha
      simp only [cells, List.not_mem_nil] at ha
  | succ n ih =>
      intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        exact h s (by omega) (by omega)
      · exact ih (s + 1) (fun j hj0 hj1 => h j (by omega) (by omega)) a ha

private theorem cells_last {α : Type} (f : Nat → α) (s n : Nat) (d : α) :
    (cells f s (n + 1)).getLastD d = f (s + n) := by
  rw [cells_snoc, List.getLastD_concat]

private theorem backCells_last {α : Type} (f : Nat → α) (n : Nat) (d : α) :
    (backCells f (n + 1)).getLastD d = f 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
      change (f (n + 1) :: backCells f (n + 1)).getLastD d = f 0
      rw [List.getLastD_cons]
      exact ih (f (n + 1))

private theorem forward_carry_rows (q c : Nat → Nat) (s n : Nat)
    (h : ∀ j, s ≤ j → j < s + n →
      0 ≤ (q j : Int) + (c j : Int) - 10 * (c (j + 1) : Int) ∧
      (q j : Int) + (c j : Int) - 10 * (c (j + 1) : Int) ≤ 9) :
    CarryRows (cells q s n) (cells c s (n + 1)) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
      obtain ⟨h0, h9⟩ := h s (by omega) (by omega)
      exact ⟨h0, h9,
        ih (s + 1) (fun j hj0 hj1 => h j (by omega) (by omega))⟩

private theorem backward_carry_rows (q c : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n →
      0 ≤ (q j : Int) + (c (j + 1) : Int) - 10 * (c j : Int) ∧
      (q j : Int) + (c (j + 1) : Int) - 10 * (c j : Int) ≤ 9) :
    CarryRows (backCells q n) (backCells c (n + 1)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      obtain ⟨h0, h9⟩ := h n (by omega)
      exact ⟨h0, h9, ih (fun j hj => h j (by omega))⟩

private theorem forward_residuals (q c : Nat → Nat) (s n : Nat) :
    residuals (cells q s n) (cells c s (n + 1)) =
      cells (fun j => (q j : Int) + (c j : Int) -
        10 * (c (j + 1) : Int)) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      exact congrArg (List.cons ((q s : Int) + (c s : Int) -
        10 * (c (s + 1) : Int))) (ih (s + 1))

private theorem backward_residuals (q c : Nat → Nat) (n : Nat) :
    residuals (backCells q n) (backCells c (n + 1)) =
      backCells (fun j => (q j : Int) + (c (j + 1) : Int) -
        10 * (c j : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg (List.cons ((q n : Int) + (c (n + 1) : Int) -
        10 * (c n : Int))) ih

private theorem sum_rows_sound (A B C : List Int) (h : SumRows A B C) :
    List.zipWith (· + ·) A B = C := by
  induction A generalizing B C with
  | nil =>
      cases B <;> cases C <;> simp_all [SumRows]
  | cons a A ih =>
      cases B with
      | nil => cases C <;> simp_all [SumRows]
      | cons b B =>
          cases C with
          | nil => simp [SumRows] at h
          | cons c C =>
              obtain ⟨hab, ht⟩ := h
              change (a + b) :: List.zipWith (· + ·) A B = c :: C
              rw [hab, ih B C ht]

private theorem padding_length (A B : List Nat) (c : Nat)
    (h : A.length = B.length) : (linearPadding A B c).length = A.length := by
  induction A generalizing B with
  | nil =>
      cases B with
      | nil => rfl
      | cons b B => simp at h
  | cons a A ih =>
      cases B with
      | nil => simp at h
      | cons b B =>
          have ht : A.length = B.length := by simpa using h
          simpa only [linearPadding, List.zipWith_cons_cons, List.length_cons]
            using congrArg Nat.succ (ih B ht)

def FrameShape (f : LiteralFrame) : Prop :=
  f.lowHead0.length = 1 ∧ f.lowHead1.length = 1 ∧
  f.highLeft0.length = f.highLeft1.length ∧
  f.highRight0.length = f.highRight1.length ∧
  f.highLeft0.length + f.highRight0.length = 1 ∧
  f.targetLeft.length + f.targetRight.length = 1

private theorem table_shape (t : Nat) (ht : t < 76) : FrameShape (tableFrame t) := by
  have h : ∀ i : Fin 76, FrameShape (tableFrame i.val) := by
    unfold FrameShape
    decide
  exact h ⟨t, ht⟩

/-- Exactly65 equations include both borders and the complete64-cell target. -/
theorem flat_output_width (z : Nat → Nat) (t : Nat) :
    (lowColumns z t).length = 65 ∧
    (highColumns z t).length = 65 ∧
    (targetColumns z t).length = 65 := by
  obtain ⟨hl0, hl1, hhl, hhr, hh, ht⟩ :=
    table_shape (t % 76) (Nat.mod_lt _ (by decide))
  have hl : (tableFrame (t % 76)).lowHead0.length =
      (tableFrame (t % 76)).lowHead1.length := hl0.trans hl1.symm
  have hlow := padding_length (tableFrame (t % 76)).lowHead0
    (tableFrame (t % 76)).lowHead1 (lowValue z t 64) hl
  have hleft := padding_length (tableFrame (t % 76)).highLeft0
    (tableFrame (t % 76)).highLeft1 (highValue z t 0) hhl
  have hright := padding_length (tableFrame (t % 76)).highRight0
    (tableFrame (t % 76)).highRight1 (lowValue z t 64) hhr
  simp only [lowColumns, highColumns, targetColumns, List.length_append,
    cells_length, hlow, hleft, hright, castWord, List.length_map]
  omega

/-- Every addressed carry lies in its original disjoint44232-cell block. -/
theorem carry_address_bounds (t j : Nat) (ht : t < 228) (hj : j ≤ 64) :
    14592 ≤ lowIndex t j ∧ lowIndex t j < 29412 ∧
    29412 ≤ highIndex t j ∧ highIndex t j < 44232 := by
  unfold lowIndex highIndex
  omega

theorem decode_length (z : Nat → Nat) : (decode z).length = 44232 :=
  cells_length z 0 44232

/-- The decoded word uses precisely the original q address, without an
independent or existentially chosen word sequence. -/
theorem decoded_word (z : Nat → Nat) (t : Nat) :
    word64 (decode z) t = qCells z t := by
  have hm : t % 228 < 228 := Nat.mod_lt _ (by decide)
  have hstart : (t % 228) * 64 ≤ 44232 := by omega
  have hsize : 64 ≤ 44232 - (t % 228) * 64 := by omega
  have hq : qCells z t = cells z ((t % 228) * 64) 64 := by
    unfold qCells qValue qIndex
    simpa only [Nat.add_zero] using cells_shift z ((t % 228) * 64) 0 64
  rw [hq]
  unfold word64 decode
  rw [drop_cells z 0 44232 ((t % 228) * 64) hstart]
  simpa only [Nat.zero_add] using
    take_cells z ((t % 228) * 64) (44232 - (t % 228) * 64) 64 hsize

private theorem addressed_linear_row (z : Nat → Nat) (h : FlatRows z)
    (t : Nat) (ht : t < 228) :
    LinearRows (tableFrame (t % 76)) (qCells z t) (qCells z (t + 1)) := by
  have hb : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.bounded
      (qCells z t) :=
    cells_forall (qValue z t) 0 64 (fun a => a ≤ 18)
      (fun j _ hj => h.q_bound t ht j (by omega))
  have hl : CarryRows (qCells z t) (lowCarries z t) :=
    forward_carry_rows (qValue z t) (lowValue z t) 0 64
      (fun j _ hj => h.low_digit t ht j (by omega))
  have hh : CarryRows (qCells z t).reverse (highCarries z t) := by
    unfold qCells highCarries
    rw [cells_reverse]
    exact backward_carry_rows (qValue z t) (highValue z t) 64
      (fun j hj => h.high_digit t ht j hj)
  have hlb : ∀ a ∈ lowCarries z t, a ≤ 1 :=
    cells_forall (lowValue z t) 0 65 (fun a => a ≤ 1)
      (fun j _ hj => h.low_bit t ht j (by omega))
  have hhb : ∀ a ∈ highCarries z t, a ≤ 1 := by
    intro a ha
    have he : highCarries z t = (cells (highValue z t) 0 65).reverse :=
      (cells_reverse (highValue z t) 65).symm
    rw [he] at ha
    exact cells_forall (highValue z t) 0 65 (fun a => a ≤ 1)
      (fun j _ hj => h.high_bit t ht j (by omega))
      a (List.mem_reverse.mp ha)
  have elo : (lowCarries z t).getLastD 0 = lowValue z t 64 :=
    cells_last (lowValue z t) 0 64 0
  have ehi : (highCarries z t).getLastD 0 = highValue z t 0 :=
    backCells_last (highValue z t) 64 0
  have lr : residuals (qCells z t) (lowCarries z t) =
      cells (lowResidual z t) 0 64 :=
    forward_residuals (qValue z t) (lowValue z t) 0 64
  have hr : (residuals (qCells z t).reverse (highCarries z t)).reverse =
      cells (highResidual z t) 0 64 := by
    unfold qCells highCarries
    rw [cells_reverse, backward_residuals, ← cells_reverse, List.reverse_reverse]
    rfl
  refine ⟨hb, lowCarries z t, highCarries z t,
    h.low_input t ht, h.high_input t ht, hl, hh, hlb, hhb, ?_, ?_, ?_⟩
  · rw [ehi]
    constructor
    · intro hp
      have h0 := h.prefix_zero t ht hp
      have h1 := h.high_bit t ht 0 (by decide)
      omega
    · intro hp
      have h0 := h.prefix_one t ht hp
      omega
  · rw [elo]
    constructor
    · intro hs
      have h0 := h.suffix_zero t ht hs
      have h1 := h.low_bit t ht 64 (by decide)
      omega
    · intro hs
      have h0 := h.suffix_one t ht hs
      omega
  · unfold linearWindow
    rw [lr, hr, elo, ehi]
    have hout := sum_rows_sound _ _ _ (h.full_output t ht)
    have htarget : targetColumns z t =
        castWord ((tableFrame (t % 76)).targetLeft ++
          qCells z (t + 1) ++ (tableFrame (t % 76)).targetRight) := by
      simp only [targetColumns, qCells, castWord, List.map_append,
        cells_map, List.append_assoc]
    exact hout.trans htarget

/-- The original addressed constraints construct the complete accepted
row witnesses; neither LinearRows nor VectorRows228 is a premise. -/
theorem flat_rows_vector_rows (z : Nat → Nat) (h : FlatRows z) :
    VectorRows228 (decode z) := by
  refine ⟨?_, ?_⟩
  · rw [decode_length]
    decide
  · intro t ht
    rw [decoded_word, decoded_word]
    exact addressed_linear_row z h t ht

theorem flat_rows_first228 (z : Nat → Nat) (h : FlatRows z) :
    N228Construction.First228 (word64 (decode z)) :=
  integer_rows228_original _ (vector_rows_integer_rows _ (flat_rows_vector_rows z h))

/-- The final physical edge returns to the same decoded root word. -/
theorem flat_rows_last_edge (z : Nat → Nat) (h : FlatRows z) :
    LinearRows (tableFrame 75) (word64 (decode z) 227) (word64 (decode z) 0) :=
  vector_rows_last_edge _ (flat_rows_vector_rows z h)

/-- Each independent lap has its own original q-block offset. -/
theorem flat_lap_address (z : Nat → Nat) (k : Fin 3) (j : Nat) :
    qValue z (76 * k.val) j = z (4864 * k.val + j) := by
  unfold qValue
  rw [qIndex_lap]

theorem flat_owned_vector (z : Nat → Nat) (h : FlatOwned174 z) :
    Owned174 (decode z) := by
  intro p hp
  have hv := h p hp
  have hb : p.1 < 44232 := by
    rcases p with ⟨i, a⟩
    simp only [ownedAssignments, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hp
    omega
  unfold decode
  rw [cells_slot z 0 44232 p.1 hb]
  simpa only [Nat.zero_add] using congrArg some hv

/-- Exact addressed rows and all eight original assignments give the
accepted First228 and the same owned prefix, with its physical62-cell tail. -/
theorem flat_owned_first228_prefix (z : Nat → Nat)
    (hrows : FlatRows z) (hown : FlatOwned174 z) :
    N228Construction.First228 (word64 (decode z)) ∧
      ∃ T : List Nat, T.length = 62 ∧ word64 (decode z) 0 = [17,4] ++ T :=
  owned_vector_first228_prefix _ (flat_rows_vector_rows z hrows)
    (flat_owned_vector z hown)

#print axioms flat_output_width
#print axioms carry_address_bounds
#print axioms decode_length
#print axioms decoded_word
#print axioms flat_rows_vector_rows
#print axioms flat_rows_first228
#print axioms flat_rows_last_edge
#print axioms flat_lap_address
#print axioms flat_owned_vector
#print axioms flat_owned_first228_prefix

end N76LiteralBridge.FlatValuation
