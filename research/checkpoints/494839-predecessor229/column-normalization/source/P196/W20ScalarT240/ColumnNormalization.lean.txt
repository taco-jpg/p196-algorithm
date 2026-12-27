import P196.W20ScalarT240.Tail

/-!
Shared actual column equations for the SAME coefficient word.
Forward carries use actual prefixes; reverse carries use actual reversed
suffixes. These definitions supply both whole-row terminal73 automata.
Accepted Tail composition and bounds are reused without new finite queries.
-/
namespace W20ScalarT240.ColumnNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def lowCarryAt (q : List Nat) (l i : Nat) : Nat :=
  (norm (q.take i) l).2

def highCarryAt (q : List Nat) (c i : Nat) : Nat :=
  (norm (q.drop i).reverse c).2

def lowDigitAt (q : List Nat) (l i : Nat) : Nat :=
  (norm q l).1.getD i 0

def highDigitAt (q : List Nat) (c i : Nat) : Nat :=
  (norm q.reverse c).1.reverse.getD i 0

theorem lowCarryAt_zero (q : List Nat) (l : Nat) :
    lowCarryAt q l 0 = l := by
  simp [lowCarryAt, norm]

theorem highCarryAt_zero (q : List Nat) (c : Nat) :
    highCarryAt q c 0 = (norm q.reverse c).2 := by
  rfl

theorem lowCarryAt_length (q : List Nat) (l : Nat) :
    lowCarryAt q l q.length = (norm q l).2 := by
  simp [lowCarryAt]

theorem highCarryAt_length (q : List Nat) (c : Nat) :
    highCarryAt q c q.length = c := by
  simp [highCarryAt, norm]

theorem lowCarryAt_succ (q : List Nat) (l i : Nat) (hi : i < q.length) :
    lowCarryAt q l (i + 1) =
      (q.getD i 0 + lowCarryAt q l i) / 10 := by
  induction q generalizing l i with
  | nil => simp at hi
  | cons x q ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i < q.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
          change lowCarryAt q ((x + l) / 10) (i + 1) =
            (q.getD i 0 + lowCarryAt q ((x + l) / 10) i) / 10
          exact ih ((x + l) / 10) i hi'

theorem lowDigitAt_eq (q : List Nat) (l i : Nat) (hi : i < q.length) :
    lowDigitAt q l i =
      (q.getD i 0 + lowCarryAt q l i) % 10 := by
  induction q generalizing l i with
  | nil => simp at hi
  | cons x q ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i < q.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
          change lowDigitAt q ((x + l) / 10) i =
            (q.getD i 0 + lowCarryAt q ((x + l) / 10) i) % 10
          exact ih ((x + l) / 10) i hi'

theorem highCarryAt_eq (q : List Nat) (c i : Nat) (hi : i < q.length) :
    highCarryAt q c i =
      (q.getD i 0 + highCarryAt q c (i + 1)) / 10 := by
  induction q generalizing c i with
  | nil => simp at hi
  | cons x q ih =>
      cases i with
      | zero =>
          change (norm (x :: q).reverse c).2 =
            (x + (norm q.reverse c).2) / 10
          rw [List.reverse_cons, norm_append_eq]
          rfl
      | succ i =>
          have hi' : i < q.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
          change highCarryAt q c i =
            (q.getD i 0 + highCarryAt q c (i + 1)) / 10
          exact ih c i hi'

private theorem highWord_cons (x : Nat) (q : List Nat) (c : Nat) :
    (norm (x :: q).reverse c).1.reverse =
      (x + (norm q.reverse c).2) % 10 ::
        (norm q.reverse c).1.reverse := by
  simp only [List.reverse_cons, norm_append_eq, norm,
    List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]

theorem highDigitAt_eq (q : List Nat) (c i : Nat) (hi : i < q.length) :
    highDigitAt q c i =
      (q.getD i 0 + highCarryAt q c (i + 1)) % 10 := by
  induction q generalizing c i with
  | nil => simp at hi
  | cons x q ih =>
      have hword := highWord_cons x q c
      unfold highDigitAt
      rw [hword]
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i < q.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
          change highDigitAt q c i =
            (q.getD i 0 + highCarryAt q c (i + 1)) % 10
          exact ih c i hi'

theorem lowCarryAt_le_one (q : List Nat) (l i : Nat)
    (hq : ∀ x ∈ q, x ≤ 18) (hl : l ≤ 1) :
    lowCarryAt q l i ≤ 1 := by
  exact norm_carry_le_one (q.take i) l
    (fun x hx => hq x (List.mem_of_mem_take hx)) hl

theorem highCarryAt_le_one (q : List Nat) (c i : Nat)
    (hq : ∀ x ∈ q, x ≤ 18) (hc : c ≤ 1) :
    highCarryAt q c i ≤ 1 := by
  apply norm_carry_le_one (q.drop i).reverse c
  · intro x hx
    exact hq x (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  · exact hc

theorem lowDigitAt_lt_ten (q : List Nat) (l i : Nat) (hi : i < q.length) :
    lowDigitAt q l i < 10 := by
  rw [lowDigitAt_eq q l i hi]
  exact Nat.mod_lt _ (by decide)

theorem highDigitAt_lt_ten (q : List Nat) (c i : Nat) (hi : i < q.length) :
    highDigitAt q c i < 10 := by
  rw [highDigitAt_eq q c i hi]
  exact Nat.mod_lt _ (by decide)

/-- Every equation is tied to the same word and the same column. -/
theorem column_equations (q : List Nat) (l c i : Nat) (hi : i < q.length) :
    lowCarryAt q l (i + 1) =
        (q.getD i 0 + lowCarryAt q l i) / 10 ∧
    highCarryAt q c i =
        (q.getD i 0 + highCarryAt q c (i + 1)) / 10 ∧
    lowDigitAt q l i =
        (q.getD i 0 + lowCarryAt q l i) % 10 ∧
    highDigitAt q c i =
        (q.getD i 0 + highCarryAt q c (i + 1)) % 10 := by
  exact ⟨lowCarryAt_succ q l i hi, highCarryAt_eq q c i hi,
    lowDigitAt_eq q l i hi, highDigitAt_eq q c i hi⟩

/-- Actual edge ports and all binary carry bounds, without a free inward bit. -/
theorem edge_ports (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst = true) :
    src.length = width ∧ dst.length = width ∧
    (∀ x ∈ src, x ≤ 18) ∧
    (∀ i, lowCarryAt src (leftLow t (cut t)) i ≤ 1) ∧
    (∀ i, highCarryAt src (scalarCarry t) i ≤ 1) ∧
    lowCarryAt src (leftLow t (cut t)) 0 = leftLow t (cut t) ∧
    lowCarryAt src (leftLow t (cut t)) width = scalarCarry t ∧
    highCarryAt src (scalarCarry t) 0 = leftHigh t (cut t) ∧
    highCarryAt src (scalarCarry t) width = scalarCarry t := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, hs⟩, hd⟩, hb⟩, _hbd⟩, hlo⟩, hhi⟩, _hout⟩
  have hbound : ∀ x ∈ src, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  refine ⟨hs, hd, hbound, ?_, ?_, lowCarryAt_zero _ _, ?_, ?_, ?_⟩
  · intro i
    exact lowCarryAt_le_one src _ i hbound (leftLow_le_one _ _)
  · intro i
    exact highCarryAt_le_one src _ i hbound (scalarCarry_le_one _)
  · simpa only [← hs, lowCarryAt_length] using hlo
  · simpa only [highCarryAt_zero] using hhi
  · rw [← hs, highCarryAt_length]

#print axioms lowCarryAt_zero
#print axioms highCarryAt_zero
#print axioms lowCarryAt_length
#print axioms highCarryAt_length
#print axioms lowCarryAt_succ
#print axioms lowDigitAt_eq
#print axioms highCarryAt_eq
#print axioms highDigitAt_eq
#print axioms lowCarryAt_le_one
#print axioms highCarryAt_le_one
#print axioms lowDigitAt_lt_ten
#print axioms highDigitAt_lt_ten
#print axioms column_equations
#print axioms edge_ports
end W20ScalarT240.ColumnNormalization
