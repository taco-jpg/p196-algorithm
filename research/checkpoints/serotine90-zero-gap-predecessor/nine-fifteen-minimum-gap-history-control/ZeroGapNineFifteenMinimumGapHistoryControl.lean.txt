import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two fixed width48 physical histories for the surviving coefficient9/15
minimum-gap7 branch. The fourth source coefficient is4 or9, with its
correlated actual low carry0 or1. Both have two additional canonical
nongrowth predecessors, full finite joins, the F8/exit10 collar and a
complete final row bounded by9.
The selected target was identified from the pending regular-r6 family
false,n=4. No pending source is imported or treated as accepted.
No actual196 orbit membership or global branch exclusion is claimed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def initialRow (choice : Bool) (t i : Nat) : Nat :=
  match choice, t with
  | false, 0 => (#[1, 2, 8, 15, 15, 6, 12, 1, 9, 9, 9, 9, 9, 9, 9, 9, 14, 17, 10, 2, 18, 0, 6, 13, 13, 6, 0, 18, 2, 10, 17, 14, 9, 9, 9, 9, 9, 9, 9, 9, 1, 12, 6, 15, 15, 8, 2, 1] : Array Nat).getD i 0
  | false, 1 => (#[2, 4, 17, 11, 11, 14, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 16, 1, 6, 16, 1, 13, 7, 7, 13, 1, 16, 6, 1, 16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 14, 11, 11, 17, 4, 2] : Array Nat).getD i 0
  | false, 2 => (#[4, 9, 15, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 3, 13, 12, 4, 6, 15, 15, 6, 4, 12, 13, 3, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 15, 9, 4] : Array Nat).getD i 0
  | true, 0 => (#[1, 2, 8, 17, 0, 6, 2, 2, 4, 9, 9, 9, 9, 9, 9, 9, 14, 17, 10, 2, 18, 0, 6, 13, 13, 6, 0, 18, 2, 10, 17, 14, 9, 9, 9, 9, 9, 9, 9, 4, 2, 2, 6, 0, 17, 8, 2, 1] : Array Nat).getD i 0
  | true, 1 => (#[2, 4, 17, 14, 1, 12, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 16, 1, 6, 16, 1, 13, 7, 7, 13, 1, 16, 6, 1, 16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 12, 1, 14, 17, 4, 2] : Array Nat).getD i 0
  | true, 2 => (#[4, 9, 15, 9, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 3, 13, 12, 4, 6, 15, 15, 6, 4, 12, 13, 3, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 9, 15, 9, 4] : Array Nat).getD i 0
  | _, _ => 0

def sharedRow (t i : Nat) : Nat :=
  match t with
  | 0 => (#[9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 7, 5, 9, 13, 11, 11, 13, 9, 5, 7, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0
  | 1 => (#[10, 9, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 10] : Array Nat).getD i 0
  | 2 => (#[1, 0, 10, 0, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 0, 10, 0, 1] : Array Nat).getD i 0
  | 3 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 2, 0, 1, 2] : Array Nat).getD i 0
  | 4 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 0, 2, 4] : Array Nat).getD i 0
  | 5 => (#[8, 4, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 8, 0, 4, 8] : Array Nat).getD i 0
  | _ => 0

def controlRow (choice : Bool) (t i : Nat) : Nat :=
  if t < 3 then initialRow choice t i else sharedRow (t-3) i

def controlWidth (t : Nat) : Nat :=
  if t < 4 then 48 else if t = 4 then 49 else 50

def controlClock (t : Nat) : Nat :=
  if t = 3 ∨ t = 4 then 1 else 0

def sharedWidth (t : Nat) : Nat :=
  if t = 0 then 48 else if t = 1 then 49 else 50

def sharedClock (t : Nat) : Nat :=
  if t < 2 then 1 else 0

def controlDigit (choice : Bool) (t i : Nat) : Nat :=
  match choice, t with
  | false, 0 => (#[0, 0, 0, 6, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 1, 0, 9, 0, 0, 7, 6, 6, 0, 9, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 9, 6, 9, 9, 8, 2, 1] : Array Nat).getD i 0
  | false, 1 => (#[1, 2, 8, 5, 6, 7, 2, 2, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 1, 3, 8, 1, 6, 3, 4, 7, 0, 8, 3, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 7, 5, 6, 9, 2, 1] : Array Nat).getD i 0
  | false, 2 => (#[2, 4, 7, 2, 2, 5, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 2, 6, 6, 2, 3, 8, 7, 3, 2, 6, 7, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 4, 2, 2, 8, 5, 2] : Array Nat).getD i 0
  | false, 3 => (#[4, 9, 5, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 4, 3, 3, 5, 6, 5, 6, 7, 4, 2, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 5, 0, 5] : Array Nat).getD i 0
  | true, 0 => (#[0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 1, 0, 9, 0, 0, 7, 6, 6, 0, 9, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 2, 2, 6, 0, 9, 8, 2, 1] : Array Nat).getD i 0
  | true, 1 => (#[1, 2, 8, 7, 1, 6, 2, 2, 4, 9, 9, 9, 9, 9, 9, 9, 4, 8, 1, 3, 8, 1, 6, 3, 4, 7, 0, 8, 3, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 5, 2, 2, 6, 0, 7, 9, 2, 1] : Array Nat).getD i 0
  | true, 2 => (#[2, 4, 7, 5, 2, 2, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 2, 6, 6, 2, 3, 8, 7, 3, 2, 6, 7, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 2, 2, 4, 8, 5, 2] : Array Nat).getD i 0
  | true, 3 => (#[4, 9, 5, 0, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 4, 3, 3, 5, 6, 5, 6, 7, 4, 2, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 9, 5, 0, 5] : Array Nat).getD i 0
  | _, 4 => (#[9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 7, 5, 9, 3, 2, 2, 4, 0, 6, 7, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1] : Array Nat).getD i 0
  | _, 5 => (#[0, 0, 1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 3, 6, 3, 6, 4, 6, 4, 6, 3, 5, 3, 6, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 1] : Array Nat).getD i 0
  | _, 6 => (#[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 9, 9, 9, 9, 0, 1, 0, 0, 0, 0, 0, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 1] : Array Nat).getD i 0
  | _, 7 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 2, 1, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Array Nat).getD i 0
  | _, 8 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 4, 3, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 4] : Array Nat).getD i 0
  | _, _ => 0

def controlNumber (choice : Bool) (t : Nat) : Nat :=
  match choice, t with
  | false, 0 => 128996919999999999929066700901850000000003066000
  | false, 1 => 129657220000000058038074361831849999999922765821
  | false, 2 => 258224450000000006176237832662699999999945522742
  | false, 3 => 505450000000000002442476565334299999999999945594
  | true, 0 => 128906224999999999929066700901850000000000008000
  | true, 1 => 129706225000000058038074361831849999999422617821
  | true, 2 => 258422450000000006176237832662699999999945225742
  | true, 3 => 505945000000000002442476565334299999999999450594
  | _, 4 => 1000999999999999994876042239578500000000000000099
  | _, 5 => 10901000000000000053635364646363499999999999990100
  | _, 6 => 11010999999999999490000010999998500000000000001001
  | _, 7 => 21021000000000000079999912000007999999999999902012
  | _, 8 => 42042000000000000049999934000004999999999999914024
  | _, _ => 0

private theorem checked_digit_cells :
    ∀ choice : Bool, ∀ t : Fin 9,
      (List.range (controlWidth t.val)).all (fun i => decide
        (controlDigit choice t.val i ≤ 9 ∧
          columnSum (controlDigit choice t.val) (controlWidth t.val) i =
            controlRow choice t.val i)) = true := by
  decide

private theorem checked_canonical_scalars :
    ∀ choice : Bool, ∀ t : Fin 9,
      0 < controlWidth t.val ∧
      0 < controlDigit choice t.val (controlWidth t.val-1) ∧
      DecimalDigits.value (controlDigit choice t.val) (controlWidth t.val) =
        controlNumber choice t.val ∧
      controlNumber choice t.val % 11 = 0 ∧
      ¬ 3 ∣ controlNumber choice t.val := by
  decide

private theorem checked_incoming_edges :
    ∀ choice : Bool, ∀ t : Fin 3,
      carry (controlRow choice t.val) 48 = 0 ∧
      nextWidth (controlRow choice t.val) 48 = 48 ∧
      (List.range 48).all (fun i => decide
        (nextColumns (controlRow choice t.val) 48 i =
          controlRow choice (t.val+1) i)) = true := by
  decide

private theorem checked_shared_edges :
    ∀ t : Fin 5,
      carry (sharedRow t.val) (sharedWidth t.val) = sharedClock t.val ∧
      nextWidth (sharedRow t.val) (sharedWidth t.val) = sharedWidth (t.val+1) ∧
      (List.range (sharedWidth (t.val+1))).all (fun i => decide
        (nextColumns (sharedRow t.val) (sharedWidth t.val) i =
          sharedRow (t.val+1) i)) = true := by
  decide

private theorem checked_values :
    ∀ choice : Bool, ∀ t : Fin 8,
      DecimalDigits.value (controlRow choice t.val) (controlWidth t.val) =
        controlNumber choice (t.val+1) := by
  decide

private theorem checked_current_profile (choice : Bool) :
    let p := controlRow choice 2
    p 0 = 4 ∧ p 1 = 9 ∧ p 2 = 15 ∧
    p 3 = (if choice then 9 else 4) ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    carry p 4 = (if choice then 1 else 0) ∧
    carry p 47 = 1 ∧ carry p 46 = 1 ∧
    carry p 45 = 0 ∧ carry p 44 = 0 := by
  cases choice <;> decide

private theorem checked_previous_profile (choice : Bool) :
    let b := controlRow choice 1
    b 0 = 2 ∧ b 1 = 4 ∧ b 2 = 17 ∧
    b 3 = (if choice then 14 else 11) ∧
    carry b 1 = 0 ∧ carry b 2 = 0 ∧ carry b 3 = 1 ∧ carry b 4 = 1 ∧
    carry b 47 = 0 ∧ carry b 46 = 1 ∧ carry b 45 = 1 ∧
    carry b 44 = (if choice then 0 else 1) := by
  cases choice <;> decide

private theorem checked_target_scalars :
    sharedRow 0 0 = 9 ∧ sharedRow 0 1 = 9 ∧ sharedRow 0 2 = 10 ∧
    sharedRow 0 17 = 4 ∧
    sharedRow 2 18 = 8 ∧ sharedRow 2 19 = 9 ∧ sharedRow 2 24 = 10 ∧
    sharedRow 3 24 = 1 ∧ sharedRow 4 24 = 3 ∧ sharedRow 5 24 = 7 := by
  decide

private theorem checked_target_collar :
    (List.range 17).all
      (fun i => decide (3 ≤ i → sharedRow 0 i = 9)) = true := by
  decide

private theorem checked_f8_collar :
    (List.range 24).all
      (fun i => decide (19 ≤ i → sharedRow 2 i = 9)) = true := by
  decide

private theorem checked_final_small :
    (List.range 50).all (fun i => decide (sharedRow 5 i ≤ 9)) = true := by
  decide

private theorem digit_cells
    (choice : Bool) (t : Nat) (ht : t < 9) (i : Nat)
    (hi : i < controlWidth t) :
    controlDigit choice t i ≤ 9 ∧
      columnSum (controlDigit choice t) (controlWidth t) i = controlRow choice t i := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp (checked_digit_cells choice ⟨t, ht⟩))
      i (List.mem_range.mpr hi))

private theorem canonical_rows (choice : Bool) (t : Nat) (ht : t < 9) :
    Canonical (controlNumber choice t) (controlDigit choice t) (controlWidth t) := by
  have h := checked_canonical_scalars choice ⟨t, ht⟩
  exact ⟨h.1, fun i hi => (digit_cells choice t ht i hi).1,
    h.2.1, h.2.2.1⟩

private theorem represented_rows (choice : Bool) (t : Nat) (ht : t < 9) :
    ∀ i, i < controlWidth t →
      columnSum (controlDigit choice t) (controlWidth t) i = controlRow choice t i := by
  intro i hi
  exact (digit_cells choice t ht i hi).2

private theorem admissible_rows (choice : Bool) (t : Nat) (ht : t < 9) :
    Admissible (controlWidth t) (controlRow choice t) := by
  exact NormalizationBridge.admissible_congr (controlWidth t)
    (columnSum (controlDigit choice t) (controlWidth t)) (controlRow choice t)
    (NormalizationBridge.canonical_admissible
      (controlNumber choice t) (controlDigit choice t) (controlWidth t)
      (canonical_rows choice t ht))
    (represented_rows choice t ht)

private theorem finite_edge
    (q r : Nat → Nat) (L W c : Nat)
    (h : carry q L = c ∧ nextWidth q L = W ∧
      (List.range W).all (fun i => decide (nextColumns q L i = r i)) = true) :
    carry q L = c ∧ nextWidth q L = W ∧
      ∀ i, i < W → nextColumns q L i = r i := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h.2.2) i (List.mem_range.mpr hi))

private theorem incoming_edge (choice : Bool) (t : Nat) (ht : t < 3) :
    carry (controlRow choice t) 48 = 0 ∧
    nextWidth (controlRow choice t) 48 = 48 ∧
    ∀ i, i < 48 → nextColumns (controlRow choice t) 48 i = controlRow choice (t+1) i := by
  exact finite_edge _ _ _ _ _ (checked_incoming_edges choice ⟨t, ht⟩)

private theorem shared_edge (t : Nat) (ht : t < 5) :
    carry (sharedRow t) (sharedWidth t) = sharedClock t ∧
    nextWidth (sharedRow t) (sharedWidth t) = sharedWidth (t+1) ∧
    ∀ i, i < sharedWidth (t+1) →
      nextColumns (sharedRow t) (sharedWidth t) i = sharedRow (t+1) i := by
  exact finite_edge _ _ _ _ _ (checked_shared_edges ⟨t, ht⟩)

private theorem physical_edges (choice : Bool) (t : Nat) (ht : t < 8) :
    carry (controlRow choice t) (controlWidth t) = controlClock t ∧
    nextWidth (controlRow choice t) (controlWidth t) = controlWidth (t+1) ∧
    ∀ i, i < controlWidth (t+1) →
      nextColumns (controlRow choice t) (controlWidth t) i = controlRow choice (t+1) i := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact incoming_edge choice 0 (by decide)
  · exact incoming_edge choice 1 (by decide)
  · exact incoming_edge choice 2 (by decide)
  · exact shared_edge 0 (by decide)
  · exact shared_edge 1 (by decide)
  · exact shared_edge 2 (by decide)
  · exact shared_edge 3 (by decide)
  · exact shared_edge 4 (by decide)

private theorem numeric_steps (choice : Bool) (t : Nat) (ht : t < 8) :
    step (controlNumber choice t) = controlNumber choice (t+1) := by
  exact (step_eq_word_value (controlNumber choice t) (controlDigit choice t)
    (controlRow choice t) (controlWidth t) (canonical_rows choice t (by omega))
    (represented_rows choice t (by omega))).trans (checked_values choice ⟨t, ht⟩)

private theorem numeric_reached (choice : Bool) :
    ∀ t, t < 9 → orbit (controlNumber choice 0) t = controlNumber choice t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    change step (orbit (controlNumber choice 0) t) = controlNumber choice (t+1)
    rw [ih (by omega), numeric_steps choice t (by omega)]

private theorem add_pair_congr {a b c d : Nat}
    (hab : a = b) (hcd : c = d) : a + c = b + d := by
  cases hab
  cases hcd
  rfl

/-- Transfer only the physical finite prefix. Infinite tails of the literal
row and its actual successor need not agree. -/
private theorem transfer_edge
    (q r s : Nat → Nat) (L W c : Nat)
    (hagree : ∀ i, i < L → q i = r i)
    (hs : carry r L = c ∧ nextWidth r L = W ∧
      ∀ i, i < W → nextColumns r L i = s i) :
    carry q L = c ∧ nextWidth q L = W ∧
      ∀ i, i < W → nextColumns q L i = s i := by
  have hcarry : carry q L = carry r L :=
    carry_congr_upto q r L hagree L (Nat.le_refl L)
  refine ⟨hcarry.trans hs.1, ?_, ?_⟩
  · simpa only [nextWidth, hcarry] using hs.2.1
  · intro i hi
    have he : nextColumns q L i = nextColumns r L i := by
      by_cases hz : carry r L = 0
      · have hWL : W = L := by
          simpa only [nextWidth, hz, if_true] using hs.2.1.symm
        have hiL : i < L := by omega
        have href : L-1-i < L := by omega
        simpa only [nextColumns, hcarry, hz, if_true, columnSum, reflected] using
          add_pair_congr
            (output_congr_upto q r L hagree i hiL)
            (output_congr_upto q r L hagree (L-1-i) href)
      · simpa only [nextColumns, hcarry, hz, if_false, columnSum, reflected] using
          add_pair_congr
            (extended_congr_upto q r L hagree i)
            (extended_congr_upto q r L hagree (L+1-1-i))
    exact he.trans (hs.2.2 i hi)

/-- Both current fourth-column alternatives survive the full fixed geometry
and two earlier physical canonical rows. The seed is explicit and is not196. -/
theorem nine_fifteen_minimum_gap_two_predecessor_controls (choice : Bool) :
    let a := controlRow choice 0
    let b := controlRow choice 1
    let p := controlRow choice 2
    let T := nextColumns p 48
    let g := nextColumns T 48
    let e := nextColumns g 49
    let h := nextColumns e 50
    let k := nextColumns h 50
    let m := nextColumns k 50
    (∀ t, t < 9 → Canonical (controlNumber choice t)
      (controlDigit choice t) (controlWidth t)) ∧
    (∀ t, t < 9 → ∀ i, i < controlWidth t →
      columnSum (controlDigit choice t) (controlWidth t) i = controlRow choice t i) ∧
    (∀ t, t < 9 → Admissible (controlWidth t) (controlRow choice t)) ∧
    (∀ t, t < 8 →
      carry (controlRow choice t) (controlWidth t) = controlClock t ∧
      nextWidth (controlRow choice t) (controlWidth t) = controlWidth (t+1) ∧
      ∀ i, i < controlWidth (t+1) →
        nextColumns (controlRow choice t) (controlWidth t) i = controlRow choice (t+1) i) ∧
    (∀ t, t < 8 → step (controlNumber choice t) = controlNumber choice (t+1)) ∧
    (∀ t, t < 9 → orbit (controlNumber choice 0) t = controlNumber choice t) ∧
    (∀ t, t < 9 → controlNumber choice t % 11 = 0 ∧ ¬ 3 ∣ controlNumber choice t) ∧
    carry a 48 = 0 ∧
    carry b 48 = 0 ∧
    carry p 48 = 0 ∧
    nextWidth p 48 = 48 ∧
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = (if choice then 9 else 4) ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = (if choice then 1 else 0) ∧
    carry p 47 = 1 ∧
    carry p 46 = 1 ∧
    carry p 45 = 0 ∧
    carry p 44 = 0 ∧
    b 0 = 2 ∧
    b 1 = 4 ∧
    b 2 = 17 ∧
    b 3 = (if choice then 14 else 11) ∧
    carry b 1 = 0 ∧
    carry b 2 = 0 ∧
    carry b 3 = 1 ∧
    carry b 4 = 1 ∧
    carry b 47 = 0 ∧
    carry b 46 = 1 ∧
    carry b 45 = 1 ∧
    carry b 44 = (if choice then 0 else 1) ∧
    carry T 48 = 1 ∧
    nextWidth T 48 = 49 ∧
    carry g 49 = 1 ∧
    nextWidth g 49 = 50 ∧
    carry e 50 = 0 ∧
    nextWidth e 50 = 50 ∧
    carry h 50 = 0 ∧
    nextWidth h 50 = 50 ∧
    carry k 50 = 0 ∧
    nextWidth k 50 = 50 ∧
    T 0 = 9 ∧
    T 1 = 9 ∧
    T 2 = 10 ∧
    (∀ i, 3 ≤ i → i < 17 → T i = 9) ∧
    T 17 = 4 ∧
    e 18 = 8 ∧
    e 19 = 9 ∧
    (∀ i, 19 ≤ i → i < 24 → e i = 9) ∧
    e 24 = 10 ∧
    h 24 = 1 ∧
    k 24 = 3 ∧
    m 24 = 7 ∧
    (∀ i, i < 50 → m i ≤ 9) ∧
    (∀ i, i < 48 → T i = sharedRow 0 i) ∧
    (∀ i, i < 49 → g i = sharedRow 1 i) ∧
    (∀ i, i < 50 → e i = sharedRow 2 i) ∧
    (∀ i, i < 50 → h i = sharedRow 3 i) ∧
    (∀ i, i < 50 → k i = sharedRow 4 i) ∧
    (∀ i, i < 50 → m i = sharedRow 5 i) ∧
    (47 : Nat) ≤ 48 ∧
    (6 : Nat) ≤ 17 ∧
    (48 : Nat) = 2*24 ∧
    (24 : Nat) = 17+7 ∧
    (let X := nextWidth T 48
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (17+1) = 8 ∧ E (17+2) = 9 ∧
       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10) := by
  dsimp only
  let a := controlRow choice 0
  let b := controlRow choice 1
  let p := controlRow choice 2
  let T := nextColumns p 48
  let g := nextColumns T 48
  let e := nextColumns g 49
  let h := nextColumns e 50
  let k := nextColumns h 50
  let m := nextColumns k 50
  have hAB := incoming_edge choice 0 (by decide)
  have hBP := incoming_edge choice 1 (by decide)
  have hPT := incoming_edge choice 2 (by decide)
  have hT : ∀ i, i < 48 → T i = sharedRow 0 i := hPT.2.2
  have hTG := transfer_edge T (sharedRow 0) (sharedRow 1) 48 49 1 hT
    (shared_edge 0 (by decide))
  have hg : ∀ i, i < 49 → g i = sharedRow 1 i := hTG.2.2
  have hGE := transfer_edge g (sharedRow 1) (sharedRow 2) 49 50 1 hg
    (shared_edge 1 (by decide))
  have he : ∀ i, i < 50 → e i = sharedRow 2 i := hGE.2.2
  have hEH := transfer_edge e (sharedRow 2) (sharedRow 3) 50 50 0 he
    (shared_edge 2 (by decide))
  have hh : ∀ i, i < 50 → h i = sharedRow 3 i := hEH.2.2
  have hHK := transfer_edge h (sharedRow 3) (sharedRow 4) 50 50 0 hh
    (shared_edge 3 (by decide))
  have hk : ∀ i, i < 50 → k i = sharedRow 4 i := hHK.2.2
  have hKM := transfer_edge k (sharedRow 4) (sharedRow 5) 50 50 0 hk
    (shared_edge 4 (by decide))
  have hm : ∀ i, i < 50 → m i = sharedRow 5 i := hKM.2.2
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩ :=
    checked_current_profile choice
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩ :=
    checked_previous_profile choice
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩ := checked_target_scalars
  have hmods : ∀ t, t < 9 →
      controlNumber choice t % 11 = 0 ∧ ¬ 3 ∣ controlNumber choice t := by
    intro t ht
    exact (checked_canonical_scalars choice ⟨t, ht⟩).2.2.2
  have hprefix : ∀ i, 3 ≤ i → i < 17 → T i = 9 := by
    intro i hlo hi
    have hs : 3 ≤ i → sharedRow 0 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))
    exact (hT i (by omega)).trans (hs hlo)
  have hcollar : ∀ i, 19 ≤ i → i < 24 → e i = 9 := by
    intro i hlo hi
    have hs : 19 ≤ i → sharedRow 2 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))
    exact (he i (by omega)).trans (hs hlo)
  have hsmall : ∀ i, i < 50 → m i ≤ 9 := by
    intro i hi
    have hs : sharedRow 5 i ≤ 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))
    rw [hm i hi]
    exact hs
  have hExactTail :
    (let X := nextWidth T 48
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (17+1) = 8 ∧ E (17+2) = 9 ∧
       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10) := by
    dsimp only
    simp only [hTG.2.1, hGE.2.1]
    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,
      (he 18 (by decide)).trans hs4, (he 19 (by decide)).trans hs5,
      hcollar, (he 24 (by decide)).trans hs6⟩
  exact ⟨canonical_rows choice,
    represented_rows choice,
    admissible_rows choice,
    physical_edges choice,
    numeric_steps choice,
    numeric_reached choice,
    hmods,
    hAB.1,
    hBP.1,
    hPT.1,
    hPT.2.1,
    hp0,
    hp1,
    hp2,
    hp3,
    hp4,
    hp5,
    hp6,
    hp7,
    hp8,
    hp9,
    hp10,
    hp11,
    hb0,
    hb1,
    hb2,
    hb3,
    hb4,
    hb5,
    hb6,
    hb7,
    hb8,
    hb9,
    hb10,
    hb11,
    hTG.1,
    hTG.2.1,
    hGE.1,
    hGE.2.1,
    hEH.1,
    hEH.2.1,
    hHK.1,
    hHK.2.1,
    hKM.1,
    hKM.2.1,
    (hT 0 (by decide)).trans hs0,
    (hT 1 (by decide)).trans hs1,
    (hT 2 (by decide)).trans hs2,
    hprefix,
    (hT 17 (by decide)).trans hs3,
    (he 18 (by decide)).trans hs4,
    (he 19 (by decide)).trans hs5,
    hcollar,
    (he 24 (by decide)).trans hs6,
    (hh 24 (by decide)).trans hs7,
    (hk 24 (by decide)).trans hs8,
    (hm 24 (by decide)).trans hs9,
    hsmall,
    hT,
    hg,
    he,
    hh,
    hk,
    hm,
    by decide,
    by decide,
    by decide,
    by decide,
    hExactTail⟩

#print axioms nine_fifteen_minimum_gap_two_predecessor_controls

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl
