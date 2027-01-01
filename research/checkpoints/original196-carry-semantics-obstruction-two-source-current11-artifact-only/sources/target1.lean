import P196.OriginalCountObserver.CarryParityFactor
import P196.OriginalForwardImage.TransducerLists

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

namespace Agent107.FoldedTransducer.CarryParityFactor

open DecimalDigits FoldedDecimal DecimalMass

def bit (b : Bool) : Nat := if b then 1 else 0
def bxor (a b : Bool) : Bool := if a then !b else b
def natBit (n : Nat) : Bool := decide (n = 1)
abbrev Transformer := Bool → Bool × Bool

def identityT : Transformer := fun c => (c, false)

def compose (f g : Transformer) : Transformer := fun c =>
  let a := f c
  let b := g a.1
  (b.1, bxor a.2 b.2)

def code (n : Nat) : Transformer := fun c =>
  let a := if c then n / 4 else n
  (decide (a % 2 = 1), decide (a / 2 % 2 = 1))

def letter (a : Nat) : Transformer :=
  code ([0, 12, 15].getD (letterClass a) 0)

private theorem bit_injective (a b : Bool) (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp [bit] at h ⊢

private theorem bit_xor (a b : Bool) :
    bit (bxor a b) = (bit a + bit b) % 2 := by
  cases a <;> cases b <;> decide

private theorem bit_natBit (n : Nat) (h : n ≤ 1) : bit (natBit n) = n := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl <;> rfl

private theorem compose_assoc (f g h : Transformer) :
    compose (compose f g) h = compose f (compose g h) := by
  funext c
  dsimp only [compose]
  cases (f c).2 <;> cases (g (f c).1).2 <;>
    cases (h (g (f c).1).1).2 <;> rfl

private theorem compose_id_left (f : Transformer) :
    compose identityT f = f := by
  funext c
  dsimp only [compose, identityT, bxor]
  rfl

private theorem compose_id_right (f : Transformer) :
    compose f identityT = f := by
  funext c
  apply Prod.ext
  · rfl
  · change bxor (f c).2 false = (f c).2
    cases (f c).2 <;> rfl

def summary : List Nat → Transformer
  | [] => identityT
  | a :: xs => compose (letter a) (summary xs)

private theorem summary_append (xs ys : List Nat) :
    summary (xs ++ ys) = compose (summary xs) (summary ys) := by
  induction xs with
  | nil => exact (compose_id_left _).symm
  | cons a xs ih =>
    change compose (letter a) (summary (xs ++ ys)) = _
    rw [ih]
    exact (compose_assoc _ _ _).symm

private theorem summary_singleton (a : Nat) : summary [a] = letter a := by
  exact compose_id_right _

def summaryStates : List (Nat × Nat) := [(4, 4), (0, 0), (12, 12), (15, 15), (0, 8), (15, 10), (8, 0), (7, 5), (10, 15), (5, 7), (5, 5), (15, 0), (10, 10), (5, 2), (5, 0), (8, 8), (7, 10), (2, 5), (13, 13), (13, 15), (10, 7), (0, 15), (0, 5), (15, 13), (10, 0), (5, 8), (5, 10), (10, 2), (0, 10), (15, 8), (7, 0), (2, 10), (13, 2), (13, 0), (2, 13), (8, 5), (8, 15), (7, 7), (5, 15), (0, 7), (15, 5), (0, 13), (10, 5), (10, 8), (15, 2), (0, 2), (2, 0), (13, 8), (13, 10), (2, 2), (8, 10), (7, 8), (13, 5), (8, 13), (7, 15), (8, 7), (2, 15), (15, 7), (5, 13), (10, 13), (2, 8), (7, 2), (8, 2), (7, 13), (13, 7), (2, 7)]
def summaryTransitions : List (List (Fin 66)) := [[1, 2, 3], [1, 4, 5], [6, 0, 7], [8, 9, 10], [1, 1, 11], [12, 13, 14], [6, 15, 16], [17, 18, 19], [8, 20, 10], [21, 3, 3], [22, 23, 3], [24, 25, 26], [12, 27, 14], [28, 5, 5], [1, 29, 5], [6, 6, 30], [31, 32, 33], [17, 34, 19], [35, 7, 7], [36, 37, 7], [8, 8, 38], [21, 39, 40], [22, 41, 3], [42, 10, 10], [24, 43, 26], [1, 11, 11], [28, 44, 11], [12, 12, 26], [28, 45, 11], [24, 14, 14], [46, 47, 48], [31, 49, 33], [50, 16, 16], [6, 51, 16], [17, 17, 52], [35, 53, 54], [36, 55, 7], [56, 19, 19], [21, 57, 40], [21, 21, 3], [42, 58, 38], [22, 22, 40], [42, 59, 38], [24, 24, 14], [12, 26, 26], [28, 28, 5], [46, 60, 48], [6, 30, 30], [50, 61, 30], [31, 31, 48], [50, 62, 30], [46, 33, 33], [35, 63, 54], [35, 35, 7], [56, 64, 52], [36, 36, 54], [56, 65, 52], [8, 38, 38], [22, 40, 40], [42, 42, 10], [46, 46, 33], [31, 48, 48], [50, 50, 16], [17, 52, 52], [36, 54, 54], [56, 56, 19]]
def projectionTable : List (Fin 8) := [0, 0, 1, 2, 1, 2, 0, 3, 0, 4, 2, 3, 0, 4, 2, 1, 2, 5, 6, 3, 1, 5, 0, 4, 5, 6, 3, 1, 5, 4, 3, 0, 4, 2, 7, 0, 5, 6, 3, 7, 3, 1, 5, 7, 6, 7, 5, 6, 3, 1, 5, 4, 2, 1, 2, 7, 0, 6, 6, 7, 7, 6, 7, 4, 4, 1]

def forwardT (s : Fin 66) : Transformer :=
  code (summaryStates.getD s.val (0, 0)).1

def reverseT (s : Fin 66) : Transformer :=
  code (summaryStates.getD s.val (0, 0)).2

def next66 (s : Fin 66) (a : Nat) : Fin 66 :=
  (summaryTransitions.getD s.val []).getD (letterClass a) 0

def projection (s : Fin 66) : Fin 8 :=
  projectionTable.getD s.val 0

private def finiteClass (a : Nat) : Fin 3 :=
  ⟨letterClass a, by
    unfold letterClass
    split
    · decide
    · split <;> decide⟩

private theorem transition_checked :
    ∀ (s : Fin 66) (k : Fin 3) (c : Bool),
      forwardT ((summaryTransitions.getD s.val []).getD k.val 0) c =
        compose (forwardT s) (code ([0, 12, 15].getD k.val 0)) c ∧
      reverseT ((summaryTransitions.getD s.val []).getD k.val 0) c =
        compose (code ([0, 12, 15].getD k.val 0)) (reverseT s) c := by
  decide

private theorem projection_checked :
    ∀ (s : Fin 66) (k : Fin 3),
      projection ((summaryTransitions.getD s.val []).getD k.val 0) =
        (transitionTable.getD (projection s).val []).getD k.val 0 := by
  decide

private theorem forward_next (s : Fin 66) (a : Nat) :
    forwardT (next66 s a) = compose (forwardT s) (letter a) := by
  funext c
  exact (transition_checked s (finiteClass a) c).1

private theorem reverse_next (s : Fin 66) (a : Nat) :
    reverseT (next66 s a) = compose (letter a) (reverseT s) := by
  funext c
  exact (transition_checked s (finiteClass a) c).2

private theorem projection_next (s : Fin 66) (a : Nat) :
    projection (next66 s a) = next (projection s) a := by
  exact projection_checked s (finiteClass a)

private theorem run_summary (xs : List Nat) (s : Fin 66) :
    forwardT (xs.foldl next66 s) = compose (forwardT s) (summary xs) ∧
    reverseT (xs.foldl next66 s) = compose (summary xs.reverse) (reverseT s) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨(compose_id_right _).symm, (compose_id_left _).symm⟩
  | cons a xs ih =>
    obtain ⟨hf, hr⟩ := ih (next66 s a)
    constructor
    · change forwardT (xs.foldl next66 (next66 s a)) = _
      rw [hf, forward_next, compose_assoc]
      rfl
    · change reverseT (xs.foldl next66 (next66 s a)) = _
      rw [hr, reverse_next]
      rw [List.reverse_cons, summary_append, summary_singleton]
      exact (compose_assoc _ _ _).symm

private theorem run_projection (xs : List Nat) (s : Fin 66) :
    projection (xs.foldl next66 s) = xs.foldl next (projection s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change projection (xs.foldl next66 (next66 s a)) =
      xs.foldl next (next (projection s) a)
    rw [ih, projection_next]

private theorem forward_zero : forwardT 0 = identityT := by
  funext c
  cases c <;> rfl

private theorem reverse_zero : reverseT 0 = identityT := by
  funext c
  cases c <;> rfl

def centerOfSlot (c : Fin 11) : Option Nat :=
  if c.val = 0 then none else some (2 * (c.val - 1))

def centerClass (c : Fin 11) : Fin 3 :=
  if c.val = 0 then 0 else if c.val < 6 then 1 else 2

def wordOfSlot (xs : List Nat) (c : Fin 11) : Word :=
  ⟨xs, centerOfSlot c⟩

private theorem center_index_checked :
    ∀ c : Fin 11,
      (match centerOfSlot c with
       | none => 0
       | some a => if a < 9 then 1 else 2) = (centerClass c).val := by
  decide

private theorem finish_checked :
    ∀ (s : Fin 66) (c : Fin 11),
      (compose (compose (forwardT s) (summary (centerOfSlot c).toList))
        (reverseT s) false).2 =
      (finishTable.getD (projection s).val []).getD (centerClass c).val false := by
  decide

/-- The finite quotient computes the full symmetric transform at every width. -/
theorem observer_transform (xs : List Nat) (c : Fin 11) :
    observerBit (wordOfSlot xs c) =
      (summary (coefficients (wordOfSlot xs c)) false).2 := by
  have hs := run_summary xs 0
  simp only [forward_zero, reverse_zero, compose_id_left, compose_id_right] at hs
  have hp := run_projection xs 0
  change projection (xs.foldl next66 0) = xs.foldl next 0 at hp
  calc
    observerBit (wordOfSlot xs c) =
        (finishTable.getD (projection (xs.foldl next66 0)).val []).getD
          (centerClass c).val false := by
      change
        (finishTable.getD (xs.foldl next 0).val []).getD
          (match centerOfSlot c with
            | none => 0
            | some a => if a < 9 then 1 else 2) false =
        (finishTable.getD (projection (xs.foldl next66 0)).val []).getD
          (centerClass c).val false
      rw [center_index_checked, ← hp]
    _ = (compose
        (compose (forwardT (xs.foldl next66 0)) (summary (centerOfSlot c).toList))
        (reverseT (xs.foldl next66 0)) false).2 :=
      (finish_checked (xs.foldl next66 0) c).symm
    _ = (summary (coefficients (wordOfSlot xs c)) false).2 := by
      rw [hs.1, hs.2]
      simp only [coefficients, wordOfSlot, summary_append]

private theorem letter_checked :
    ∀ (a : Fin 19) (c : Bool),
      bit (letter a.val c).1 = (a.val + bit c) / 10 ∧
      bit (letter a.val c).2 = (a.val + bit c) / 10 := by
  decide

private theorem letter_correct (a : Nat) (c : Bool) (ha : a ≤ 18) :
    bit (letter a c).1 = (a + bit c) / 10 ∧
    bit (letter a c).2 = (a + bit c) / 10 := by
  exact letter_checked ⟨a, Nat.lt_succ_of_le ha⟩ c

/-- The transform uses the original incoming carries and original carry count. -/
private theorem summary_ofFn (q : Nat → Nat) (k n : Nat)
    (hq : ∀ i, i < k + n → q i ≤ 18) :
    bit ((summary (List.ofFn (fun i : Fin n => q (k + i.val))))
      (natBit (carry q k))).1 = carry q (k + n) ∧
    bit ((summary (List.ofFn (fun i : Fin n => q (k + i.val))))
      (natBit (carry q k))).2 =
        wordSum (fun i => carry q (k + i + 1)) n % 2 := by
  induction n generalizing k with
  | zero =>
    have hc := carry_bounded q k (by simpa using hq) k (Nat.le_refl k)
    constructor
    · simpa only [List.ofFn_zero, summary, identityT, Nat.add_zero] using
        bit_natBit (carry q k) hc
    · rfl
  | succ n ih =>
    have hc := carry_bounded q (k + (n + 1)) hq k (by omega)
    have hc1 := carry_bounded q (k + (n + 1)) hq (k + 1) (by omega)
    have hfirst := letter_correct (q k) (natBit (carry q k)) (hq k (by omega))
    rw [bit_natBit (carry q k) hc] at hfirst
    change bit (letter (q k) (natBit (carry q k))).1 = carry q (k + 1) ∧
      bit (letter (q k) (natBit (carry q k))).2 = carry q (k + 1) at hfirst
    have hInput : (letter (q k) (natBit (carry q k))).1 =
        natBit (carry q (k + 1)) :=
      bit_injective _ _ (hfirst.1.trans (bit_natBit _ hc1).symm)
    have ht := ih (k + 1) (by intro i hi; exact hq i (by omega))
    have hl : List.ofFn (fun i : Fin (n + 1) => q (k + i.val)) =
        q k :: List.ofFn (fun i : Fin n => q (k + 1 + i.val)) := by
      rw [List.ofFn_succ]
      change q (k + 0) :: List.ofFn (fun i : Fin n => q (k + (i.val + 1))) = _
      simp only [Nat.add_zero]
      apply congrArg (fun f : Fin n → Nat => q k :: List.ofFn f)
      funext i
      congr 1
      omega
    rw [hl]
    dsimp only [summary, compose]
    rw [hInput]
    constructor
    · have hend : k + 1 + n = k + (n + 1) := by omega
      simpa only [hend] using ht.1
    · rw [bit_xor, hfirst.2, ht.2]
      have hsum :
          wordSum (fun i => carry q (k + i + 1)) (n + 1) =
          carry q (k + 1) + wordSum (fun i => carry q (k + 1 + i + 1)) n := by
        rw [wordSum_shift]
        congr 1
        apply wordSum_congr
        intro i hi
        congr 1
        omega
      rw [hsum]
      omega

theorem summary_original_carry_count (xs : List Nat)
    (hq : ∀ i, i < xs.length → xs.getD i 0 ≤ 18) :
    bit (summary xs false).2 =
      carryCount (fun i => xs.getD i 0) xs.length % 2 := by
  have h := summary_ofFn (fun i => xs.getD i 0) 0 xs.length
    (by intro i hi; exact hq i (by simpa using hi))
  have h2 := h.2
  simp only [Nat.zero_add] at h2
  rw [P196.OriginalForwardImage.ofFn_getD xs] at h2
  change bit (summary xs false).2 =
    carryCount (fun i => xs.getD i 0) xs.length % 2 at h2
  exact h2

theorem observer_center_slot (xs : List Nat) (c : Fin 11)
    (hq : ∀ i, i < width (wordOfSlot xs c) → columns (wordOfSlot xs c) i ≤ 18) :
    bit (observerBit (wordOfSlot xs c)) =
      carryCount (columns (wordOfSlot xs c)) (width (wordOfSlot xs c)) % 2 := by
  rw [observer_transform]
  exact summary_original_carry_count (coefficients (wordOfSlot xs c)) hq

/-- All-width correctness for every complete bounded word with an even center. -/
theorem observer_original_carry_count (w : Word)
    (hq : ∀ i, i < width w → columns w i ≤ 18)
    (hc : ∀ n, w.center = some n → n ≤ 18 ∧ n % 2 = 0) :
    bit (observerBit w) = carryCount (columns w) (width w) % 2 := by
  rcases w with ⟨xs, c⟩
  cases c with
  | none =>
    exact observer_center_slot xs 0 hq
  | some n =>
    have hn := hc n rfl
    let s : Fin 11 := ⟨n / 2 + 1, by omega⟩
    have hw : wordOfSlot xs s = (⟨xs, some n⟩ : Word) := by
      change (⟨xs, if n / 2 + 1 = 0 then none
        else some (2 * (n / 2 + 1 - 1))⟩ : Word) = _
      have hz : n / 2 + 1 ≠ 0 := by omega
      rw [if_neg hz]
      have he : 2 * (n / 2 + 1 - 1) = n := by omega
      rw [he]
    rw [← hw] at hq ⊢
    exact observer_center_slot xs s hq

#print axioms observer_transform
#print axioms summary_original_carry_count
#print axioms observer_center_slot
#print axioms observer_original_carry_count

end Agent107.FoldedTransducer.CarryParityFactor
