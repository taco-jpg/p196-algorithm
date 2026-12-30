import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A backward language certificate for the *original* Agent107 folded transducer.
Each row names a transducer state, a state of the requested output language,
and either a state of the proposed input language or zero (a dead row).
An accepting suffix can never traverse a dead row. In particular the forward
check need not demand an input edge for a spurious choice of high carry.
-/
set_option autoImplicit false
namespace DecimalFam5
open Agent107.FoldedTransducer FoldedDecimal

structure Machine where
  edge : Nat → Nat → Nat
  final : Nat → Option Nat → Bool

def Machine.read (m : Machine) : Nat → List Nat → Option Nat → Bool
  | i, [], c => m.final i c
  | i, a :: l, c => m.edge i a != 0 && m.read (m.edge i a) l c

def Machine.accepts (m : Machine) (w : Word) : Prop :=
  m.read 1 w.pairs w.center = true

structure Row where
  st : State
  dst : Nat
  src : Nat
  deriving Repr

def terminalOK (m n : Machine) (r : Row) (c : Option Nat) : Bool :=
  if Terminal r.st c then
    !(m.read r.dst (terminalExtra r.st c).toList (terminalCenter r.st c))
      || (r.src != 0 && n.final r.src c)
  else true

def follows (n : Machine) (r : Row) (a z j : Nat) (v : Row) : Bool :=
  decide (v.st = nextState r.st a z) && v.dst == j &&
    (v.src == 0 || (r.src != 0 && v.src == n.edge r.src a))

def edgeOK (m n : Machine) (rs : List Row) (r : Row) (a z : Nat) : Bool :=
  if Transition r.st a (nextState r.st a z) then
    let j := m.edge r.dst (emit r.st a z)
    j == 0 || rs.any (follows n r a z j)
  else true

def rowOK (m n : Machine) (rs : List Row) (r : Row) : Bool :=
  (none :: (List.range 19).map some).all (terminalOK m n r) &&
    (List.range 19).all (fun a => (List.range 2).all (edgeOK m n rs r a))

def initialOK (rs : List Row) (b : Nat) : Bool :=
  rs.any (fun r => decide (r.st = initial b) && r.dst == 1 &&
    (r.src == 0 || r.src == 1))

def checked (m n : Machine) (rs : List Row) : Bool :=
  (List.range 2).all (initialOK rs) && rs.all (rowOK m n rs)

private theorem center_mem {s : State} {c : Option Nat} (ht : Terminal s c) :
    c ∈ none :: (List.range 19).map some := by
  cases c with
  | none => simp
  | some a =>
      have h : a ≤ 18 := ht.2.1
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩))

private theorem finish {m n : Machine} {rs : List Row} {r : Row} {c : Option Nat}
    (hok : rowOK m n rs r = true) (ht : Terminal r.st c)
    (ha : m.read r.dst (terminalExtra r.st c).toList (terminalCenter r.st c) = true) :
    r.src ≠ 0 ∧ n.final r.src c = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hok).1 c (center_mem ht)
  simpa [terminalOK, ht, ha] using h

private theorem follow {m n : Machine} {rs : List Row} {r : Row} {a : Nat} {t : State}
    (hok : rowOK m n rs r = true) (ht : Transition r.st a t)
    (ha : m.edge r.dst (emit r.st a t.high) ≠ 0) :
    ∃ v ∈ rs, v.st = t ∧ v.dst = m.edge r.dst (emit r.st a t.high) ∧
      (v.src = 0 ∨ (r.src ≠ 0 ∧ v.src = n.edge r.src a)) := by
  have hb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hok).2 a
    (List.mem_range.mpr (by have := ht.1; omega))
  have h := List.all_eq_true.mp hb t.high
    (List.mem_range.mpr (by have := ht.2.2.1; omega))
  have he : t = nextState r.st a t.high := ht.2.2.2.2
  have ht' : Transition r.st a (nextState r.st a t.high) := by rw [← he]; exact ht
  simp only [edgeOK, if_pos ht', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨v, hv, hv'⟩ := List.any_eq_true.mp (h.resolve_left ha)
  simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne] at hv'
  exact ⟨v, hv, hv'.1.1.trans he.symm, hv'.1.2, hv'.2⟩

def letters (k : Nat) (q : Nat → Nat) : List Nat :=
  List.ofFn fun i : Fin k => q i.val

def produced (k : Nat) (p : Nat → State) (q : Nat → Nat) (c : Option Nat) : List Nat :=
  letters k (fun i => emit (p i) (q i) (p (i+1)).high) ++ (terminalExtra (p k) c).toList

private theorem descend {m n : Machine} {rs : List Row}
    (hc : checked m n rs = true) (k : Nat) (q : Nat → Nat) (p : Nat → State)
    (c : Option Nat) (hpath : ∀ i < k, Transition (p i) (q i) (p (i+1)))
    (hend : Terminal (p k) c) (r : Row) (hr : r ∈ rs) (hs : r.st = p 0)
    (ha : m.read r.dst (produced k p q c) (terminalCenter (p k) c) = true) :
    r.src ≠ 0 ∧ n.read r.src (letters k q) c = true := by
  induction k generalizing p q r with
  | zero =>
      have hok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 r hr
      rw [← hs] at hend
      simp only [produced, letters, List.ofFn_zero, List.nil_append, ← hs] at ha
      simpa only [letters, List.ofFn_zero, Machine.read] using finish hok hend ha
  | succ k ih =>
      have hok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 r hr
      have h0 := hpath 0 (by omega)
      rw [← hs] at h0
      simp only [produced, letters, List.ofFn_succ, List.cons_append, Machine.read,
        Bool.and_eq_true, bne_iff_ne, Fin.val_zero, ← hs] at ha
      obtain ⟨v, hv, hvp, hvd, hvi⟩ := follow hok h0 ha.1
      have tail := ih (fun j => q (j+1)) (fun j => p (j+1))
        (fun i hi => hpath (i+1) (by omega)) hend v hv hvp (by rw [hvd]; exact ha.2)
      obtain ⟨hn, he⟩ := hvi.resolve_left tail.1
      refine ⟨hn, ?_⟩
      simp only [letters, List.ofFn_succ, Fin.val_zero, Machine.read, Bool.and_eq_true,
        bne_iff_ne, ← he]
      exact tail

/-- A successful certificate transports a full accepted word backwards over one
actual step, including the exact optional center and shifted high output. -/
theorem backward {m n : Machine} {rs : List Row} (hc : checked m n rs = true)
    {L : Nat} {q : Nat → Nat} (had : Admissible L q)
    (ha : m.accepts (foldPrefix (nextWidth q L) (nextColumns q L))) :
    n.accepts (foldPrefix L q) := by
  rw [← actual_output L q had] at ha
  obtain ⟨⟨b,hb,h0⟩, hp, he⟩ := actual_accepts L q had
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 b
    (List.mem_range.mpr (by omega))
  obtain ⟨r,hr,hh⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hh
  have hrun := descend hc (L/2) q (actualState L q) (inputCenter L q)
    hp he r hr (hh.1.1.trans h0.symm) (by rw [hh.1.2]; exact ha)
  rw [hh.2.resolve_left hrun.1] at hrun
  exact hrun.2

#print axioms backward
end DecimalFam5
