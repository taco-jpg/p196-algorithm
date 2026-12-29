import MixedOldReuse
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Concrete finite row tables use a sorted duplicate-free list. Only
    membership matters in the already verified HeadObs semantic engine. -/
def orderedInsertUnique {A : Type} [DecidableEq A] (key : A → Nat) (a : A) : List A → List A
  | [] => [a]
  | b::bs => if a=b then b::bs else if key a≤key b then a::b::bs else b::orderedInsertUnique key a bs

theorem orderedInsertUnique_mem {A : Type} [DecidableEq A] (key : A → Nat) (a x : A) (xs : List A) :
    x∈orderedInsertUnique key a xs ↔ x=a ∨ x∈xs := by
  induction xs with
  | nil => simp [orderedInsertUnique]
  | cons b bs ih =>
    unfold orderedInsertUnique
    split
    next h => subst a; simp
    next _ =>
      split
      · simp
      · simp only [List.mem_cons,ih]
        exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))),
               fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))⟩

def canonicalList {A : Type} [DecidableEq A] (key : A → Nat) : List A → List A
  | [] => []
  | a::as => orderedInsertUnique key a (canonicalList key as)

theorem canonicalList_mem {A : Type} [DecidableEq A] (key : A → Nat) (a : A) (xs : List A) :
    a∈canonicalList key xs ↔ a∈xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [canonicalList,orderedInsertUnique_mem,ih,List.mem_cons]

def headKey (h : Option Nat) : Nat := match h with | none => 0 | some n => n+1
abbrev ConcreteHeadRow := Nat × Option Nat
def headRowKey (a : ConcreteHeadRow) : Nat := a.1*20+headKey a.2

def canonicalHeadMove (S : List ConcreteHeadRow) (q : Nat) : List ConcreteHeadRow :=
  canonicalList headRowKey (S.flatMap (fun a => rowMove headObs a q))

def canonicalHeadFinish (S : List ConcreteHeadRow) (c : Option Nat) : List (Option Nat) :=
  canonicalList headKey (S.flatMap (fun a => rowFinish headObs a c))

variable {R : Nat}
/-- Exact concrete table for preObs headObs, up to harmless row-list
    multiplicity. No arbitrary-depth or alternative physical semantics. -/
structure Head1Rows (D : DFA R) where
  rows : Fin R → List ConcreteHeadRow
  initial : rows D.start=[(0,none)]
  exact : ∀ a q, rows (D.step a q)=canonicalHeadMove (rows a) q

theorem head1_rows_run (D : DFA R) (T : Head1Rows D) (a : Fin R)
    (S : List ConcreteHeadRow) (hS : ∀ x, x∈T.rows a ↔ x∈S)
    (xs : List Nat) (z : ConcreteHeadRow) :
    z∈T.rows (D.run a xs) ↔ z∈obsRun obs1 S xs := by
  induction xs generalizing a S with
  | nil => exact hS z
  | cons q qs ih =>
    rw [DFA.run_cons]
    change z∈T.rows (D.run (D.step a q) qs) ↔ z∈obsRun obs1 (S.flatMap (fun a => rowMove headObs a q)) qs
    apply ih
    intro y
    rw [T.exact,canonicalHeadMove,canonicalList_mem]
    simp only [List.mem_flatMap]
    exact exists_congr (fun x => and_congr (hS x) Iff.rfl)

theorem head1_rows_seen (D : DFA R) (T : Head1Rows D) (xs : List Nat) (z : ConcreteHeadRow) :
    z∈T.rows (D.run D.start xs) ↔ z∈seen obs1 xs :=
  head1_rows_run D T D.start [(0,none)] (fun x => by rw [T.initial]) xs z

theorem head1_rows_finish (D : DFA R) (T : Head1Rows D) (w : Word) (h : Option Nat) :
    h∈canonicalHeadFinish (T.rows (D.run D.start w.pairs)) w.center ↔ h∈Heads obs1 w := by
  rw [canonicalHeadFinish,canonicalList_mem]
  change h∈(T.rows (D.run D.start w.pairs)).flatMap (fun a => rowFinish headObs a w.center) ↔
    h∈(seen obs1 w.pairs).flatMap (fun a => rowFinish headObs a w.center)
  simp only [List.mem_flatMap]
  exact exists_congr (fun a => and_congr (head1_rows_seen D T w.pairs a) Iff.rfl)

#print axioms orderedInsertUnique_mem
#print axioms canonicalList_mem
#print axioms head1_rows_run
#print axioms head1_rows_seen
#print axioms head1_rows_finish
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
