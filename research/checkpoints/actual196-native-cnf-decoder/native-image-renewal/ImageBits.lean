import NativeReverse

/-! A subset machine for the literal seed and all physical images.
The finite state indices encode masks directly. No list of subsets is built. -/

namespace Agent104.DFASafety.NativeCNF.Reverse
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
open Std.Sat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Renewal
variable {N : Nat}

inductive Node (N : Nat) where
  | row (i : Fin 45) (a : Fin N)
  | extra
  | seven
  deriving DecidableEq, Repr

def nodes (N : Nat) : List (Node N) :=
  .extra :: .seven :: (List.finRange 45).flatMap fun i =>
    (List.finRange N).map (Node.row i)

theorem inRange {k : Nat} (a : Fin k) : a ∈ List.finRange k :=
  List.mem_ofFn.mpr ⟨a,rfl⟩

theorem all_nodes (u : Node N) : u ∈ nodes N := by
  cases u with
  | row i a =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i,inRange _,List.mem_map.mpr ⟨a,inRange _,rfl⟩⟩))
  | extra => exact List.mem_cons_self
  | seven => exact List.mem_cons_of_mem _ List.mem_cons_self

theorem node_count (N : Nat) : (nodes N).length = 45 * N + 2 := by
  have h (xs : List (Fin 45)) :
      (xs.flatMap fun i => (List.finRange N).map (Node.row i)).length = xs.length * N := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [nodes,h]

def bits (P : Node N → Bool) : List (Node N) → Nat
  | [] => 0
  | a :: xs => 2 * bits P xs + if P a then 1 else 0

def readBit (u : Node N) : List (Node N) → Nat → Bool
  | [], _ => false
  | a :: xs, k => (decide (u = a) && decide (k%2=1)) || readBit u xs (k/2)

theorem bits_lt (P : Node N → Bool) (xs : List (Node N)) :
    bits P xs < 2^xs.length := by
  induction xs with
  | nil => simp [bits]
  | cons a xs ih =>
    simp only [bits,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem read_bits (u : Node N) (P : Node N → Bool) (xs : List (Node N)) :
    readBit u xs (bits P xs) = true ↔ u ∈ xs ∧ P u = true := by
  induction xs with
  | nil => simp [bits,readBit]
  | cons a xs ih =>
    simp only [bits,readBit]
    have h (k : Nat) (t : Bool) : (2*k+(if t then 1 else 0))/2 = k := by
      cases t <;> simp <;> omega
    rw [h]
    by_cases hu : u = a
    · subst a
      rw [Bool.or_eq_true, Bool.and_eq_true, ih]
      by_cases hv : P u = true <;> simp [hv] <;> omega
    · simp [hu,ih]

def count (N : Nat) := 2^(45*N+2) + 1

def index (P : Node N → Bool) : Fin (count N) :=
  ⟨bits P (nodes N) + 1,Nat.succ_lt_succ (by rw [← node_count]; exact bits_lt _ _)⟩

def read (M : DFA N) (s : Fin (count N)) (u : Node N) :=
  if s.val = 0 then decide (u = .row 0 M.start)
  else readBit u (nodes N) (s.val-1)

theorem read_index (M : DFA N) (P : Node N → Bool) (u : Node N) :
    read M (index P) u = P u := by
  apply Bool.eq_iff_iff.mpr
  simp [read,index,read_bits,all_nodes]

def finish (M : DFA N) (i : Fin 45) (a : Fin N)
    (e c : Option Nat) : Bool :=
  (List.finRange 11).any fun z => M.final a (slotCenter z.val) &&
    (finishRows i.val z.val).any fun r =>
      decide (r.extra = e ∧ slotCenter r.slot = c)

def move (M : DFA N) (o : Nat) : Node N → Node N → Bool
  | .row i a,.row j b =>
    (List.finRange 19).any fun q =>
      decide (M.step a q.val = b ∧ (j.val,o) ∈ stepRows i.val q.val)
  | .row i a,.extra => finish M i a (some o) none
  | .row i _,.seven => decide (i.val = 0 ∧ o = 7)
  | _,_ => false

def stop (M : DFA N) (c : Option Nat) : Node N → Bool
  | .row i a => finish M i a none c
  | .extra => decide (c = none)
  | .seven => decide (c = some 18)

def next (M : DFA N) (s : Fin (count N)) (o : Nat) (v : Node N) :=
  (nodes N).any fun u => read M s u && move M o u v

def image (M : DFA N) : DFA (count N) where
  positive := Nat.succ_pos _
  step s o := index (next M s o)
  final s c := (nodes N).any fun u => read M s u && stop M c u

def Tail (M : DFA N) : Node N → List Nat → Option Nat → Prop
  | u, [], c => stop M c u = true
  | u, o::os, c => ∃ v, move M o u v = true ∧ Tail M v os c

theorem run_iff (M : DFA N) (s : Fin (count N)) (xs : List Nat) (c : Option Nat) :
    (image M).final ((image M).run s xs) c = true ↔
      ∃ u, read M s u = true ∧ Tail M u xs c := by
  induction xs generalizing s with
  | nil =>
    simp only [DFA.run_nil,image,Tail,List.any_eq_true,Bool.and_eq_true]
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,all_nodes u,h⟩⟩
  | cons o os ih =>
    rw [DFA.run_cons,ih]
    change (∃ v, read M (index (next M s o)) v = true ∧ Tail M v os c) ↔ _
    simp only [read_index,next,List.any_eq_true,Bool.and_eq_true,Tail]
    constructor
    · rintro ⟨v,⟨u,_,hr,hm⟩,ht⟩
      exact ⟨u,hr,v,hm,ht⟩
    · rintro ⟨u,hr,v,hm,ht⟩
      exact ⟨v,⟨u,all_nodes u,hr,hm⟩,ht⟩

theorem accepts_iff (M : DFA N) (w : Word) :
    (image M).accepts w ↔ Tail M (.row 0 M.start) w.pairs w.center := by
  unfold DFA.accepts
  rw [run_iff]
  simp [read,DFA.start]

end Renewal

end Agent104.DFASafety.NativeCNF.Reverse
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.all_nodes
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.node_count
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.bits_lt
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.read_bits
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.read_index
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.run_iff
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.accepts_iff
