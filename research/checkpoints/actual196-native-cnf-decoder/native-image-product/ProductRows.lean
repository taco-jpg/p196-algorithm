import ImageRenewal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace ProductTest
variable {N K : Nat}
private theorem out_lt (i q : Nat) (hi : i < 45) (hq : q < 19) (r : Nat × Nat)
    (hr : r ∈ stepRows i q) : r.2 < 19 := by
  obtain ⟨_,s,hs,ht,ho⟩ := native_step_rows_sound i q hi hq r hr
  let e : Table.Edge := ⟨s,q,r.2,regularView r.1⟩
  exact edge_output_lt e ((Table.edge_mem_iff _ _ _ _).mpr
    ⟨native_views_mem i hi s hs, ht, ho⟩)
private theorem finish_extra_lt (i z : Nat) (hi : i < 45) (hz : z < 11) (r : FinishRow)
    (hr : r ∈ finishRows i z) (o : Nat) (ho : r.extra = some o) : o < 19 := by
  obtain ⟨_,s,hs,ht,he,hc⟩ := native_finish_rows_sound i z hi hz r hr
  let t : Table.TerminalRow := ⟨s,slotCenter z,r.extra,slotCenter r.slot⟩
  exact terminal_extra_lt t ((Table.terminal_mem_iff _ _ _ _).mpr
    ⟨native_views_mem i hi s hs, ht, he, hc⟩) o ho
theorem move_lt (M : DFA N) (o : Nat) (u v : Node N) (h : move M o u v = true) : o < 19 := by
  cases u with
  | extra => simp [move] at h
  | seven => simp [move] at h
  | row i a =>
    cases v with
    | row j b =>
      obtain ⟨q,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨_,hr⟩ : M.step a q.val = b ∧ (j.val,o) ∈ stepRows i.val q.val := of_decide_eq_true hh
      exact out_lt i.val q.val i.isLt q.isLt (j.val,o) hr
    | seven =>
      have hh : i.val = 0 ∧ o = 7 := of_decide_eq_true h
      omega
    | extra =>
      obtain ⟨z,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨_,hf⟩ := Bool.and_eq_true_iff.mp hh
      obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hf
      have he' : r.extra = some o ∧ slotCenter r.slot = none := of_decide_eq_true he
      exact finish_extra_lt i.val z.val i.isLt z.isLt r hr o he'.1
theorem stop_valid (M : DFA N) (c : Option Nat) (u : Node N) (h : stop M c u = true) : CenterValid c := by
  cases u with
  | extra =>
    have he : c = none := of_decide_eq_true h
    subst c
    decide
  | seven =>
    have he : c = some 18 := of_decide_eq_true h
    subst c
    decide
  | row i a =>
    obtain ⟨z,_,hh⟩ := List.any_eq_true.mp h
    obtain ⟨_,hf⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hf
    have he' : r.extra = none ∧ slotCenter r.slot = c := of_decide_eq_true he
    rw [←he'.2]
    exact decodeCenter_valid ⟨r.slot,(native_finish_rows_sound i.val z.val i.isLt z.isLt r hr).1⟩
abbrev Cell (N K : Nat) := Node N × Fin K
def cells (N K : Nat) : List (Cell N K) :=
  (nodes N).flatMap fun u => (List.finRange K).map fun a => (u,a)
theorem all_cells (p : Cell N K) : p ∈ cells N K :=
  List.mem_flatMap.mpr ⟨p.1,all_nodes _,List.mem_map.mpr ⟨p.2,inRange _,rfl⟩⟩
theorem cell_count (N K : Nat) : (cells N K).length = (45*N+2)*K := by
  have h (xs : List (Node N)) :
      (xs.flatMap fun u => (List.finRange K).map fun a => (u,a)).length = xs.length*K := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [cells,h,node_count]
def origin (M : DFA N) (P : DFA K) : Cell N K := (.row 0 M.start,P.start)
def edge (M : DFA N) (P : DFA K) (a b : Cell N K) : Bool :=
  (List.finRange 19).any fun q => move M q.val a.1 b.1 && decide (P.step a.2 q.val = b.2)
theorem edge_iff (M : DFA N) (P : DFA K) (a b : Cell N K) :
    edge M P a b = true ↔ ∃ q, move M q a.1 b.1 = true ∧ P.step a.2 q = b.2 := by
  constructor
  · intro h
    obtain ⟨q,_,hh⟩ := List.any_eq_true.mp h
    obtain ⟨hm,he⟩ := Bool.and_eq_true_iff.mp hh
    exact ⟨q.val,hm,of_decide_eq_true he⟩
  · rintro ⟨q,hm,he⟩
    exact List.any_eq_true.mpr ⟨⟨q,move_lt _ _ _ _ hm⟩,inRange _,
      Bool.and_eq_true_iff.mpr ⟨hm,decide_eq_true he⟩⟩
def clash (M : DFA N) (P : DFA K) (a : Cell N K) : Bool :=
  (List.finRange 11).any fun z => stop M (slotCenter z.val) a.1 && !(P.final a.2 (slotCenter z.val))
theorem clash_iff (M : DFA N) (P : DFA K) (a : Cell N K) :
    clash M P a = true ↔ ∃ c, stop M c a.1 = true ∧ P.final a.2 c = false := by
  constructor
  · intro h
    obtain ⟨z,_,hh⟩ := List.any_eq_true.mp h
    obtain ⟨hs,hf⟩ := Bool.and_eq_true_iff.mp hh
    exact ⟨_,hs,by simpa using hf⟩
  · rintro ⟨c,hs,hf⟩
    let z : Fin 11 := ⟨centerCode c,centerCode_lt c (stop_valid M c a.1 hs)⟩
    have he : slotCenter z.val = c := slot_code c (stop_valid M c a.1 hs)
    refine List.any_eq_true.mpr ⟨z,inRange _,?_⟩
    rw [he,hs,hf]
    rfl
inductive Reached (M : DFA N) (P : DFA K) : Cell N K → Prop
  | init : Reached M P (origin M P)
  | next {a b : Cell N K} : Reached M P a → edge M P a b = true → Reached M P b
theorem reached_bad_counterword (M : DFA N) (P : DFA K) (a : Cell N K)
    (h : Reached M P a) (xs : List Nat) (c : Option Nat)
    (ht : Tail M a.1 xs c) (hf : P.final (P.run a.2 xs) c = false) :
    ∃ w, (image M).accepts w ∧ ¬ P.accepts w := by
  induction h generalizing xs with
  | init =>
    refine ⟨⟨xs,c⟩,(accepts_iff M _).2 ht,?_⟩
    intro hh
    change P.final (P.run P.start xs) c = true at hh
    change P.final (P.run P.start xs) c = false at hf
    rw [hf] at hh
    contradiction
  | next ha he ih =>
    obtain ⟨q,hm,hq⟩ := (edge_iff M P _ _).1 he
    apply ih (q::xs) ⟨_,hm,ht⟩
    rwa [DFA.run_cons,hq]
theorem no_clash_tail (M : DFA N) (P : DFA K)
    (h : ∀ a, Reached M P a → clash M P a = false)
    (a : Cell N K) (ha : Reached M P a) (xs : List Nat) (c : Option Nat)
    (ht : Tail M a.1 xs c) : P.final (P.run a.2 xs) c = true := by
  induction xs generalizing a with
  | nil =>
    rw [DFA.run_nil]
    cases hf : P.final a.2 c with
    | true => rfl
    | false =>
      have hh := (clash_iff M P a).2 ⟨c,ht,hf⟩
      rw [h a ha] at hh
      contradiction
  | cons q qs ih =>
    obtain ⟨v,hm,ht⟩ := ht
    let b : Cell N K := (v,P.step a.2 q)
    have he : edge M P a b = true := (edge_iff M P _ _).2 ⟨q,hm,rfl⟩
    exact ih b (Reached.next ha he) ht
theorem includes_iff_no_clash (M : DFA N) (P : DFA K) :
    Includes (image M) P ↔ ∀ a, Reached M P a → clash M P a = false := by
  constructor
  · intro h a ha
    cases he : clash M P a with
    | false => rfl
    | true =>
      obtain ⟨c,hs,hf⟩ := (clash_iff M P a).1 he
      obtain ⟨w,hm,hn⟩ := reached_bad_counterword M P a ha [] c hs hf
      exact False.elim (hn (h w hm))
  · intro h w hw
    exact no_clash_tail M P h (origin M P) Reached.init w.pairs w.center ((accepts_iff M w).1 hw)
#print axioms move_lt
#print axioms stop_valid
#print axioms all_cells
#print axioms cell_count
#print axioms edge_iff
#print axioms clash_iff
#print axioms reached_bad_counterword
#print axioms no_clash_tail
#print axioms includes_iff_no_clash
end ProductTest
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
