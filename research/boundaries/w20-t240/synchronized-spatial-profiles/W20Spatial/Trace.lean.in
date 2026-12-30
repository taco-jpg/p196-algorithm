import W20Spatial.Edge

/-!
A column is one function of all 240 times. A transition reads the next
coefficient from this very column, with time 239 followed by time 0.
Converting a trace to rows or back preserves the complete table.
-/
namespace W20Spatial
open W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Time := Fin 240
abbrev Column := Time → Nat
abbrev Profile := Time → Port
def tick (i : Time) : Time := ⟨(i.val + 1) % 240, Nat.mod_lt _ (by decide)⟩

def Link (p : Profile) (x : Column) (q : Profile) : Prop :=
  ∀ i, Step i.val (p i) (x i) (x (tick i)) (q i)

def Trace : List Column → Profile → Prop
  | [], p => ∀ i, Right i.val (p i)
  | x::xs, p => ∃ q, Link p x q ∧ Trace xs q

def Accept (cs : List Column) : Prop :=
  0 < cs.length ∧ ∃ p, (∀ i, Left i.val (p i)) ∧ Trace cs p

def row (cs : List Column) (i : Time) : List Nat := cs.map (fun x => x i)
def table (cs : List Column) : List (List Nat) := List.ofFn (row cs)

def columns (w : Nat) (rows : List (List Nat)) : List Column :=
  List.ofFn (fun j : Fin w => fun i : Time => (rows.getD i.val []).getD j.val 0)

theorem trace_iff (cs : List Column) (p : Profile) :
    Trace cs p ↔ ∀ i, Word i.val (p i) (row cs i) (row cs (tick i)) := by
  induction cs generalizing p with
  | nil => simp only [Trace,row,List.map_nil,word_nil]
  | cons x xs ih =>
    change (∃ q, Link p x q ∧ Trace xs q) ↔
      ∀ i, Word i.val (p i) (x i :: row xs i) (x (tick i) :: row xs (tick i))
    constructor
    · rintro ⟨q,hq,ht⟩ i
      exact (word_cons ..).mpr ⟨q i,hq i,(ih q).mp ht i⟩
    · intro h
      have sel := fun i => (word_cons ..).mp (h i)
      let q := fun i => Classical.choose (sel i)
      exact ⟨q,fun i => (Classical.choose_spec (sel i)).1,
        (ih q).mpr (fun i => (Classical.choose_spec (sel i)).2)⟩

theorem table_at (cs : List Column) (i : Time) :
    (table cs).getD i.val [] = row cs i := by
  have hi : i.val < (table cs).length := by rw [table,List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_ofFn hi

private theorem row_length (cs : List Column) (i : Time) : (row cs i).length = cs.length :=
  List.length_map _

private theorem edge_table (cs : List Column) (i : Time) :
    edgeB cs.length i.val ((table cs).getD i.val [])
      ((table cs).getD ((i.val+1)%240) []) = true ↔
      0 < cs.length ∧ ∃ p, Left i.val p ∧ Word i.val p (row cs i) (row cs (tick i)) := by
  rw [table_at, show (i.val+1)%240 = (tick i).val by rfl, table_at, edge_iff]
  simp only [row_length, true_and]

/-- There is no independently chosen word at the next temporal edge. -/
theorem caps_table_iff (cs : List Column) :
    capsB cs.length (table cs) = true ↔ Accept cs := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨_,h⟩
    have h' := fun i : Time => (edge_table cs i).mp (h i.val i.isLt)
    let p := fun i => Classical.choose (h' i).2
    exact ⟨(h' 0).1,p,fun i => (Classical.choose_spec (h' i).2).1,
      (trace_iff cs p).mpr (fun i => (Classical.choose_spec (h' i).2).2)⟩
  · rintro ⟨hw,p,hp,h⟩
    refine ⟨List.length_ofFn,?_⟩
    intro t ht
    let i : Time := ⟨t,ht⟩
    exact (edge_table cs i).mpr ⟨hw,p i,hp i,(trace_iff cs p).mp h i⟩

theorem columns_length (w : Nat) (rows : List (List Nat)) : (columns w rows).length = w :=
  List.length_ofFn

/-- Exact readback, including every boundary coefficient of every supplied row. -/
theorem table_columns (w : Nat) (rows : List (List Nat)) (h : capsB w rows = true) :
    table (columns w rows) = rows := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  apply List.ext_getElem (List.length_ofFn.trans h.1.symm)
  intro i hi hj
  have hit : i < 240 := by rwa [← h.1]
  have hw : (rows.getD i []).length = w := ((edge_iff ..).mp (h.2 i hit)).2.1
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at hw
  rw [List.getElem_ofFn]
  unfold row
  apply List.ext_getElem ((List.length_map _).trans ((columns_length w rows).trans hw.symm))
  intro j hj' hj''
  rw [List.getElem_map]
  unfold columns
  rw [List.getElem_ofFn]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj'',Option.getD_some]

theorem caps_iff (w : Nat) (rows : List (List Nat)) :
    capsB w rows = true ↔ table (columns w rows) = rows ∧ Accept (columns w rows) := by
  rw [← caps_table_iff, columns_length]
  constructor
  · intro h
    have ht := table_columns w rows h
    exact ⟨ht,ht.symm ▸ h⟩
  · rintro ⟨ht,h⟩
    rwa [ht] at h

theorem construction_iff :
    Construction ↔ ∃ cs, 23 ≤ cs.length ∧ Accept cs := by
  constructor
  · rintro ⟨w,rows,hw,h⟩
    exact ⟨columns w rows,by rwa [columns_length],((caps_iff ..).mp h).2⟩
  · rintro ⟨cs,hw,h⟩
    exact ⟨cs.length,table cs,hw,(caps_table_iff cs).mpr h⟩

end W20Spatial
