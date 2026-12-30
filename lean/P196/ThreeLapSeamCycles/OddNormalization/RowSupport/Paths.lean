import P196.ThreeLapSeamCycles.OddNormalization.CellJoin.Basic

/-! Exact path support for a layered row relation. No construction branch
or boundary carry is supplied by this generic algorithm. -/
namespace N228OddRowSupport
set_option Elab.async false
set_option maxHeartbeats 4000000

universe u v
variable {α : Type u} {σ : Type v}

def RowPath (source target : α → σ) : List (List α) → σ → σ → Prop
  | [], s, t => s=t
  | rows::rest, s, t => ∃ r, r∈rows ∧ source r=s ∧ RowPath source target rest (target r) t

section Algorithm
variable [DecidableEq σ] (source target : α → σ)

def advance (rows : List α) (states : List σ) : List σ :=
  (rows.filter (fun r => decide (source r∈states))).map target

def retreat (rows : List α) (states : List σ) : List σ :=
  (rows.filter (fun r => decide (target r∈states))).map source

def forward : List (List α) → List σ → List σ
  | [], states => states
  | rows::rest, states => forward rest (advance source target rows states)

def backward : List (List α) → List σ → List σ
  | [], states => states
  | rows::rest, states => retreat source target rows (backward rest states)

theorem mem_advance (rows : List α) (states : List σ) (t : σ) :
    t∈advance source target rows states ↔
      ∃ r, r∈rows ∧ source r∈states ∧ target r=t := by
  simp [advance,and_assoc]

theorem mem_retreat (rows : List α) (states : List σ) (s : σ) :
    s∈retreat source target rows states ↔
      ∃ r, r∈rows ∧ target r∈states ∧ source r=s := by
  simp [retreat,and_assoc]

/-- Forward states retain exactly the paths from the given boundary set. -/
theorem mem_forward (layers : List (List α)) (starts : List σ) (t : σ) :
    t∈forward source target layers starts ↔
      ∃ s, s∈starts ∧ RowPath source target layers s t := by
  induction layers generalizing starts with
  | nil => simp [forward,RowPath]
  | cons rows rest ih =>
    rw [forward,ih]
    constructor
    · rintro ⟨u,hu,hp⟩
      obtain ⟨r,hr,hs,hd⟩ := (mem_advance source target rows starts u).mp hu
      subst u
      exact ⟨source r,hs,r,hr,rfl,hp⟩
    · rintro ⟨s,hs,r,hr,he,hp⟩
      refine ⟨target r,?_,hp⟩
      exact (mem_advance source target rows starts (target r)).mpr
        ⟨r,hr,by simpa only [he] using hs,rfl⟩

/-- Backward states retain exactly the paths into the given boundary set. -/
theorem mem_backward (layers : List (List α)) (ends : List σ) (s : σ) :
    s∈backward source target layers ends ↔
      ∃ t, t∈ends ∧ RowPath source target layers s t := by
  induction layers generalizing s with
  | nil => simp [backward,RowPath,eq_comm]
  | cons rows rest ih =>
    rw [backward,mem_retreat]
    constructor
    · rintro ⟨r,hr,ht,he⟩
      obtain ⟨t,ht,hp⟩ := (ih (target r)).mp ht
      exact ⟨t,ht,r,hr,he,hp⟩
    · rintro ⟨t,ht,r,hr,he,hp⟩
      exact ⟨r,hr,(ih (target r)).mpr ⟨t,ht,hp⟩,he⟩

def supportedRows (before : List (List α)) (rows : List α)
    (after : List (List α)) (starts ends : List σ) : List α :=
  rows.filter fun r => decide
    (source r∈forward source target before starts ∧
     target r∈backward source target after ends)

/-- A retained row has a compatible complete prefix and complete suffix,
with the selected row's two states shared rather than independently projected. -/
theorem mem_supportedRows (before : List (List α)) (rows : List α)
    (after : List (List α)) (starts ends : List σ) (r : α) :
    r∈supportedRows source target before rows after starts ends ↔
      r∈rows ∧ ∃ s, s∈starts ∧ ∃ t, t∈ends ∧
        RowPath source target before s (source r) ∧
        RowPath source target after (target r) t := by
  simp only [supportedRows,List.mem_filter,decide_eq_true_eq,
    mem_forward,mem_backward]
  constructor
  · rintro ⟨hr,⟨s,hs,hp⟩,⟨t,ht,hq⟩⟩
    exact ⟨hr,s,hs,t,ht,hp,hq⟩
  · rintro ⟨hr,s,hs,t,ht,hp,hq⟩
    exact ⟨hr,⟨s,hs,hp⟩,⟨t,ht,hq⟩⟩

theorem retain_supported_value (before : List (List α)) (rows : List α)
    (after : List (List α)) (starts ends : List σ) (r : α)
    {β : Type} (value : α → β)
    (hr : r∈rows) (s t : σ) (hs : s∈starts) (ht : t∈ends)
    (hp : RowPath source target before s (source r))
    (hq : RowPath source target after (target r) t) :
    value r∈(supportedRows source target before rows after starts ends).map value := by
  exact List.mem_map.mpr ⟨r,(mem_supportedRows source target before rows after starts ends r).mpr
    ⟨hr,s,hs,t,ht,hp,hq⟩,rfl⟩
end Algorithm

def chainLayers (allowed : Nat → List α) : Nat → Nat → List (List α)
  | _, 0 => []
  | first, n+1 => allowed first :: chainLayers allowed (first+1) n

/-- Any concrete assignment through the same successive states survives
the abstract path check, for every number of columns. -/
theorem actual_chain_path (source target : α → σ) (allowed : Nat → List α)
    (row : Nat → α) (state : Nat → σ) (first n : Nat)
    (hr : ∀ j, j<n → row (first+j)∈allowed (first+j))
    (hs : ∀ j, j<n → source (row (first+j))=state (first+j))
    (ht : ∀ j, j<n → target (row (first+j))=state (first+j+1)) :
    RowPath source target (chainLayers allowed first n) (state first) (state (first+n)) := by
  induction n generalizing first with
  | zero => simp [chainLayers,RowPath]
  | succ n ih =>
    refine ⟨row first,by simpa only [Nat.add_zero] using hr 0 (by omega),
      by simpa only [Nat.add_zero] using hs 0 (by omega),?_⟩
    have hx := ht 0 (by omega)
    simp only [Nat.add_zero] at hx
    rw [hx]
    have hp := ih (first+1)
      (fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hr (j+1) (by omega))
      (fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hs (j+1) (by omega))
      (fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using ht (j+1) (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using hp

#print axioms mem_forward
#print axioms mem_backward
#print axioms mem_supportedRows
#print axioms retain_supported_value
#print axioms actual_chain_path
end N228OddRowSupport
