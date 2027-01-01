import P196.FoldedCarryTransducer.Definitions

/-!
Source-only draft. Uses the original Transition and emit, including the real
flat delay sentinel. No kernel receipt has been obtained for this file.
The walks are interior ordinary-column walks, not padded terminal columns.
-/
namespace Fusion196.StrictGFCofinalReverseCover
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mkFlat (l h : Nat) : State := ⟨0,l,h,-1,true⟩
def mkGrow (l h d : Nat) : State := ⟨1,l,h,Int.ofNat d,true⟩

def flatPorts : List State :=
  [0,1].flatMap fun l => [0,1].map fun h => mkFlat l h

def growPorts : List State :=
  [0,1].flatMap fun l => [0,1].flatMap fun h =>
    (List.range 10).map fun d => mkGrow l h d

def gfPorts : List (State × State) :=
  growPorts.flatMap fun g => flatPorts.map fun f => (g,f)

theorem bit_mem (b : Nat) (hb : b ≤ 1) : b ∈ [0,1] := by
  simp
  omega

theorem mkFlat_mem (l h : Nat) (hl : l ≤ 1) (hh : h ≤ 1) :
    mkFlat l h ∈ flatPorts := by
  apply List.mem_flatMap.mpr
  exact ⟨l,bit_mem l hl,List.mem_map.mpr ⟨h,bit_mem h hh,rfl⟩⟩

theorem mkGrow_mem (l h d : Nat) (hl : l ≤ 1) (hh : h ≤ 1) (hd : d < 10) :
    mkGrow l h d ∈ growPorts := by
  apply List.mem_flatMap.mpr
  refine ⟨l,bit_mem l hl,List.mem_flatMap.mpr ?_⟩
  exact ⟨h,bit_mem h hh,List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩⟩

theorem gfPort_mem {g f : State} (hg : g ∈ growPorts) (hf : f ∈ flatPorts) :
    (g,f) ∈ gfPorts := by
  apply List.mem_flatMap.mpr
  exact ⟨g,hg,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

def atInput (s : State) (q : Nat) : List State :=
  [0,1].filterMap fun b =>
    let t := nextState s q b
    if Transition s q t then some t else none

theorem atInput_complete {s t : State} {q : Nat} (h : Transition s q t) :
    t ∈ atInput s q := by
  have hb : t.high ≤ 1 := h.2.2.1
  have hn : nextState s q t.high = t := h.2.2.2.2.symm
  apply List.mem_filterMap.mpr
  refine ⟨t.high,bit_mem t.high hb,?_⟩
  simp [hn,h]

def flatRel (s : State) (y : Nat) (t : State) : Prop :=
  ∃ q : Nat, Transition s q t ∧ emit s q t.high = y

def flatNext (s : State) (y : Nat) : List State :=
  (List.range 19).flatMap fun q =>
    (atInput s q).filter fun t => decide (emit s q t.high = y)

theorem flatNext_complete (s : State) (y : Nat) (t : State)
    (h : flatRel s y t) : t ∈ flatNext s y := by
  obtain ⟨q,ht,hy⟩ := h
  have hq : q ≤ 18 := ht.1
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr (by omega),List.mem_filter.mpr ?_⟩
  exact ⟨atInput_complete ht,by simp [hy]⟩

def gfRel (s : State × State) (y : Nat) (t : State × State) : Prop :=
  ∃ q : Nat, Transition s.1 q t.1 ∧
    Transition s.2 (emit s.1 q t.1.high) t.2 ∧
    emit s.2 (emit s.1 q t.1.high) t.2.high = y

def gfNext (s : State × State) (y : Nat) : List (State × State) :=
  (List.range 19).flatMap fun q =>
    (atInput s.1 q).flatMap fun r =>
      ((atInput s.2 (emit s.1 q r.high)).filter
        (fun t => decide (emit s.2 (emit s.1 q r.high) t.high = y))).map
        (fun t => (r,t))

theorem gfNext_complete (s : State × State) (y : Nat) (t : State × State)
    (h : gfRel s y t) : t ∈ gfNext s y := by
  obtain ⟨q,hg,hf,hy⟩ := h
  have hq : q ≤ 18 := hg.1
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨t.1,atInput_complete hg,List.mem_map.mpr ?_⟩
  refine ⟨t.2,List.mem_filter.mpr ⟨atInput_complete hf,by simp [hy]⟩,?_⟩
  cases t
  rfl

inductive OutWalk {α : Type} (rel : α → Nat → α → Prop) :
    α → List Nat → α → Prop where
  | nil (s : α) : OutWalk rel s [] s
  | cons {s t u : α} {y : Nat} {ys : List Nat} :
      rel s y t → OutWalk rel t ys u → OutWalk rel s (y :: ys) u

def run {α : Type} (next : α → Nat → List α) (S : List α) :
    List Nat → List α
  | [] => S
  | y :: ys => run next (S.flatMap fun s => next s y) ys

theorem walk_sound {α : Type} {rel : α → Nat → α → Prop}
    {next : α → Nat → List α}
    (hsnd : ∀ s y t, rel s y t → t ∈ next s y)
    {s t : α} {ys : List Nat} (hw : OutWalk rel s ys t)
    {S : List α} (hS : s ∈ S) : t ∈ run next S ys := by
  induction hw generalizing S with
  | nil => simpa [run] using hS
  | cons hst htail ih =>
    simp only [run]
    apply ih
    exact List.mem_flatMap.mpr ⟨_,hS,hsnd _ _ _ hst⟩

theorem flat_factor_check :
    run flatNext flatPorts [0,0,1,0,0] = [] := by decide

theorem gf_factor_check :
    run gfNext gfPorts [0,0,1,2,18] = [] := by decide

theorem flat_factor_excluded {s t : State} (hs : s ∈ flatPorts)
    (hw : OutWalk flatRel s [0,0,1,0,0] t) : False := by
  have hm := walk_sound flatNext_complete hw hs
  simpa [flat_factor_check] using hm

theorem gf_factor_excluded {s t : State × State} (hs : s ∈ gfPorts)
    (hw : OutWalk gfRel s [0,0,1,2,18] t) : False := by
  have hm := walk_sound gfNext_complete hw hs
  simpa [gf_factor_check] using hm

#print axioms flat_factor_excluded
#print axioms gf_factor_excluded
end Fusion196.StrictGFCofinalReverseCover
