import P196.Automata.RootLanguages.RootRun.Cyclic

/-! Open decimal canonical-root paths on all19 coefficients, including
zero. The existing positive, time-closed F1 language is kept distinct. -/

namespace PaperRootFactorBasis

open P196.PaperRootRun

def Edge (b : Bool) (x y : Nat) : Prop := x≤18 ∧ y≤18 ∧ RootStep 10 b x y

instance (b : Bool) (x y : Nat) : Decidable (Edge b x y) := by
  unfold Edge
  exact inferInstance

def Reach : List Bool → Nat → Nat → Prop
  | [],x,y => x=y
  | b::w,x,z => ∃ y,Edge b x y ∧ Reach w y z

def Live (w : List Bool) : Prop := ∃ x,x≤18 ∧ ∃ y,y≤18 ∧ Reach w x y

def MinimalDead (w : List Bool) : Prop :=
  ¬Live w ∧ ∀ v,v<:+:w → v.length<w.length → Live v

def MinimalEnds (w : List Bool) : Prop := ¬Live w ∧ Live w.dropLast ∧ Live w.tail

theorem live_nil : Live [] := ⟨0,by decide,0,by decide,rfl⟩

theorem reach_append (u v : List Bool) (x z : Nat) :
    Reach (u++v) x z ↔ ∃ y,Reach u x y ∧ Reach v y z := by
  induction u generalizing x with
  | nil => simp only [List.nil_append,Reach,exists_eq_left',true_and]
  | cons b u ih =>
    simp only [List.cons_append,Reach,ih]
    constructor
    · rintro ⟨y,he,k,hu,hv⟩
      exact ⟨k,⟨y,he,hu⟩,hv⟩
    · rintro ⟨k,⟨y,he,hu⟩,hv⟩
      exact ⟨y,he,k,hu,hv⟩

theorem reach_end_bound (w : List Bool) (x y : Nat) (hx : x≤18) (h : Reach w x y) : y≤18 := by
  induction w generalizing x with
  | nil => exact h ▸ hx
  | cons b w ih =>
    obtain ⟨z,hz,hh⟩:=h
    exact ih z hz.2.1 hh

theorem live_prefix (u v : List Bool) (h : Live (u++v)) : Live u := by
  obtain ⟨x,hx,z,hz,hr⟩:=h
  obtain ⟨y,hu,hv⟩:=(reach_append u v x z).mp hr
  exact ⟨x,hx,y,reach_end_bound u x y hx hu,hu⟩

theorem live_suffix (u v : List Bool) (h : Live (u++v)) : Live v := by
  obtain ⟨x,hx,z,hz,hr⟩:=h
  obtain ⟨y,hu,hv⟩:=(reach_append u v x z).mp hr
  exact ⟨y,reach_end_bound u x y hx hu,z,hz,hv⟩

theorem live_factor (v w : List Bool) (hf : v<:+:w) (hw : Live w) : Live v := by
  obtain ⟨a,b,rfl⟩:=hf
  exact live_suffix a v (live_prefix (a++v) b hw)

theorem positive_edge (b : Bool) (x y : Nat) (hx : 0<x) (h : Edge b x y) : 0<y := by
  obtain ⟨c,hc,hd,hy⟩:=(root_step_iff 10 b x y).mp h.2.2
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hd hy <;> omega

theorem positive_edge_iff (b : Bool) (x y : Nat) (hx : 0<x) : Edge b x y ↔ F1.Step b x y := by
  constructor
  · intro h
    exact (decimal_root_iff b x y ⟨hx,h.1⟩ ⟨positive_edge b x y hx h,h.2.1⟩).mp h.2.2
  · intro h
    obtain ⟨hx',hx18,hy,hy18,hc⟩:=h
    exact ⟨hx18,hy18,(decimal_root_iff b x y ⟨hx',hx18⟩ ⟨hy,hy18⟩).mpr
      ⟨hx',hx18,hy,hy18,hc⟩⟩

theorem positive_reach_iff (w : List Bool) (x y : Nat) (hx : 0<x) :
    Reach w x y ↔ F1.Reach w x y := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    constructor
    · rintro ⟨z,he,hr⟩
      exact ⟨z,(positive_edge_iff b x z hx).mp he,
        (ih z (positive_edge b x z hx he)).mp hr⟩
    · rintro ⟨z,he,hr⟩
      exact ⟨z,(positive_edge_iff b x z hx).mpr he,(ih z he.2.2.1).mpr hr⟩

theorem zero_edge_iff (b : Bool) (y : Nat) : Edge b 0 y ↔ b=false ∧ (y=0 ∨ y=1) := by
  constructor
  · intro h
    obtain ⟨c,hc,hd,hy⟩:=(root_step_iff 10 b 0 y).mp h.2.2
    cases b <;> simp at hd hy ⊢ <;> omega
  · rintro ⟨rfl,h|h⟩ <;> subst y <;> decide

theorem edge_into_zero (b : Bool) (x : Nat) (h : Edge b x 0) : x=0 ∧ b=false := by
  have hx : x=0 := by
    by_cases hz : x=0
    · exact hz
    · have hh:=positive_edge b x 0 (by omega) h
      omega
  subst x
  exact ⟨rfl,(zero_edge_iff b 0).mp h |>.1⟩

theorem open_and_closed_differ : Live [true] ∧ ¬F1.Lang [true] ∧
    Reach [false] 0 0 ∧ ¬F1.Lang [false] := by
  refine ⟨⟨9,by decide,10,by decide,10,by decide,rfl⟩,?_,⟨0,by decide,rfl⟩,?_⟩
  · intro h
    have hh:=(F1.LangB_iff [true]).mpr h
    contradiction
  · intro h
    have hh:=(F1.LangB_iff [false]).mpr h
    contradiction

end PaperRootFactorBasis
