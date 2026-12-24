import P196.Certificates.Returns.UniformTemplates.Oracle

/-! The paper's explicit scalar length pretest and its segment-length
forms, derived from the actual normalization already used by the oracle. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic

theorem sumN_cast {r : Nat} (x : Fin r → Nat) :
    (sumN x:Int)=sumI (fun i=>(x i:Int)) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumN,sumI,Int.natCast_add,ih]

theorem translate_sum {r : Nat} (H : Nat) (δ : Fin r → Int) (x : Fin r → Nat)
    (hx : Guard H δ x) :
    (sumN (translate x δ):Int)=(sumN x:Int)+sumI δ := by
  rw [sumN_cast,sumN_cast,←sumI_add]
  apply congrArg sumI
  funext i
  exact translate_cast H δ x hx i

def InputLength {r : Nat} (s : Segment r) : Prop :=
  s.length=Affine.const r 1 ∨ ∃ i,s.length=Affine.coordinate i

def OutputLength {r : Nat} (s : Segment r) : Prop :=
  ∀ x,s.length.eval x=1 ∨ s.length.eval x=0 ∨ ∃ i,s.length.eval x=(x i:Int)-1

theorem fixed_input_length {r : Nat} (w : List Nat) (s : Segment r)
    (hs : s∈fixedSegments r w) : InputLength s := by
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hs
  exact Or.inl rfl

theorem buildHalf_input_length {d r : Nat} (B : Fin r → List Nat) (R : Fin r → Segment d)
    (tail : List Nat) (hR : ∀ i,InputLength (R i)) (s : Segment d)
    (hs : s∈buildHalf r B R tail) : InputLength s := by
  induction r with
  | zero => exact fixed_input_length tail s hs
  | succ r ih =>
    simp only [buildHalf,List.mem_append,List.mem_singleton] at hs
    rcases hs with (hs|hs)|hs
    · exact fixed_input_length (B 0) s hs
    · subst s; exact hR 0
    · exact ih (fun i=>B i.succ) (fun i=>R i.succ) (fun i=>hR i.succ) hs

theorem Template.input_length_form {r : Nat} (v : Template r) (s : Segment r)
    (hs : s∈v.segments) : InputLength s := by
  have hh : ∀ s,s∈v.halfSegments → InputLength s :=
    fun s hs=>buildHalf_input_length _ _ _ (fun i=>Or.inr ⟨i,rfl⟩) s hs
  simp only [Template.segments,List.mem_append,List.mem_reverse] at hs
  rcases hs with (hs|hs)|hs
  · exact hh s hs
  · exact fixed_input_length v.center s hs
  · exact hh s hs

theorem fixedSegment_output_length {r : Nat} (s : Segment r) (e : Nat) (h : InputLength s)
    (t : Segment r) (ht : t∈fixedSegment s e) : OutputLength t := by
  simp only [fixedSegment,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · intro x
    exact Or.inl (Affine.eval_const _ _ _)
  · intro x
    simp only [Affine.eval_sub,Affine.eval_const]
    rcases h with he|⟨i,he⟩
    · rw [he,Affine.eval_const]
      exact Or.inr (Or.inl rfl)
    · rw [he,Affine.eval_coordinate]
      exact Or.inr (Or.inr ⟨i,rfl⟩)

theorem scan_output_length {r : Nat} (rs : List (Segment r)) (e : Nat)
    (h : ∀ s,s∈rs → InputLength s) (t : Segment r) (ht : t∈(scanSegments rs e).1) :
    OutputLength t := by
  induction rs generalizing e with
  | nil => simp [scanSegments] at ht
  | cons s rs ih =>
    change t∈fixedSegment s e++(scanSegments rs ((s.symbol+e)/10)).1 at ht
    rcases List.mem_append.mp ht with ht|ht
    · exact fixedSegment_output_length s e (h s (by simp)) t ht
    · exact ih _ (fun u hu=>h u (by simp [hu])) ht

theorem Template.output_length_form {r : Nat} (v : Template r) (t : Segment r)
    (ht : t∈normalizeSegments v.segments 0) : OutputLength t := by
  simp only [normalizeSegments] at ht
  rcases List.mem_append.mp ht with ht|ht
  · exact scan_output_length _ _ v.input_length_form t ht
  · split at ht
    · simp at ht
    · simp only [List.mem_singleton] at ht
      subst t
      intro x
      exact Or.inl (Affine.eval_const _ _ _)

namespace Template

def overflow {r : Nat} (v : Template r) : Nat := (scanSegments v.segments 0).2

theorem overflow_actual {r : Nat} (B H : Nat) (hH : 0<H) (v : Template r)
    (hv : v.Bounded B) (x : Fin r → Nat) (hx : Lower H x) :
    Agent8.terminalCarry (v.word x) 0=v.overflow := by
  have hp:=v.segments_positive x (fun i=>by have h:=hx i; omega)
  have hh:=(scanSegments_spec v.segments 0 x (v.segments_bound B hv) (by decide) hp).2
  rwa [v.segments_expand] at hh

theorem scalar_length_iff {r : Nat} (B H : Nat) (hH : 0<H) (v w : Template r)
    (hv : v.Bounded B) (δ : Fin r → Int) :
    (∀ x,Guard H δ x → (Agent8.normalize (v.word x) 0).length=(w.word (translate x δ)).length) ↔
      (v.fixedColumns:Int)+(v.overflow:Int)=(w.fixedColumns:Int)+2*sumI δ := by
  have hformula (x : Fin r → Nat) (hx : Guard H δ x) :
      (Agent8.normalize (v.word x) 0).length=(w.word (translate x δ)).length ↔
        (v.fixedColumns:Int)+(v.overflow:Int)=(w.fixedColumns:Int)+2*sumI δ := by
    rw [v.normalized_word_length H B hH hv x (guard_lower H δ x hx),w.word_length]
    have hh:=translate_sum H δ x hx
    change 2*sumN x+v.fixedColumns+v.overflow=2*sumN (translate x δ)+w.fixedColumns ↔ _
    omega
  constructor
  · intro h
    exact (hformula (edgeBase H δ) (fun _=>Nat.le_refl _)).mp
      (h (edgeBase H δ) (fun _=>Nat.le_refl _))
  · intro h x hx
    exact (hformula x hx).mpr h

theorem uniform_length_balance {r : Nat} (B H : Nat) (hH : 0<H) (v w : Template r)
    (hv : v.Bounded B) (δ : Fin r → Int) (hu : Uniform H v w δ) :
    (v.fixedColumns:Int)+(v.overflow:Int)=(w.fixedColumns:Int)+2*sumI δ := by
  apply (scalar_length_iff B H hH v w hv δ).mp
  intro x hx
  have hh:=congrArg List.length (hu x hx)
  simpa only [Agent8.stepWord,Agent8.pair_length] using hh

end Template
end PaperUniformTemplates
