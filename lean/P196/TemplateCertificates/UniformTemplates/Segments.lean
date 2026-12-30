import P196.TemplateCertificates.UniformTemplates.Affine
import P196.AffineReturnDynamics.RunWords.Boundaries.RunWord

/-! Literal multivariate affine run words. Every interval formula is
proved against actual list positions, including zero-length segments. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic

structure Segment (d : Nat) where
  symbol : Nat
  length : Affine d
  deriving DecidableEq

def runsAt {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) : List Agent102.Run :=
  rs.map (fun r => ⟨r.symbol,(r.length.eval x).toNat⟩)

def expand {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) : List Nat :=
  Agent102.word (runsAt rs x)

def Nonnegative {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) : Prop :=
  ∀ r, r∈rs → 0≤r.length.eval x

def width {d : Nat} : List (Segment d) → Affine d
  | [] => Affine.const d 0
  | r::rs => r.length.add (width rs)

@[simp] theorem expand_nil {d : Nat} (x : Fin d → Nat) : expand [] x=[] := rfl

@[simp] theorem expand_cons {d : Nat} (r : Segment d) (rs : List (Segment d)) (x : Fin d → Nat) :
    expand (r::rs) x=List.replicate (r.length.eval x).toNat r.symbol++expand rs x := by
  simp only [expand,runsAt,List.map_cons,Agent102.word_cons]

theorem expand_append {d : Nat} (rs ts : List (Segment d)) (x : Fin d → Nat) :
    expand (rs++ts) x=expand rs x++expand ts x := by
  simp only [expand,runsAt,List.map_append,Agent102.word_append]

theorem expand_reverse {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) :
    expand rs.reverse x=(expand rs x).reverse := by
  simp only [expand,runsAt,List.map_reverse,Agent102.word_reverse]

theorem width_eval {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) (h : Nonnegative rs x) :
    (width rs).eval x=((expand rs x).length:Int) := by
  induction rs with
  | nil => simp only [width,Affine.eval_const,expand_nil,List.length_nil,Int.natCast_zero]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun s hs => h s (by simp [hs]))
    simp only [width,Affine.eval_add,expand_cons,List.length_append,List.length_replicate,Int.natCast_add]
    rw [ht,Int.toNat_of_nonneg hr]

structure ASpan (d : Nat) where
  symbol : Nat
  lo : Affine d
  hi : Affine d
  deriving DecidableEq

def ASpan.at {d : Nat} (s : ASpan d) (x : Fin d → Nat) : Agent102.Span :=
  ⟨s.symbol,(s.lo.eval x).toNat,(s.hi.eval x).toNat⟩

def spansFrom {d : Nat} (start : Affine d) : List (Segment d) → List (ASpan d)
  | [] => []
  | r::rs => ⟨r.symbol,start,start.add r.length⟩::spansFrom (start.add r.length) rs

def spans {d : Nat} (rs : List (Segment d)) : List (ASpan d) := spansFrom (Affine.const d 0) rs

theorem spansFrom_at {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) (start : Affine d) (hstart : 0≤start.eval x) :
    (spansFrom start rs).map (fun s => s.at x)=
      Agent102.spansFrom (start.eval x).toNat (runsAt rs x) := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : Nonnegative rs x := fun s hs => h s (by simp [hs])
    have ha : 0≤(start.add r.length).eval x := by rw [Affine.eval_add]; omega
    have he : ((start.add r.length).eval x).toNat=(start.eval x).toNat+(r.length.eval x).toNat := by
      rw [Affine.eval_add]
      omega
    have htail := ih ht (start.add r.length) ha
    simp only [ASpan.at,runsAt] at htail
    simp only [spansFrom,List.map_cons,ASpan.at,runsAt,Agent102.spansFrom]
    rw [htail,he]

theorem spans_at {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) (h : Nonnegative rs x) :
    (spans rs).map (fun s => s.at x)=Agent102.spans (runsAt rs x) := by
  simpa only [spans,Agent102.spans,Affine.eval_const] using
    spansFrom_at rs x h (Affine.const d 0) (by simp)

theorem spansFrom_bounds {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) (start : Affine d) (s : ASpan d) (hs : s∈spansFrom start rs) :
    start.eval x≤s.lo.eval x ∧ s.lo.eval x≤s.hi.eval x ∧
      s.hi.eval x≤start.eval x+(width rs).eval x := by
  induction rs generalizing start with
  | nil => simp only [spansFrom,List.not_mem_nil] at hs
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : Nonnegative rs x := fun t ht => h t (by simp [ht])
    have hw : 0≤(width rs).eval x := by rw [width_eval rs x ht]; omega
    simp only [spansFrom,List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [width,Affine.eval_add]
      omega
    · have hb := ih ht _ hs
      simp only [Affine.eval_add] at hb
      simp only [width,Affine.eval_add]
      omega

theorem spans_bounds {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) (s : ASpan d) (hs : s∈spans rs) :
    0≤s.lo.eval x ∧ s.lo.eval x≤s.hi.eval x ∧ s.hi.eval x≤(width rs).eval x := by
  simpa only [Affine.eval_const,Int.zero_add] using
    spansFrom_bounds rs x h (Affine.const d 0) s hs

def overlapFormula {d : Nat} (s t : ASpan d) : Formula d :=
  allFormula [s.lo.lt s.hi,s.lo.lt t.hi,t.lo.lt s.hi,t.lo.lt t.hi]

theorem overlapFormula_spec {d : Nat} (s t : ASpan d) (x : Fin d → Nat)
    (hs : 0≤s.lo.eval x ∧ 0≤s.hi.eval x) (ht : 0≤t.lo.eval x ∧ 0≤t.hi.eval x) :
    (overlapFormula s t).Holds x ↔ (s.at x).overlaps (t.at x) := by
  have hsh := Int.toNat_of_nonneg hs.2
  have hth := Int.toNat_of_nonneg ht.2
  change ((s.lo.lt s.hi).Holds x ∧ (s.lo.lt t.hi).Holds x ∧
    (t.lo.lt s.hi).Holds x ∧ (t.lo.lt t.hi).Holds x ∧ True) ↔ _
  rw [Affine.holds_lt,Affine.holds_lt,Affine.holds_lt,Affine.holds_lt]
  simp only [ASpan.at,Agent102.Span.overlaps,Nat.lt_min,Nat.max_lt]
  simp only [Int.toNat_lt hs.1,Int.toNat_lt ht.1,hsh,hth]
  constructor
  · rintro ⟨a,b,c,e,_⟩
    exact ⟨⟨a,c⟩,b,e⟩
  · rintro ⟨⟨a,c⟩,b,e⟩
    exact ⟨a,b,c,e,True.intro⟩

theorem expand_eq_iff_spans {d : Nat} (rs ts : List (Segment d)) (x : Fin d → Nat)
    (hr : Nonnegative rs x) (ht : Nonnegative ts x) :
    expand rs x=expand ts x ↔
      (expand rs x).length=(expand ts x).length ∧
      ∀ s, s∈spans rs → ∀ t, t∈spans ts →
        (s.at x).overlaps (t.at x) → s.symbol=t.symbol := by
  have hh := Agent102.word_eq_iff_length_and_overlap_digits (runsAt rs x) (runsAt ts x)
  rw [←spans_at rs x hr,←spans_at ts x ht] at hh
  simpa only [List.forall_mem_map,ASpan.at,expand] using hh

def equalityFormula {d : Nat} (rs ts : List (Segment d)) : Formula d :=
  .conj ((width rs).eq (width ts))
    (allFormula ((spans rs).flatMap (fun s => (spans ts).map (fun t =>
      if s.symbol=t.symbol then .truth else .neg (overlapFormula s t)))))

theorem equalityFormula_spec {d : Nat} (rs ts : List (Segment d)) (x : Fin d → Nat)
    (hr : Nonnegative rs x) (ht : Nonnegative ts x) :
    (equalityFormula rs ts).Holds x ↔ expand rs x=expand ts x := by
  rw [expand_eq_iff_spans rs ts x hr ht]
  simp only [equalityFormula,Formula.Holds,Affine.holds_eq,holds_allFormula,
    List.forall_mem_flatMap,List.forall_mem_map,width_eval rs x hr,width_eval ts x ht,Int.ofNat_inj]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  apply forall_congr'
  intro t
  apply forall_congr'
  intro hts
  have hsb := spans_bounds rs x hr s hs
  have htb := spans_bounds ts x ht t hts
  have hov := overlapFormula_spec s t x ⟨hsb.1,by omega⟩ ⟨htb.1,by omega⟩
  by_cases he : s.symbol=t.symbol
  · simp only [he,if_true,Formula.Holds,implies_true]
  · simp only [he,if_false,Formula.Holds,hov,imp_false]

def shiftSegments {d : Nat} (rs : List (Segment d)) (a : Fin d → Nat) : List (Segment d) :=
  rs.map (fun r => ⟨r.symbol,r.length.shift a⟩)

theorem expand_shift {d : Nat} (rs : List (Segment d)) (a x : Fin d → Nat) :
    expand (shiftSegments rs a) x=expand rs (fun i => a i+x i) := by
  simp only [expand,runsAt,shiftSegments,List.map_map,Function.comp_def,Affine.eval_shift]

theorem nonnegative_shift {d : Nat} (rs : List (Segment d)) (a x : Fin d → Nat) :
    Nonnegative (shiftSegments rs a) x ↔ Nonnegative rs (fun i => a i+x i) := by
  simp only [Nonnegative,shiftSegments,List.forall_mem_map,Affine.eval_shift]

end PaperUniformTemplates
