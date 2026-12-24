import P196.Certificates.Returns.UniformTemplates.Segments
import P196.Foundations.ActualWordBridge

/-! Exact six-inequality witnesses for a mismatching folded column,
and complete universal paired-word and digit-palindrome decisions. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic

theorem nonnegative_reverse {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) : Nonnegative rs.reverse x := by
  intro r hr
  exact h r (List.mem_reverse.mp hr)

theorem span_get {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) (s : ASpan d) (hs : s∈spans rs) (i : Nat)
    (hi : (s.at x).covers i) : (expand rs x)[i]?=some s.symbol := by
  have hm : s.at x∈Agent102.spans (runsAt rs x) := by
    rw [←spans_at rs x h]
    exact List.mem_map.mpr ⟨s,hs,rfl⟩
  exact Agent102.getElem?_word_of_covers hm hi

theorem exists_span_cover {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Nonnegative rs x) (i : Nat) (hi : i<(expand rs x).length) :
    ∃ s,s∈spans rs ∧ (s.at x).covers i := by
  obtain ⟨s,hs,hsi⟩ := Agent102.exists_mem_spans_covers (rs:=runsAt rs x) hi
  rw [←spans_at rs x h] at hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact ⟨t,ht,hsi⟩

theorem pair_get (w : List Nat) (i a b : Nat)
    (ha : w[i]?=some a) (hb : w.reverse[i]?=some b) :
    (Agent8.pair w)[i]?=some (a+b) := by
  simp only [Agent8.pair,Agent8.zipAdd_eq_zipWith,List.getElem?_zipWith,ha,hb]

theorem nat_lt_toNat (i : Nat) (a : Int) : i<a.toNat ↔ (i:Int)<a := by omega

def coversFormula {d : Nat} (s : ASpan d) : Formula (d+1) :=
  .conj (s.lo.lift.le (Affine.coordinate 0)) ((Affine.coordinate 0).lt s.hi.lift)

theorem coversFormula_spec {d : Nat} (s : ASpan d) (z : Fin (d+1) → Nat) :
    (coversFormula s).Holds z ↔ (s.at (fun j => z j.succ)).covers (z 0) := by
  change ((s.lo.lift.le (Affine.coordinate 0)).Holds z ∧
    ((Affine.coordinate 0).lt s.hi.lift).Holds z) ↔ _
  rw [Affine.holds_le,Affine.holds_lt]
  simp only [Affine.eval_lift,Affine.eval_coordinate,ASpan.at,Agent102.Span.covers,
    Int.toNat_le,nat_lt_toNat]

def tripleFormula {d : Nat} (a b c : ASpan d) : Formula (d+1) :=
  if a.symbol+b.symbol=c.symbol then .falsity
  else .conj (coversFormula a) (.conj (coversFormula b) (coversFormula c))

theorem tripleFormula_spec {d : Nat} (a b c : ASpan d) (z : Fin (d+1) → Nat) :
    (tripleFormula a b c).Holds z ↔ a.symbol+b.symbol≠c.symbol ∧
      (a.at (fun j=>z j.succ)).covers (z 0) ∧
      (b.at (fun j=>z j.succ)).covers (z 0) ∧
      (c.at (fun j=>z j.succ)).covers (z 0) := by
  by_cases he : a.symbol+b.symbol=c.symbol
  · simp only [tripleFormula,he,if_true,Formula.Holds]
    exact ⟨False.elim,fun h=>h.1 rfl⟩
  · simp only [tripleFormula,he,if_false,not_false_eq_true,true_and]
    change ((coversFormula a).Holds z ∧ (coversFormula b).Holds z ∧ (coversFormula c).Holds z) ↔ _
    rw [coversFormula_spec,coversFormula_spec,coversFormula_spec]
    exact ⟨fun h=>⟨he,h⟩,fun h=>h.2⟩

def mismatchFormula {d : Nat} (rs ts : List (Segment d)) : Formula (d+1) :=
  anyFormula ((spans rs).flatMap (fun a => (spans rs.reverse).flatMap
    (fun b => (spans ts).map (fun c => tripleFormula a b c))))

theorem mismatchFormula_spec {d : Nat} (rs ts : List (Segment d)) (z : Fin (d+1) → Nat) :
    (mismatchFormula rs ts).Holds z ↔
      ∃ a,a∈spans rs ∧ ∃ b,b∈spans rs.reverse ∧ ∃ c,c∈spans ts ∧
        a.symbol+b.symbol≠c.symbol ∧
        (a.at (fun j=>z j.succ)).covers (z 0) ∧
        (b.at (fun j=>z j.succ)).covers (z 0) ∧
        (c.at (fun j=>z j.succ)).covers (z 0) := by
  rw [mismatchFormula,holds_anyFormula]
  constructor
  · rintro ⟨f,hf,hh⟩
    obtain ⟨a,ha,hfa⟩ := List.mem_flatMap.mp hf
    obtain ⟨b,hb,hfb⟩ := List.mem_flatMap.mp hfa
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hfb
    exact ⟨a,ha,b,hb,c,hc,(tripleFormula_spec a b c z).mp hh⟩
  · rintro ⟨a,ha,b,hb,c,hc,hh⟩
    exact ⟨tripleFormula a b c,List.mem_flatMap.mpr ⟨a,ha,
      List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩,
      (tripleFormula_spec a b c z).mpr hh⟩

theorem pair_equals_iff_no_mismatch {d : Nat} (rs ts : List (Segment d)) (x : Fin d → Nat)
    (hr : Nonnegative rs x) (ht : Nonnegative ts x) :
    Agent8.pair (expand rs x)=expand ts x ↔
      (expand rs x).length=(expand ts x).length ∧
      ∀ i : Nat, ¬(mismatchFormula rs ts).Holds (Fin.cases i x) := by
  classical
  have hrrev := nonnegative_reverse rs x hr
  constructor
  · intro he
    refine ⟨by simpa only [Agent8.pair_length] using congrArg List.length he,?_⟩
    intro i hm
    obtain ⟨a,ha,b,hb,c,hc,hneq,hca,hcb,hcc⟩ :=
      (mismatchFormula_spec rs ts (Fin.cases i x)).mp hm
    have hga := span_get rs x hr a ha i hca
    have hgb := span_get rs.reverse x hrrev b hb i hcb
    rw [expand_reverse] at hgb
    have hgc := span_get ts x ht c hc i hcc
    have hgp := pair_get (expand rs x) i a.symbol b.symbol hga hgb
    rw [he] at hgp
    exact hneq (Option.some.inj (hgp.symm.trans hgc))
  · rintro ⟨hlen,hn⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i<(expand rs x).length
    · obtain ⟨a,ha,hca⟩ := exists_span_cover rs x hr i hi
      have hir : i<(expand rs.reverse x).length := by rw [expand_reverse,List.length_reverse]; exact hi
      obtain ⟨b,hb,hcb⟩ := exists_span_cover rs.reverse x hrrev i hir
      obtain ⟨c,hc,hcc⟩ := exists_span_cover ts x ht i (by omega)
      have he : a.symbol+b.symbol=c.symbol := by
        apply Classical.byContradiction
        intro hneq
        apply hn i
        apply (mismatchFormula_spec rs ts (Fin.cases i x)).mpr
        simp only [Fin.cases_zero,Fin.cases_succ]
        exact ⟨a,ha,b,hb,c,hc,hneq,hca,hcb,hcc⟩
      have hga := span_get rs x hr a ha i hca
      have hgb := span_get rs.reverse x hrrev b hb i hcb
      rw [expand_reverse] at hgb
      have hgc := span_get ts x ht c hc i hcc
      rw [pair_get (expand rs x) i a.symbol b.symbol hga hgb,he,hgc]
    · rw [List.getElem?_eq_none (by rw [Agent8.pair_length]; omega),
        List.getElem?_eq_none (by omega)]

def pairWordTest {d : Nat} (rs ts : List (Segment d)) : Bool :=
  universalFormula ((width rs).eq (width ts)) && !(solveFormula (mismatchFormula rs ts))

private theorem bool_not_true_iff_false (b : Bool) : (Bool.not b=true) ↔ b=false := by
  cases b <;> decide

theorem pairWordTest_spec {d : Nat} (rs ts : List (Segment d))
    (hr : ∀ x,Nonnegative rs x) (ht : ∀ x,Nonnegative ts x) :
    pairWordTest rs ts=true ↔ ∀ x,Agent8.pair (expand rs x)=expand ts x := by
  unfold pairWordTest
  rw [Bool.and_eq_true,universalFormula_spec,bool_not_true_iff_false,solveFormula_false_spec]
  constructor
  · rintro ⟨hw,hm⟩ x
    apply (pair_equals_iff_no_mismatch rs ts x (hr x) (ht x)).mpr
    refine ⟨?_,fun i=>hm (Fin.cases i x)⟩
    have hh := (Affine.holds_eq (width rs) (width ts) x).mp (hw x)
    rw [width_eval rs x (hr x),width_eval ts x (ht x)] at hh
    exact Int.ofNat_inj.mp hh
  · intro h
    constructor
    · intro x
      apply (Affine.holds_eq _ _ _).mpr
      rw [width_eval rs x (hr x),width_eval ts x (ht x)]
      exact congrArg (fun n : Nat=>(n:Int))
        ((pair_equals_iff_no_mismatch rs ts x (hr x) (ht x)).mp (h x)).1
    · intro z
      let x : Fin d → Nat := fun j=>z j.succ
      have hn := ((pair_equals_iff_no_mismatch rs ts x (hr x) (ht x)).mp (h x)).2 (z 0)
      have hz : Fin.cases (z 0) x=z := by
        funext i
        exact Fin.cases rfl (fun _=>rfl) i
      rwa [hz] at hn

def safeWordTest {d : Nat} (rs : List (Segment d)) : Bool :=
  !(solveFormula (equalityFormula rs rs.reverse))

theorem safeWordTest_spec {d : Nat} (rs : List (Segment d)) (hr : ∀ x,Nonnegative rs x) :
    safeWordTest rs=true ↔ ∀ x,expand rs x≠(expand rs x).reverse := by
  unfold safeWordTest
  rw [bool_not_true_iff_false,solveFormula_false_spec]
  constructor
  · intro h x he
    apply h x
    apply (equalityFormula_spec rs rs.reverse x (hr x) (nonnegative_reverse rs x (hr x))).mpr
    rwa [expand_reverse]
  · intro h x he
    have hh := (equalityFormula_spec rs rs.reverse x (hr x) (nonnegative_reverse rs x (hr x))).mp he
    rw [expand_reverse] at hh
    exact h x hh

end PaperUniformTemplates
