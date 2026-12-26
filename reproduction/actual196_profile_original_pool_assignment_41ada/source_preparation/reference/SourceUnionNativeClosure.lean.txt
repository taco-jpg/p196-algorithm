import P196.FoldedDFAMonitor.NativeEncodingCompleteness.OutputFirstNativeClosure

/-! Union identical native predecessor sets before the DFA output step. -/
namespace Agent104.DFASafety.NativeVendor.SourceUnion
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sourceSet (target letter out : Nat) : List Nat :=
  (List.range 45).filter fun i => decide ((target, out) ∈ stepRows i letter)

theorem sourceSet_mem_iff (i target letter out : Nat) :
    i ∈ sourceSet target letter out ↔
      i < 45 ∧ (target, out) ∈ stepRows i letter := by
  simp [sourceSet]

def Application (sources : List Nat) (out : Nat) : Prop :=
  ∃ i, i < 45 ∧ ∃ letter, letter < 19 ∧ ∃ target,
    (target, out) ∈ stepRows i letter ∧ sources = sourceSet target letter out

def ActiveGroup (sources : List Nat) : Prop :=
  ∃ out, Application sources out

structure Rows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) : Prop where
  initial : rc 0 M.start M.start
  collect_sources : ∀ sources, ActiveGroup sources → ∀ i, i ∈ sources →
    ∀ a b : Fin N, rc i a b → group sources a b
  output : ∀ sources out, Application sources out → ∀ a b p' : Fin N,
    group sources a b → M.step b out = p' → z sources out a p'
  route : ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ row ∈ stepRows i letter, ∀ a p' : Fin N,
      z (sourceSet row.1 letter row.2) row.2 a p' → y row.1 letter a p'
  input : ∀ target letter, OutputFirst.TargetInput target letter → ∀ a p p' : Fin N,
    y target letter a p' → M.step a letter = p → rc target p p'
  short : ∀ i, i < 45 → ∀ slot, slot < 11 →
    ∀ row ∈ finishRows i slot, row.extra = none → ∀ a b : Fin N,
      rc i a b → M.final a (slotCenter slot) = true →
        M.final b (slotCenter row.slot) = true
  long : ∀ i, i < 45 → ∀ slot, slot < 11 →
    ∀ row ∈ finishRows i slot, ∀ out, row.extra = some out → ∀ a b : Fin N,
      rc i a b → M.final a (slotCenter slot) = true → last out row.slot b
  last_output : ∀ out slot, Factored.LongTarget out slot → ∀ b p : Fin N,
    last out slot b → M.step b out = p → M.final p (slotCenter slot) = true

theorem output_of_source_union {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (h : Rows M rc group z y last) :
    ∃ old : Nat → Nat → Fin N → Fin N → Prop,
      OutputFirst.Rows M rc old y last := by
  let old : Nat → Nat → Fin N → Fin N → Prop := fun i out a p' =>
    ∃ b : Fin N, rc i a b ∧ M.step b out = p'
  refine ⟨old, h.initial, ?_, ?_, h.input, h.short, h.long, h.last_output⟩
  · intro i out hsource a b p' hrc hd
    exact ⟨b, hrc, hd⟩
  · intro i hi letter ha row hr a p' hz
    rcases hz with ⟨b, hrc, hd⟩
    have hm : i ∈ sourceSet row.1 letter row.2 :=
      (sourceSet_mem_iff i row.1 letter row.2).2 ⟨hi, hr⟩
    have happ : Application (sourceSet row.1 letter row.2) row.2 :=
      ⟨i, hi, letter, ha, row.1, hr, rfl⟩
    have hg := h.collect_sources _ ⟨row.2, happ⟩ i hm a b hrc
    have hz' := h.output _ row.2 happ a b p' hg hd
    exact h.route i hi letter ha row hr a p' hz'

theorem source_union_of_output {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (old : Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (h : OutputFirst.Rows M rc old y last) :
    ∃ group : List Nat → Fin N → Fin N → Prop,
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop, Rows M rc group z y last := by
  let group : List Nat → Fin N → Fin N → Prop := fun sources a b =>
    ∃ i ∈ sources, rc i a b
  let z : List Nat → Nat → Fin N → Fin N → Prop := fun sources out a p' =>
    ∃ i ∈ sources, old i out a p'
  refine ⟨group, z, h.initial, ?_, ?_, ?_, h.input, h.short, h.long, h.last_output⟩
  · intro sources hactive i hi a b hrc
    exact ⟨i, hi, hrc⟩
  · intro sources out happ a b p' hg hd
    rcases hg with ⟨i, hm, hrc⟩
    rcases happ with ⟨j, hj, letter, ha, target, hr, hset⟩
    have hm' : i ∈ sourceSet target letter out := hset ▸ hm
    obtain ⟨hi, hrow⟩ := (sourceSet_mem_iff i target letter out).1 hm'
    have hz := h.output i out ⟨hi, letter, ha, target, hrow⟩ a b p' hrc hd
    exact ⟨i, hm, hz⟩
  · intro j hj letter ha row hr a p' hz
    rcases hz with ⟨i, hm, hiold⟩
    obtain ⟨hi, hrow⟩ := (sourceSet_mem_iff i row.1 letter row.2).1 hm
    exact h.collect i hi letter ha row hrow a p' hiold

theorem output_iff_source_union {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) :
    (∃ old : Nat → Nat → Fin N → Fin N → Prop, OutputFirst.Rows M rc old y last) ↔
    (∃ group : List Nat → Fin N → Fin N → Prop,
      ∃ z : List Nat → Nat → Fin N → Fin N → Prop, Rows M rc group z y last) := by
  constructor
  · rintro ⟨old, h⟩
    exact source_union_of_output M rc old y last h
  · rintro ⟨group, z, h⟩
    exact output_of_source_union M rc group z y last h

theorem native_iff_source_union {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) :
    (∃ old : Nat → Nat → Fin N → Fin N → Prop, NativeClosureRows M rc old) ↔
    (∃ group : List Nat → Fin N → Fin N → Prop,
      ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
      ∃ y : Nat → Nat → Fin N → Fin N → Prop,
      ∃ last : Nat → Nat → Fin N → Prop, Rows M rc group z y last) := by
  constructor
  · intro h
    obtain ⟨old, y, last, ho⟩ := (OutputFirst.native_iff_output_factored M rc).1 h
    obtain ⟨group, z, hu⟩ := source_union_of_output M rc old y last ho
    exact ⟨group, z, y, last, hu⟩
  · rintro ⟨group, z, y, last, hu⟩
    obtain ⟨old, ho⟩ := output_of_source_union M rc group z y last hu
    exact (OutputFirst.native_iff_output_factored M rc).2 ⟨old, y, last, ho⟩

theorem closed_source_union_witness {N : Nat} (M : DFA N) (hc : Closed M) :
    ∃ rc : Nat → Fin N → Fin N → Prop,
    ∃ group : List Nat → Fin N → Fin N → Prop,
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ y : Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop, Rows M rc group z y last := by
  obtain ⟨rc, old, y, last, ho⟩ := OutputFirst.closed_output_factored_witness M hc
  obtain ⟨group, z, hu⟩ := source_union_of_output M rc old y last ho
  exact ⟨rc, group, z, y, last, hu⟩


def groupFromRc {N : Nat} (rc : Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (a b : Fin N) : Prop :=
  ∃ i ∈ sources, rc i a b

def routesFromZ {N : Nat} (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a p' : Fin N) : Prop :=
  ∃ out, (∃ i, i < 45 ∧ letter < 19 ∧ (target, out) ∈ stepRows i letter) ∧
    z (sourceSet target letter out) out a p'

theorem canonical_collectors {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (h : Rows M rc group z y last) :
    Rows M rc (groupFromRc rc) z (routesFromZ z) last := by
  refine ⟨h.initial, ?_, ?_, ?_, ?_, h.short, h.long, h.last_output⟩
  · intro sources hactive i hi a b hrc
    exact ⟨i, hi, hrc⟩
  · intro sources out happ a b p' hg hd
    rcases hg with ⟨i, hi, hrc⟩
    have hg' := h.collect_sources sources ⟨out, happ⟩ i hi a b hrc
    exact h.output sources out happ a b p' hg' hd
  · intro i hi letter ha row hr a p' hz
    exact ⟨row.2, ⟨i, hi, ha, hr⟩, hz⟩
  · intro target letter htarget a p p' hy hd
    rcases hy with ⟨out, ⟨i, hi, ha, hr⟩, hz⟩
    have hy' := h.route i hi letter ha (target, out) hr a p' hz
    exact h.input target letter htarget a p p' hy' hd

#print axioms sourceSet_mem_iff
#print axioms output_of_source_union
#print axioms source_union_of_output
#print axioms output_iff_source_union
#print axioms native_iff_source_union
#print axioms closed_source_union_witness
#print axioms canonical_collectors
end Agent104.DFASafety.NativeVendor.SourceUnion
