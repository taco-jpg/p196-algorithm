import P196.FoldedDFAMonitor.NativeEncodingCompleteness.FactoredNativeClosure

/-! Output-first factoring of the same original native closure witness. -/
namespace Agent104.DFASafety.NativeVendor.OutputFirst
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def SourceOutput (i out : Nat) : Prop :=
  i < 45 ∧ ∃ letter, letter < 19 ∧ ∃ target, (target, out) ∈ stepRows i letter

def TargetInput (target letter : Nat) : Prop :=
  ∃ i, i < 45 ∧ letter < 19 ∧ ∃ out, (target, out) ∈ stepRows i letter

structure Rows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) : Prop where
  initial : rc 0 M.start M.start
  output : ∀ i out, SourceOutput i out → ∀ a b p' : Fin N,
    rc i a b → M.step b out = p' → z i out a p'
  collect : ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ row ∈ stepRows i letter, ∀ a p' : Fin N,
      z i row.2 a p' → y row.1 letter a p'
  input : ∀ target letter, TargetInput target letter → ∀ a p p' : Fin N,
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

theorem native_of_output_factored {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (h : Rows M rc z y last) :
    ∃ x : Nat → Nat → Fin N → Fin N → Prop, NativeClosureRows M rc x := by
  let x : Nat → Nat → Fin N → Fin N → Prop := fun i letter p b =>
    ∃ a : Fin N, rc i a b ∧ M.step a letter = p
  refine ⟨x, h.initial, ?_, ?_, ?_⟩
  · intro i hi letter ha hactive a b p hrc hd
    exact ⟨a, hrc, hd⟩
  · intro i hi letter ha row hr p b p' hx hd
    rcases hx with ⟨a, hrc, hin⟩
    have hz := h.output i row.2 ⟨hi, letter, ha, row.1, hr⟩ a b p' hrc hd
    have hy := h.collect i hi letter ha row hr a p' hz
    exact h.input row.1 letter ⟨i, hi, ha, row.2, hr⟩ a p p' hy hin
  · intro i hi slot hs row hr a b hrc hf
    cases he : row.extra with
    | none =>
      have ht := h.short i hi slot hs row hr he a b hrc hf
      simpa only [he, Option.toList, DFA.run] using ht
    | some out =>
      have hl := h.long i hi slot hs row hr out he a b hrc hf
      have target : Factored.LongTarget out row.slot :=
        ⟨i, hi, slot, hs, row, hr, he, rfl⟩
      have ht := h.last_output out row.slot target b (M.step b out) hl rfl
      simpa only [he, Option.toList, DFA.run] using ht

theorem output_factored_of_native {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) (h : NativeClosureRows M rc x) :
    ∃ z : Nat → Nat → Fin N → Fin N → Prop,
    ∃ y : Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop, Rows M rc z y last := by
  let z : Nat → Nat → Fin N → Fin N → Prop := fun i out a p' =>
    ∃ b : Fin N, rc i a b ∧ M.step b out = p'
  let y : Nat → Nat → Fin N → Fin N → Prop := fun target letter a p' =>
    ∃ i, i < 45 ∧ letter < 19 ∧ ∃ out,
      (target, out) ∈ stepRows i letter ∧ z i out a p'
  let last : Nat → Nat → Fin N → Prop := fun out slot b =>
    M.final (M.step b out) (slotCenter slot) = true
  refine ⟨z, y, last, h.initial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i out hsource a b p' hrc hd
    exact ⟨b, hrc, hd⟩
  · intro i hi letter ha row hr a p' hz
    exact ⟨i, hi, ha, row.2, hr, hz⟩
  · intro target letter htarget a p p' hy hd
    rcases hy with ⟨i, hi, ha, out, hr, hz⟩
    rcases hz with ⟨b, hrc, hdb⟩
    have hne : stepRows i letter ≠ [] := by
      intro he
      have hn : (target, out) ∈ ([] : List (Nat × Nat)) := he ▸ hr
      cases hn
    have hx := h.input i hi letter ha hne a b p hrc hd
    exact h.edge i hi letter ha (target, out) hr p b p' hx hdb
  · intro i hi slot hs row hr he a b hrc hf
    have ht := h.terminal i hi slot hs row hr a b hrc hf
    simpa only [he, Option.toList, DFA.run] using ht
  · intro i hi slot hs row hr out he a b hrc hf
    have ht := h.terminal i hi slot hs row hr a b hrc hf
    change M.final (M.step b out) (slotCenter row.slot) = true
    simpa only [he, Option.toList, DFA.run] using ht
  · intro out slot htarget b p hl hd
    change M.final (M.step b out) (slotCenter slot) = true at hl
    rw [hd] at hl
    exact hl

theorem native_iff_output_factored {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) :
    (∃ x : Nat → Nat → Fin N → Fin N → Prop, NativeClosureRows M rc x) ↔
    (∃ z : Nat → Nat → Fin N → Fin N → Prop,
      ∃ y : Nat → Nat → Fin N → Fin N → Prop,
      ∃ last : Nat → Nat → Fin N → Prop, Rows M rc z y last) := by
  constructor
  · rintro ⟨x, h⟩
    exact output_factored_of_native M rc x h
  · rintro ⟨z, y, last, h⟩
    exact native_of_output_factored M rc z y last h

theorem closed_output_factored_witness {N : Nat} (M : DFA N) (hc : Closed M) :
    ∃ rc : Nat → Fin N → Fin N → Prop,
    ∃ z : Nat → Nat → Fin N → Fin N → Prop,
    ∃ y : Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop, Rows M rc z y last := by
  obtain ⟨rc, x, h⟩ := closed_native_closure_witness M hc
  obtain ⟨z, y, last, hf⟩ := output_factored_of_native M rc x h
  exact ⟨rc, z, y, last, hf⟩

#print axioms native_of_output_factored
#print axioms output_factored_of_native
#print axioms native_iff_output_factored
#print axioms closed_output_factored_witness
end Agent104.DFASafety.NativeVendor.OutputFirst
