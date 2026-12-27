import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeVendorWitness

/-! Exact existential sharing of the original native closure obligations. -/
namespace Agent104.DFASafety.NativeVendor.Factored
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def EdgeTarget (j out : Nat) : Prop :=
  ∃ i, i < 45 ∧ ∃ letter, letter < 19 ∧ (j, out) ∈ stepRows i letter

def LongTarget (out slot : Nat) : Prop :=
  ∃ i, i < 45 ∧ ∃ z, z < 11 ∧
    ∃ row ∈ finishRows i z, row.extra = some out ∧ row.slot = slot

structure Rows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) : Prop where
  initial : rc 0 M.start M.start
  input : ∀ i, i < 45 → ∀ letter, letter < 19 → stepRows i letter ≠ [] →
    ∀ a b p : Fin N, rc i a b → M.step a letter = p → x i letter p b
  collect : ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ row ∈ stepRows i letter, ∀ p b : Fin N,
      x i letter p b → y row.1 row.2 p b
  edge : ∀ j out, EdgeTarget j out → ∀ p b p' : Fin N,
    y j out p b → M.step b out = p' → rc j p p'
  short : ∀ i, i < 45 → ∀ z, z < 11 →
    ∀ row ∈ finishRows i z, row.extra = none → ∀ a b : Fin N,
      rc i a b → M.final a (slotCenter z) = true →
        M.final b (slotCenter row.slot) = true
  long : ∀ i, i < 45 → ∀ z, z < 11 →
    ∀ row ∈ finishRows i z, ∀ out, row.extra = some out → ∀ a b : Fin N,
      rc i a b → M.final a (slotCenter z) = true → last out row.slot b
  last_output : ∀ out slot, LongTarget out slot → ∀ b p : Fin N,
    last out slot b → M.step b out = p → M.final p (slotCenter slot) = true

theorem native_of_factored {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (h : Rows M rc x y last) :
    NativeClosureRows M rc x := by
  refine ⟨h.initial, h.input, ?_, ?_⟩
  · intro i hi letter ha row hr p b p' hx hd
    exact h.edge row.1 row.2 ⟨i, hi, letter, ha, hr⟩ p b p'
      (h.collect i hi letter ha row hr p b hx) hd
  · intro i hi z hz row hr a b hrc hf
    cases he : row.extra with
    | none =>
      have ht := h.short i hi z hz row hr he a b hrc hf
      simpa only [he, Option.toList, DFA.run] using ht
    | some out =>
      have hl := h.long i hi z hz row hr out he a b hrc hf
      have target : LongTarget out row.slot := ⟨i, hi, z, hz, row, hr, he, rfl⟩
      have ht := h.last_output out row.slot target b (M.step b out) hl rfl
      simpa only [he, Option.toList, DFA.run] using ht

theorem factored_of_native {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) (h : NativeClosureRows M rc x) :
    ∃ y : Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop, Rows M rc x y last := by
  let y : Nat → Nat → Fin N → Fin N → Prop := fun j out p b =>
    ∃ i, i < 45 ∧ ∃ letter, letter < 19 ∧
      (j, out) ∈ stepRows i letter ∧ x i letter p b
  let last : Nat → Nat → Fin N → Prop := fun out slot b =>
    M.final (M.step b out) (slotCenter slot) = true
  refine ⟨y, last, h.initial, h.input, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi letter ha row hr p b hx
    exact ⟨i, hi, letter, ha, hr, hx⟩
  · intro j out htarget p b p' hy hd
    rcases hy with ⟨i, hi, letter, ha, hr, hx⟩
    exact h.edge i hi letter ha (j, out) hr p b p' hx hd
  · intro i hi z hz row hr he a b hrc hf
    have ht := h.terminal i hi z hz row hr a b hrc hf
    simpa only [he, Option.toList, DFA.run] using ht
  · intro i hi z hz row hr out he a b hrc hf
    have ht := h.terminal i hi z hz row hr a b hrc hf
    change M.final (M.step b out) (slotCenter row.slot) = true
    simpa only [he, Option.toList, DFA.run] using ht
  · intro out slot htarget b p hl hd
    change M.final (M.step b out) (slotCenter slot) = true at hl
    rw [hd] at hl
    exact hl

theorem factored_iff_native {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) :
    (∃ y : Nat → Nat → Fin N → Fin N → Prop,
      ∃ last : Nat → Nat → Fin N → Prop, Rows M rc x y last) ↔
        NativeClosureRows M rc x := by
  constructor
  · rintro ⟨y, last, h⟩
    exact native_of_factored M rc x y last h
  · exact factored_of_native M rc x

theorem closed_factored_closure_witness {N : Nat} (M : DFA N) (hc : Closed M) :
    ∃ rc : Nat → Fin N → Fin N → Prop,
    ∃ x : Nat → Nat → Fin N → Fin N → Prop,
    ∃ y : Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop, Rows M rc x y last := by
  obtain ⟨rc, x, h⟩ := closed_native_closure_witness M hc
  obtain ⟨y, last, hf⟩ := factored_of_native M rc x h
  exact ⟨rc, x, y, last, hf⟩

#print axioms native_of_factored
#print axioms factored_of_native
#print axioms factored_iff_native
#print axioms closed_factored_closure_witness
end Agent104.DFASafety.NativeVendor.Factored
