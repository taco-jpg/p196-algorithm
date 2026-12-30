import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.NativeVendorRows
import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.ProductWitness

/-! Canonical Horn witnesses supply the exact native Rc/X closure clauses.
The native INIT node represents both canonical initial states. Normal native
nodes have one canonical view, so every native transition and terminal row
uses the same source/target DFA states as the original vendor encoder. -/
namespace Agent104.DFASafety.NativeVendor
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeEncodingCompleteness
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def nativeRc {N : Nat} (R : State → Fin N → Fin N → Prop)
    (i : Nat) (a b : Fin N) : Prop :=
  ∀ s ∈ sourceViews i, R s a b

def nativeX {N : Nat} (M : DFA N) (R : State → Fin N → Fin N → Prop)
    (i letter : Nat) (p b : Fin N) : Prop :=
  ∃ a : Fin N, nativeRc R i a b ∧ M.step a letter = p

theorem native_start {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (hR : Horn M R) :
    nativeRc R 0 M.start M.start := by
  intro s hs
  change s ∈ [initial 0, initial 1] at hs
  rcases List.mem_cons.mp hs with hs | hs
  · subst s
    exact hR.starts 0 (by decide)
  · have he : s = initial 1 := List.mem_singleton.mp hs
    subst s
    exact hR.starts 1 (by decide)

theorem native_input_link {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (i letter : Nat) (a b p : Fin N)
    (hr : nativeRc R i a b) (hd : M.step a letter = p) :
    nativeX M R i letter p b :=
  ⟨a, hr, hd⟩

theorem native_edge_link {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (hR : Horn M R)
    (i letter : Nat) (hi : i < 45) (ha : letter < 19)
    (row : Nat × Nat) (hrow : row ∈ stepRows i letter)
    (p b p' : Fin N) (hx : nativeX M R i letter p b)
    (hd : M.step b row.2 = p') : nativeRc R row.1 p p' := by
  rcases native_step_rows_sound i letter hi ha row hrow with ⟨hbound, s, hs, ht, ho⟩
  rcases hx with ⟨a, hr, hp⟩
  let edge : Table.Edge := ⟨s, letter, row.2, regularView row.1⟩
  have he : edge ∈ Table.edges := by
    apply (Table.edge_mem_iff s (regularView row.1) letter row.2).2
    exact ⟨native_views_mem i hi s hs, ht, ho⟩
  have next := hR.edges edge he a b (hr s hs)
  change R (regularView row.1) (M.step a letter) (M.step b row.2) at next
  rw [hp, hd] at next
  intro u hu
  have hn : row.1 ≠ 0 := by omega
  simp only [sourceViews, if_neg hn, List.mem_singleton] at hu
  subst u
  exact next

theorem native_terminal_link {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (hR : Horn M R)
    (i z : Nat) (hi : i < 45) (hz : z < 11)
    (row : FinishRow) (hrow : row ∈ finishRows i z)
    (a b : Fin N) (hr : nativeRc R i a b)
    (hf : M.final a (slotCenter z) = true) :
    M.final (M.run b row.extra.toList) (slotCenter row.slot) = true := by
  rcases native_finish_rows_sound i z hi hz row hrow with ⟨_, s, hs, ht, he, hc⟩
  let terminal : Table.TerminalRow := ⟨s, slotCenter z, row.extra, slotCenter row.slot⟩
  have hm : terminal ∈ Table.terminals := by
    apply (Table.terminal_mem_iff s (slotCenter z) row.extra (slotCenter row.slot)).2
    exact ⟨native_views_mem i hi s hs, ht, he, hc⟩
  exact hR.terminals terminal hm a b (hr s hs) hf

/-- The three actual native closure clause families, before Boolean reification.
The X-input family is emitted only when the source/letter has a native arc. -/
structure NativeClosureRows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) : Prop where
  initial : rc 0 M.start M.start
  input : ∀ i, i < 45 → ∀ letter, letter < 19 → stepRows i letter ≠ [] →
    ∀ a b p : Fin N, rc i a b → M.step a letter = p → x i letter p b
  edge : ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ row ∈ stepRows i letter, ∀ p b p' : Fin N,
      x i letter p b → M.step b row.2 = p' → rc row.1 p p'
  terminal : ∀ i, i < 45 → ∀ z, z < 11 →
    ∀ row ∈ finishRows i z, ∀ a b : Fin N,
      rc i a b → M.final a (slotCenter z) = true →
        M.final (M.run b row.extra.toList) (slotCenter row.slot) = true

/-- Every original closed DFA supplies a witness for the native45-state
full-closure encoder. No finite SAT instance or solver verdict is assumed. -/
theorem closed_native_closure_witness {N : Nat} (M : DFA N) (hc : Closed M) :
    ∃ rc : Nat → Fin N → Fin N → Prop,
    ∃ x : Nat → Nat → Fin N → Fin N → Prop, NativeClosureRows M rc x := by
  let R := ProductReachable M
  have hR : Horn M R := productReachable_horn M hc
  refine ⟨nativeRc R, nativeX M R, native_start M R hR, ?_, ?_, ?_⟩
  · intro i hi letter hletter hactive a b p hr hd
    exact native_input_link M R i letter a b p hr hd
  · intro i hi letter hletter row hrow p b p' hx hd
    exact native_edge_link M R hR i letter hi hletter row hrow p b p' hx hd
  · intro i hi z hz row hrow a b hr hf
    exact native_terminal_link M R hR i z hi hz row hrow a b hr hf

#print axioms native_start
#print axioms native_input_link
#print axioms native_edge_link
#print axioms native_terminal_link
#print axioms closed_native_closure_witness
end Agent104.DFASafety.NativeVendor
