import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.QueryDistinctness
import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.UniversalConstraint

/-! Four possible assignments in the existing 21-state constructor's label
convention. The twenty anchor labels are an explicit hypothesis. No claim
of an invariant's existence or of a further state lower bound is made. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The constructor puts the empty prefix first, preserving all other
prefixes in the order of the existing twenty-prefix certificate. -/
def nativeLabelValue (i : Nat) : Nat :=
  if i = 7 then 0 else if i < 7 then i + 1 else i

def nativeAnchorLabel (i : Fin 20) : Fin 21 :=
  ⟨nativeLabelValue i.val, by
    have hi := i.isLt
    unfold nativeLabelValue
    split
    · omega
    · split <;> omega⟩

def NativeAnchorLabels (M : DFA 21) : Prop :=
  ∀ i : Fin 20, anchor M i = nativeAnchorLabel i

private theorem native_labels_cover (M : DFA 21) (hl : NativeAnchorLabels M)
    (s : Fin 21) : (∃ i : Fin 20, s = anchor M i) ∨ s.val = 20 := by
  by_cases h20 : s.val = 20
  · exact Or.inr h20
  · have hslt : s.val < 20 := by have h := s.isLt; omega
    apply Or.inl
    by_cases h0 : s.val = 0
    · refine ⟨7, ?_⟩
      rw [hl 7]
      apply Fin.ext
      simpa [nativeAnchorLabel, nativeLabelValue] using h0
    · by_cases h7 : s.val ≤ 7
      · let i : Fin 20 := ⟨s.val - 1, by omega⟩
        refine ⟨i, ?_⟩
        rw [hl i]
        apply Fin.ext
        change s.val = nativeLabelValue (s.val - 1)
        have hn : s.val - 1 ≠ 7 := by omega
        have ht : s.val - 1 < 7 := by omega
        simp only [nativeLabelValue, if_neg hn, if_pos ht]
        omega
      · let i : Fin 20 := ⟨s.val, hslt⟩
        refine ⟨i, ?_⟩
        rw [hl i]
        apply Fin.ext
        change s.val = nativeLabelValue s.val
        have hn : s.val ≠ 7 := by omega
        have ht : ¬ s.val < 7 := by omega
        simp [nativeLabelValue, hn, ht]

private theorem first_three_query_domain (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hl : NativeAnchorLabels M) (q : Fin 4) (hq : q.val < 3) :
    M.run M.start (queryPrefix q) = anchor M (forcedAnchor q) ∨
      (M.run M.start (queryPrefix q)).val = 20 := by
  rcases native_labels_cover M hl (M.run M.start (queryPrefix q)) with ⟨i, hi⟩ | he
  · by_cases hf : i = forcedAnchor q
    · subst i
      exact Or.inl hi
    · have hn := query_distinguishes M hc hs hseed q i hf
      have hq3 : q.val ≠ 3 := by omega
      have hn' : M.run M.start (queryPrefix q) ≠ anchor M i := by
        simpa [comparisonOtherPrefix, hq3, anchor] using hn
      exact False.elim (hn' hi)
  · exact Or.inr he

private theorem time19_query_domain (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hl : NativeAnchorLabels M) :
    (M.run M.start [6, 10, 4, 4, 6]).val = 10 ∨
    (M.run M.start [6, 10, 4, 4, 6]).val = 16 ∨
    (M.run M.start [6, 10, 4, 4, 6]).val = 19 ∨
    (M.run M.start [6, 10, 4, 4, 6]).val = 20 := by
  rcases native_labels_cover M hl (M.run M.start [6, 10, 4, 4, 6]) with ⟨i, hi⟩ | he
  · by_cases h10 : i = 10
    · subst i
      apply Or.inl
      rw [hi, hl 10]
      rfl
    · by_cases h16 : i = 16
      · subst i
        apply Or.inr; apply Or.inl
        rw [hi, hl 16]
        rfl
      · by_cases h19 : i = 19
        · subst i
          apply Or.inr; apply Or.inr; apply Or.inl
          rw [hi, hl 19]
          rfl
        · have hn := query_distinguishes M hc hs hseed 3 i h10
          have h16v : i.val ≠ 16 := fun h => h16 (Fin.ext h)
          have h19v : i.val ≠ 19 := fun h => h19 (Fin.ext h)
          have hn' : M.run M.start [6, 10, 4, 4, 6] ≠ anchor M i := by
            simpa [queryPrefix, comparisonOtherPrefix, h16v, h19v, anchor] using hn
          exact False.elim (hn' hi)
  · exact Or.inr (Or.inr (Or.inr he))


/-- The finite domain and inequality constraints admit only these tuples. -/
theorem four_numeric_assignments (a b c d : Nat)
    (ha : a = 19 ∨ a = 20) (hb : b = 16 ∨ b = 20)
    (hc : c = 17 ∨ c = 20) (hd : d = 10 ∨ d = 16 ∨ d = 19 ∨ d = 20)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (htransfer : c ≠ 17 ∨ d ≠ 10) :
    (a, b, c, d) = (19, 16, 17, 20) ∨
    (a, b, c, d) = (20, 16, 17, 19) ∨
    (a, b, c, d) = (19, 20, 17, 16) ∨
    (a, b, c, d) = (19, 16, 20, 10) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      simp_all

def queryValues (M : DFA 21) : Nat × Nat × Nat × Nat :=
  ((M.run M.start [6, 13]).val, (M.run M.start [4, 11]).val,
   (M.run M.start [13]).val, (M.run M.start [6, 10, 4, 4, 6]).val)

/-- Necessary assignments in the constructor's explicitly fixed labels.
No tuple is asserted to extend to a satisfying full invariant. -/
theorem four_labelled_query_assignments (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)
    (hl : NativeAnchorLabels M) :
    queryValues M = (19, 16, 17, 20) ∨
    queryValues M = (20, 16, 17, 19) ∨
    queryValues M = (19, 20, 17, 16) ∨
    queryValues M = (19, 16, 20, 10) := by
  have ha : (M.run M.start [6, 13]).val = 19 ∨
      (M.run M.start [6, 13]).val = 20 := by
    rcases first_three_query_domain M hc hs hseed hl 0 (by decide) with he | he
    · apply Or.inl
      change M.run M.start [6, 13] = anchor M 19 at he
      rw [he, hl 19]
      rfl
    · exact Or.inr he
  have hb : (M.run M.start [4, 11]).val = 16 ∨
      (M.run M.start [4, 11]).val = 20 := by
    rcases first_three_query_domain M hc hs hseed hl 1 (by decide) with he | he
    · apply Or.inl
      change M.run M.start [4, 11] = anchor M 16 at he
      rw [he, hl 16]
      rfl
    · exact Or.inr he
  have hcq : (M.run M.start [13]).val = 17 ∨
      (M.run M.start [13]).val = 20 := by
    rcases first_three_query_domain M hc hs hseed hl 2 (by decide) with he | he
    · apply Or.inl
      change M.run M.start [13] = anchor M 17 at he
      rw [he, hl 17]
      rfl
    · exact Or.inr he
  have hd := time19_query_domain M hc hs hseed hl
  have hab : (M.run M.start [6, 13]).val ≠ (M.run M.start [4, 11]).val :=
    fun h => state613_ne_state411 M hc hs hseed (Fin.ext h)
  have hac : (M.run M.start [6, 13]).val ≠ (M.run M.start [13]).val :=
    fun h => state613_ne_state13 M hc hs hseed (Fin.ext h)
  have hbc : (M.run M.start [4, 11]).val ≠ (M.run M.start [13]).val :=
    fun h => state411_ne_state13 M hc hs hseed (Fin.ext h)
  have hda : (M.run M.start [6, 10, 4, 4, 6]).val ≠ (M.run M.start [6, 13]).val :=
    fun h => time19_ne_state613 M hc hs hseed (Fin.ext h)
  have hdb : (M.run M.start [6, 10, 4, 4, 6]).val ≠ (M.run M.start [4, 11]).val :=
    fun h => time19_ne_state411 M hc hs hseed (Fin.ext h)
  have hdc : (M.run M.start [6, 10, 4, 4, 6]).val ≠ (M.run M.start [13]).val :=
    fun h => time19_ne_state13 M hc hs hseed (Fin.ext h)
  have ht : (M.run M.start [13]).val ≠ 17 ∨
      (M.run M.start [6, 10, 4, 4, 6]).val ≠ 10 := by
    rcases actual196_necessary_state_disjunction M hc hs hseed with hn | hn
    · apply Or.inl
      intro he
      apply hn
      change M.run M.start [13] = anchor M 17
      rw [hl 17]
      apply Fin.ext
      exact he
    · apply Or.inr
      intro he
      apply hn
      change M.run M.start [6, 10, 4, 4, 6] = anchor M 10
      rw [hl 10]
      apply Fin.ext
      exact he
  exact four_numeric_assignments _ _ _ _ ha hb hcq hd hab hac hbc hda hdb hdc ht

#print axioms four_numeric_assignments
#print axioms four_labelled_query_assignments
end Agent104.DFASafety.TwentyOneStateLowerBound
