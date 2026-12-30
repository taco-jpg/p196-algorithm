import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.QueryAssignments
import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Relabeling

/-! The actual196 anchor convention is without loss of generality for DFA21.
This proof reuses the existing twenty-prefix injectivity theorem. It fills
the one remaining state, fixes the original zero start state, and preserves
the accepted language on every original Word. No CNF completeness or
refutation, invariant witness, or unconditional 22-state bound is asserted. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate DFARelabeling
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def nativeIndex (i : Fin 20) : Fin 20 :=
  ⟨if i.val = 0 then 7 else if i.val ≤ 7 then i.val - 1 else i.val, by
    have hi := i.isLt
    split
    · decide
    · split <;> omega⟩

private theorem native_label_lt :
    ∀ i : Fin 20, (nativeAnchorLabel i).val < 20 := by
  decide +kernel

private theorem native_index_label :
    ∀ i : Fin 20,
      nativeIndex ⟨(nativeAnchorLabel i).val, native_label_lt i⟩ = i := by
  decide +kernel

private theorem native_index_injective :
    ∀ i j : Fin 20, nativeIndex i = nativeIndex j → i = j := by
  decide +kernel

/-- Counting uses the existing elementary finite-injection bound. -/
private theorem missing_value (f : Fin 20 → Fin 21) :
    ∃ s : Fin 21, ∀ i : Fin 20, f i ≠ s := by
  classical
  by_cases hm : ∃ s : Fin 21, ∀ i : Fin 20, f i ≠ s
  · exact hm
  · exfalso
    have hcover (s : Fin 21) : ∃ i : Fin 20, f i = s := by
      by_cases h : ∃ i : Fin 20, f i = s
      · exact h
      · exact False.elim (hm ⟨s, fun i hi => h ⟨i, hi⟩⟩)
    let g : Fin 21 → Fin 20 := fun s => Classical.choose (hcover s)
    have hg (s : Fin 21) : f (g s) = s := Classical.choose_spec (hcover s)
    have hinj : ∀ i j, g i = g j → i = j := by
      intro i j he
      calc
        i = f (g i) := (hg i).symm
        _ = f (g j) := congrArg f he
        _ = j := hg j
    have hbound := fin_injective_le 21 20 g hinj
    omega

private def complete (f : Fin 20 → Fin 21) (extra : Fin 21)
    (i : Fin 21) : Fin 21 :=
  if h : i.val < 20 then f ⟨i.val, h⟩ else extra

private theorem complete_injective (f : Fin 20 → Fin 21) (extra : Fin 21)
    (hf : ∀ i j, f i = f j → i = j)
    (hx : ∀ i, f i ≠ extra) :
    ∀ i j, complete f extra i = complete f extra j → i = j := by
  intro i j he
  by_cases hi : i.val < 20
  · by_cases hj : j.val < 20
    · have h : f ⟨i.val, hi⟩ = f ⟨j.val, hj⟩ := by
        simpa only [complete, dif_pos hi, dif_pos hj] using he
      exact Fin.ext (congrArg (fun z : Fin 20 => z.val) (hf _ _ h))
    · have h : f ⟨i.val, hi⟩ = extra := by
        simpa only [complete, dif_pos hi, dif_neg hj] using he
      exact False.elim (hx _ h)
  · by_cases hj : j.val < 20
    · have h : extra = f ⟨j.val, hj⟩ := by
        simpa only [complete, dif_neg hi, dif_pos hj] using he
      exact False.elim (hx _ h.symm)
    · apply Fin.ext
      have hib := i.isLt
      have hjb := j.isLt
      omega

private theorem square_surjective {N : Nat} (f : Fin N → Fin N)
    (hf : ∀ i j, f i = f j → i = j) (s : Fin N) :
    ∃ i, f i = s := by
  classical
  by_cases hex : ∃ i, f i = s
  · exact hex
  · exfalso
    have hmiss : ∀ i, f i ≠ s := fun i hi => hex ⟨i, hi⟩
    let g : Fin (N + 1) → Fin N := fun i =>
      if h : i.val < N then f ⟨i.val, h⟩ else s
    have hg : ∀ i j, g i = g j → i = j := by
      intro i j he
      by_cases hi : i.val < N
      · by_cases hj : j.val < N
        · have h : f ⟨i.val, hi⟩ = f ⟨j.val, hj⟩ := by
            simpa only [g, dif_pos hi, dif_pos hj] using he
          exact Fin.ext (congrArg (fun z : Fin N => z.val) (hf _ _ h))
        · have h : f ⟨i.val, hi⟩ = s := by
            simpa only [g, dif_pos hi, dif_neg hj] using he
          exact False.elim (hmiss _ h)
      · by_cases hj : j.val < N
        · have h : s = f ⟨j.val, hj⟩ := by
            simpa only [g, dif_neg hi, dif_pos hj] using he
          exact False.elim (hmiss _ h.symm)
        · apply Fin.ext
          have hib := i.isLt
          have hjb := j.isLt
          omega
    have hbound := fin_injective_le (N + 1) N g hg
    omega

/-- A language-equivalent representative satisfies the constructor labels.
The preserved language includes all original words, not only sampled ones. -/
theorem exists_native_anchor_normal_form (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA 21, Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabels R ∧ (∀ w : Word, R.accepts w ↔ M.accepts w) := by
  classical
  have ha := anchors_injective M hc hs hseed
  let f : Fin 20 → Fin 21 := fun i => anchor M (nativeIndex i)
  have hf : ∀ i j, f i = f j → i = j := by
    intro i j he
    exact native_index_injective i j (ha _ _ he)
  obtain ⟨extra, hextra⟩ := missing_value f
  let backward : Fin 21 → Fin 21 := complete f extra
  have hb : ∀ i j, backward i = backward j → i = j :=
    complete_injective f extra hf hextra
  have honto (s : Fin 21) : ∃ i, backward i = s :=
    square_surjective backward hb s
  let forward : Fin 21 → Fin 21 := fun s => Classical.choose (honto s)
  have hinv (s : Fin 21) : backward (forward s) = s :=
    Classical.choose_spec (honto s)
  have hright (i : Fin 21) : forward (backward i) = i :=
    hb _ _ (hinv (backward i))
  have hback (i : Fin 20) : backward (nativeAnchorLabel i) = anchor M i := by
    dsimp only [backward, complete]
    rw [dif_pos (native_label_lt i)]
    change anchor M (nativeIndex ⟨(nativeAnchorLabel i).val, native_label_lt i⟩) =
      anchor M i
    rw [native_index_label i]
  have hanchor (i : Fin 20) : forward (anchor M i) = nativeAnchorLabel i := by
    calc
      forward (anchor M i) = forward (backward (nativeAnchorLabel i)) :=
        congrArg forward (hback i).symm
      _ = nativeAnchorLabel i := hright _
  have hempty : anchor M (7 : Fin 20) = M.start := by
    change M.run M.start [] = M.start
    rfl
  have hzero : nativeAnchorLabel (7 : Fin 20) = M.start := by rfl
  have hstart : forward M.start = M.start := by
    have h := hanchor (7 : Fin 20)
    rw [hempty, hzero] at h
    exact h
  let R := relabel M forward backward
  have hlang (w : Word) : R.accepts w ↔ M.accepts w :=
    accepts_relabel M forward backward hinv hstart w
  refine ⟨R, closed_relabel M forward backward hinv hstart hc,
    safe_relabel M forward backward hinv hstart hs, (hlang _).2 hseed, ?_, hlang⟩
  intro i
  have hr := run_relabel M forward backward hinv M.start
    (TwentyStateLowerBound.certificate.«prefix» i)
  rw [hstart] at hr
  change R.run M.start (TwentyStateLowerBound.certificate.«prefix» i) =
    nativeAnchorLabel i
  exact hr.trans (hanchor i)

/-- The four constructor cases are exhaustive up to a full-language-preserving
renaming of any original closed/safe actual196 DFA21. -/
theorem exists_four_case_normal_form (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA 21, Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabels R ∧ (∀ w : Word, R.accepts w ↔ M.accepts w) ∧
      (queryValues R = (19, 16, 17, 20) ∨
       queryValues R = (20, 16, 17, 19) ∨
       queryValues R = (19, 20, 17, 16) ∨
       queryValues R = (19, 16, 20, 10)) := by
  obtain ⟨R, hrc, hrs, hrseed, hlabels, hlang⟩ :=
    exists_native_anchor_normal_form M hc hs hseed
  exact ⟨R, hrc, hrs, hrseed, hlabels, hlang,
    four_labelled_query_assignments R hrc hrs hrseed hlabels⟩

theorem native_anchor_existence_iff :
    (∃ M : DFA 21, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩) ↔
    (∃ M : DFA 21, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabels M) := by
  constructor
  · intro h
    rcases h with ⟨M, hc, hs, hseed⟩
    obtain ⟨R, hrc, hrs, hrseed, hlabels, _⟩ :=
      exists_native_anchor_normal_form M hc hs hseed
    exact ⟨R, hrc, hrs, hrseed, hlabels⟩
  · intro h
    rcases h with ⟨M, hc, hs, hseed, _⟩
    exact ⟨M, hc, hs, hseed⟩

/-- Any future refutation of the labelled constructor interface applies to
every original DFA21 satisfying the same mathematical premises. -/
theorem no_dfa21_of_native_refutation
    (hrefute : ∀ R : DFA 21, Closed R → Safe R →
      R.accepts ⟨[7], some 18⟩ → NativeAnchorLabels R → False)
    (M : DFA 21) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : False := by
  obtain ⟨R, hrc, hrs, hrseed, hlabels, _⟩ :=
    exists_native_anchor_normal_form M hc hs hseed
  exact hrefute R hrc hrs hrseed hlabels

/-- Conditional transfer only: the labelled refutation is an explicit
premise, not a proved fact or an assumed axiom. -/
theorem twenty_two_of_native_refutation
    (hrefute : ∀ R : DFA 21, Closed R → Safe R →
      R.accepts ⟨[7], some 18⟩ → NativeAnchorLabels R → False)
    {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 22 ≤ N := by
  have h21 := twenty_one_states_for_actual196_folded_invariant M hc hs hseed
  by_cases he : N = 21
  · subst N
    exact False.elim (no_dfa21_of_native_refutation hrefute M hc hs hseed)
  · omega

#print axioms exists_native_anchor_normal_form
#print axioms exists_four_case_normal_form
#print axioms native_anchor_existence_iff
#print axioms no_dfa21_of_native_refutation
#print axioms twenty_two_of_native_refutation
end Agent104.DFASafety.TwentyOneStateLowerBound
