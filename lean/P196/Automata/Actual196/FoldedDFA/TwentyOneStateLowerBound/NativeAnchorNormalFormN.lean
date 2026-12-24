import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.QueryAssignments
import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.FiniteInjectionExtension

/-! The constructor's twenty anchor labels are without loss of generality
for every original actual196 DFA, including DFA22. Only those twenty labels
are fixed. The21-state four-case restriction is not imposed. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate DFARelabeling
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Natural-valued labels avoid a proof-dependent embedding into Fin N. -/
def NativeAnchorLabelsN {N : Nat} (M : DFA N) : Prop :=
  ∀ i : Fin 20, (anchor M i).val = nativeLabelValue i.val

private theorem nativeValue_lt (i : Fin 20) :
    nativeLabelValue i.val < 20 := by
  have hi := i.isLt
  unfold nativeLabelValue
  split
  · omega
  · split <;> omega

private theorem nativeValue_injective (i j : Fin 20)
    (he : nativeLabelValue i.val = nativeLabelValue j.val) : i = j := by
  apply Fin.ext
  unfold nativeLabelValue at he
  by_cases hi : i.val = 7 <;>
    by_cases hj : j.val = 7 <;>
    by_cases hil : i.val < 7 <;>
    by_cases hjl : j.val < 7 <;>
    simp [hi, hj, hil, hjl] at he <;> omega

/-- Every original closed/safe actual196 invariant has a state-renamed
representative with the constructor labels and exactly the same complete
accepted language. The existing anchor-injectivity result supplies20≤N. -/
theorem exists_native_anchor_normal_formN {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA N, Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN R ∧ (∀ w : Word, R.accepts w ↔ M.accepts w) := by
  have ha := anchors_injective M hc hs hseed
  have hN : 20 ≤ N := fin_injective_le 20 N (anchor M) ha
  let target : Fin 20 → Fin N := fun i =>
    ⟨nativeLabelValue i.val, Nat.lt_of_lt_of_le (nativeValue_lt i) hN⟩
  have ht : ∀ i j, target i = target j → i = j := by
    intro i j he
    exact nativeValue_injective i j (congrArg (fun z : Fin N => z.val) he)
  obtain ⟨forward, backward, hinv, hright, hanchor⟩ :=
    finite_injections_extend 20 (anchor M) target ha ht
  have hempty : anchor M (7 : Fin 20) = M.start := by
    change M.run M.start [] = M.start
    rfl
  have hzero : target (7 : Fin 20) = M.start := by
    apply Fin.ext
    rfl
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
  have hstate : anchor R i = target i := hr.trans (hanchor i)
  exact congrArg (fun z : Fin N => z.val) hstate

theorem native_anchor_existence_iffN {N : Nat} :
    (∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩) ↔
    (∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN M) := by
  constructor
  · intro h
    rcases h with ⟨M, hc, hs, hseed⟩
    obtain ⟨R, hrc, hrs, hrseed, hlabels, _⟩ :=
      exists_native_anchor_normal_formN M hc hs hseed
    exact ⟨R, hrc, hrs, hrseed, hlabels⟩
  · intro h
    rcases h with ⟨M, hc, hs, hseed, _⟩
    exact ⟨M, hc, hs, hseed⟩

/-- A proved refutation of the labelled interface transfers at the same
arbitrary state count. No such refutation is assumed as an axiom. -/
theorem no_dfa_of_native_refutationN {N : Nat}
    (hrefute : ∀ R : DFA N, Closed R → Safe R →
      R.accepts ⟨[7], some 18⟩ → NativeAnchorLabelsN R → False)
    (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : False := by
  obtain ⟨R, hrc, hrs, hrseed, hlabels, _⟩ :=
    exists_native_anchor_normal_formN M hc hs hseed
  exact hrefute R hrc hrs hrseed hlabels

#print axioms exists_native_anchor_normal_formN
#print axioms native_anchor_existence_iffN
#print axioms no_dfa_of_native_refutationN
end Agent104.DFASafety.TwentyOneStateLowerBound
