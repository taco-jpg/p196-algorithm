import ChainSplit
import SecondLayer
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate Preimage ProductTest
set_option autoImplicit false
set_option Elab.async false
variable {N K : Nat}
def liftedLabels (S : DFA N) (P : DFA K) (a : FinalCell (N*K)) : Bool :=
  greatest (links S) (allowed S) ((unpack P.positive a.1).1,a.2)
theorem liftedLabels_allowed (S : DFA N) (P : DFA K) (a : FinalCell (N*K))
    (h : liftedLabels S P a = true) : allowed (join S P) a = true := by
  change allowed S ((unpack P.positive a.1).1,a.2) = true
  exact greatest_allowed (links S) (allowed S) _ h
theorem lifted_accepts (S : DFA N) (P : DFA K) (w : Word) :
    (overlay (join S P) (liftedLabels S P)).accepts w ↔ (greatestRepair S).accepts w := by
  change (overlay (join S P) (liftedLabels S P)).final
    ((join S P).run (join S P).start w.pairs) w.center = true ↔
    (overlay S (greatest (links S) (allowed S))).final (S.run S.start w.pairs) w.center = true
  rw [join_start,join_run]
  change (if hc : CenterValid w.center then liftedLabels S P
      (pack (S.run S.start w.pairs) (P.run P.start w.pairs),⟨centerCode w.center,centerCode_lt w.center hc⟩) else false) = true ↔
    (if hc : CenterValid w.center then greatest (links S) (allowed S)
      (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt w.center hc⟩) else false) = true
  by_cases hc : CenterValid w.center <;> simp [hc,liftedLabels,unpack_pack]
theorem lifted_closed (S : DFA N) (P : DFA K) : Closed (overlay (join S P) (liftedLabels S P)) := by
  intro L q ha hw
  apply (lifted_accepts S P _).2
  exact greatestRepair_closed S L q ha ((lifted_accepts S P _).1 hw)
theorem greatest_refine_mono (S : DFA N) (P : DFA K) :
    Includes (greatestRepair S) (greatestRepair (join S P)) := by
  intro w hw
  exact greatestRepair_max (join S P) (liftedLabels S P) (liftedLabels_allowed S P)
    (lifted_closed S P) w ((lifted_accepts S P w).2 hw)
theorem greatest_seed_iff (S : DFA N) :
    (greatestRepair S).accepts ⟨[7],some 18⟩ ↔
    ∃ F : FinalCell N → Bool,
      (∀ a, F a = true → allowed S a = true) ∧
      Closed (overlay S F) ∧ (overlay S F).accepts ⟨[7],some 18⟩ := by
  constructor
  · intro hseed
    exact ⟨_,greatest_allowed _ _,greatestRepair_closed S,hseed⟩
  · rintro ⟨F,hsub,hc,hseed⟩
    exact greatestRepair_max S F hsub hc _ hseed
theorem greatest_repair_iff (S : DFA N) (hs : Safe (image S)) :
    checkSparseRepair (greatestRepair S) = true ↔
    ∃ F : FinalCell N → Bool, (∀ a, F a = true → allowed S a = true) ∧
      Closed (overlay S F) ∧ (overlay S F).accepts ⟨[7],some 18⟩ := by
  rw [←greatest_seed_iff]
  constructor
  · intro h
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    exact h.2.1
  · exact greatestRepair_pass S hs
theorem greatest54_seed_excluded : ¬ (greatestRepair learner54).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := repair_conflict (greatestRepair learner54) (greatestRepair_closed learner54)
    (greatestRepair_image_safe learner54 learner_image_safe) h
  exact hn clash_same_state
#print axioms liftedLabels_allowed
#print axioms lifted_accepts
#print axioms lifted_closed
#print axioms greatest_refine_mono
#print axioms greatest_seed_iff
#print axioms greatest_repair_iff
#print axioms greatest54_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
