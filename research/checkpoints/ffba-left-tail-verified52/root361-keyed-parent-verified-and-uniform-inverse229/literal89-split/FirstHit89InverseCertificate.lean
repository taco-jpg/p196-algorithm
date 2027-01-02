import P196.OriginalCountObserver.FirstHit89DepthFiveQuery
import P196.OriginalCountObserver.FirstHit89SupportFive
import P196.OriginalCountObserver.FirstHit89TerminalBranch59
import P196.OriginalCountObserver.FirstHit89TerminalBranch58
import P196.OriginalCountObserver.FirstHit89TerminalBranch57
import P196.OriginalCountObserver.FirstHit89TerminalBranch56
import P196.OriginalCountObserver.FirstHit89TerminalBranch55
import P196.OriginalCountObserver.FirstHit89TerminalBranch54
import P196.OriginalCountObserver.FirstHit89TerminalBranch53
import P196.OriginalCountObserver.FirstHit89TerminalBranch52

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89PrefixFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

private theorem complete0 : Complete nextFast compactInitial 6 query0 answers0 := by
  apply split_checked nextFast compactInitial (carrierValues reach5) 5
    query0 answers0 supported5
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inr ⟨query1, answers1, ?_, complete1, ?_⟩
    · exact pullback_from_sources 0 (carrierValues reach5)
        query0 query1 choose0_0
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query52, answers52, ?_, complete52, ?_⟩
    · exact pullback_from_sources 1 (carrierValues reach5)
        query0 query52 choose0_1
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query53, answers53, ?_, complete53, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach5)
        query0 query53 choose0_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query54, answers54, ?_, complete54, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach5)
        query0 query54 choose0_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query55, answers55, ?_, complete55, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach5)
        query0 query55 choose0_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query56, answers56, ?_, complete56, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach5)
        query0 query56 choose0_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query57, answers57, ?_, complete57, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach5)
        query0 query57 choose0_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query58, answers58, ?_, complete58, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach5)
        query0 query58 choose0_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query59, answers59, ?_, complete59, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach5)
        query0 query59 choose0_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩

theorem target_query_checked :
    test query0 (run nextFast hitTarget.pairs compactInitial) = true := by
  decide +kernel

private theorem ready_pair_bounds (w : Word) (hw : Ready w) :
    ∀ a, a ∈ w.pairs → a < 19 := by
  intro a ha
  have hf := congrArg Word.pairs (ready_fold hw)
  rw [← hf] at ha
  change a ∈ List.ofFn (fun i : Fin (width w / 2) => columns w i.val) at ha
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
  have hib : i.val < width w :=
    Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self (width w) 2)
  have hb := hw.2.2.1 ⟨i.val, hib⟩
  change columns w i.val ≤ 18 at hb
  rw [hi] at hb
  omega

private theorem ready_eligible (w : Word) (hw : Ready w) (n : Nat)
    (hlen : w.pairs.length = n) : Eligible n w.pairs := by
  refine ⟨hlen, ready_pair_bounds w hw, ?_⟩
  cases he : w.pairs with
  | nil => exact True.intro
  | cons a xs =>
    have hh := hw.2.1
    change 0 < (w.pairs ++ w.center.toList ++ w.pairs.reverse).getD 0 0 at hh
    rw [he] at hh
    exact hh

theorem query_of_full_signature (w : Word)
    (hw : ∀ a, a ∈ w.pairs → a < 19)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    test query0 (run nextFast w.pairs compactInitial) = true := by
  have ht : ∀ a, a ∈ hitTarget.pairs → a < 19 := by decide +kernel
  have hs := fast_membership_of_full w hitTarget hw ht he
  have hq := (test_exact query0 _).mp target_query_checked
  apply (test_exact query0 _).mpr
  constructor
  · intro s h
    exact hq.1 s ((hs s).mp h)
  · intro i
    obtain ⟨s, hmem, hhit⟩ := hq.2 i
    exact ⟨s, (hs s).mpr hmem, hhit⟩

/-- Complete weak-fibre exhaustion for arbitrary original-ready words.
All inverse clauses, carriers, terminal prefixes and observer projections
above concern the same candidate word. -/

theorem full_signature_implies_four (w : Word) (hw : Ready w)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    w ∈ weakWords := by
  have hlen : w.pairs.length = 6 := by
    have hh := congrArg (fun s : Nat × Fin 8 × FullPrefix => s.1) he
    change w.pairs.length = 6 at hh
    exact hh
  have hcenter : w.center = some 0 := by
    have hh := congrArg (fun s : Nat × Fin 8 × FullPrefix => s.2.2.2) he
    change w.center = some 0 at hh
    exact hh
  have hm : w.pairs ∈ weakWords.map Word.pairs :=
    complete0 w.pairs (ready_eligible w hw 6 hlen)
      (query_of_full_signature w (ready_pair_bounds w hw) he)
  obtain ⟨v, hv, hp⟩ := List.mem_map.mp hm
  have hvc : v.center = some 0 := by
    have h : ∀ v, v ∈ weakWords → v.center = some 0 := by decide
    exact h v hv
  have hc : v.center = w.center := hvc.trans hcenter.symm
  have hvw : v = w := by
    cases v
    cases w
    cases hp
    cases hc
    rfl
  exact hvw ▸ hv

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four

end P196.OriginalCountObserver.FirstHit89FibreCertificate
