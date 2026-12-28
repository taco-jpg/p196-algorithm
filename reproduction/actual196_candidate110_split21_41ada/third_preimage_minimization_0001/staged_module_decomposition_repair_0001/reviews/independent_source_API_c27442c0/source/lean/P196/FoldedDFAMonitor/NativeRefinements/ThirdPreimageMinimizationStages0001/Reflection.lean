import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Semantics

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open StagedData

namespace StagedCertificate

def fastMapState (s : Nat) : Nat := readStateMap s
def fastOriginalStep (s : Nat) (a : Fin 19) : Nat :=
  (readOriginalTransitions s).getD a.val 0
def fastQuotientStep (s : Nat) (a : Fin 19) : Nat :=
  (readQuotientTransitions s).getD a.val 0
def fastOriginalOutput (s : Nat) : Nat :=
  readOriginalTerminalMasks s
def fastQuotientOutput (s : Nat) : Nat :=
  readQuotientTerminalMasks s

#check fastQuotientOutput

theorem fastMapState_eq (s : Nat) :
    fastMapState s = mapState s :=
  readStateMap_eq s
#check fastMapState_eq

theorem fastOriginalStep_eq (s : Nat) (a : Fin 19) :
    fastOriginalStep s a = originalStep s a :=
  readOriginalTransitions_getD_eq s a.val
#check fastOriginalStep_eq

theorem fastQuotientStep_eq (s : Nat) (a : Fin 19) :
    fastQuotientStep s a = quotientStep s a :=
  readQuotientTransitions_getD_eq s a.val
#check fastQuotientStep_eq

theorem fastOriginalOutput_eq (s : Nat) :
    fastOriginalOutput s = originalOutput s :=
  readOriginalTerminalMasks_eq s
#check fastOriginalOutput_eq

theorem fastQuotientOutput_eq (s : Nat) :
    fastQuotientOutput s = quotientOutput s :=
  readQuotientTerminalMasks_eq s
#check fastQuotientOutput_eq

/-! Both earlier 600-second attempts ended with empty compiler logs. Their
failure records do not localize the timeout. This representation keeps the
same literal entries and public API, but gives data elaboration bounded named
leaves and finite certificates a balanced lookup path. No speedup is assumed.
The #check commands are progress diagnostics, not proof acceptance. -/
#check quotientRun

abbrev transitionMaskRow (s : Nat) : Prop :=
  fastMapState s < quotientStates ∧
  fastOriginalOutput s = fastQuotientOutput (fastMapState s) ∧
  ∀ a : Fin 19,
    fastOriginalStep s a < originalStates ∧
    fastMapState (fastOriginalStep s a) = fastQuotientStep (fastMapState s) a

/-! A proof-only Boolean reflection layer. Each concrete cell below checks at
most 16 rows and 19 symbols per row. These are syntactic work bounds, not a
measured or proved native/kernel memory bound. The saved OOM has no localized
declaration. The original literal data, public definitions and final theorem
statements are unchanged. No native evaluation or unchecked oracle is used. -/

def checkedNatRange (test : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count + 1 =>
      test start && checkedNatRange test (start + 1) count

theorem checkedNatRange_sound (test : Nat → Bool) :
    ∀ count start, checkedNatRange test start count = true →
      ∀ i, i < count → test (start + i) = true := by
  intro count
  induction count with
  | zero =>
      intro _ _ i hi
      omega
  | succ count ih =>
      intro start h i hi
      have hp : test start = true ∧
          checkedNatRange test (start + 1) count = true :=
        Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
          simpa only [Nat.add_zero] using hp.1
      | succ i =>
          have hi' : i < count := by omega
          have ht := ih (start + 1) hp.2 i hi'
          have hindex : (start + 1) + i = start + Nat.succ i := by omega
          simpa only [hindex] using ht

theorem checkedNatRange_append (test : Nat → Bool) :
    ∀ left start right,
      checkedNatRange test start left = true →
      checkedNatRange test (start + left) right = true →
      checkedNatRange test start (left + right) = true := by
  intro left
  induction left with
  | zero =>
      intro start right _ hr
      simpa only [Nat.zero_add, Nat.add_zero] using hr
  | succ left ih =>
      intro start right hl hr
      have hp : test start = true ∧
          checkedNatRange test (start + 1) left = true :=
        Bool.and_eq_true_iff.mp hl
      have hindex : start + Nat.succ left = (start + 1) + left := by omega
      have hright : checkedNatRange test ((start + 1) + left) right = true := by
        simpa only [hindex] using hr
      have htail := ih (start + 1) right hp.2 hright
      rw [Nat.succ_add]
      exact Bool.and_eq_true_iff.mpr ⟨hp.1, htail⟩

/- Explicit noncomputable applies only to these new proof-only checkers.
Their regular kernel values remain reducible; no public executable definition
or imported supplier is changed. -/
noncomputable def transitionSymbolCheck (s a : Nat) : Bool :=
  let nextState := (readOriginalTransitions s).getD a 0
  decide (nextState < originalStates) &&
    decide (fastMapState nextState =
      (readQuotientTransitions (fastMapState s)).getD a 0)

noncomputable def transitionMaskCheck (s : Nat) : Bool :=
  decide (fastMapState s < quotientStates) &&
    (decide (fastOriginalOutput s = fastQuotientOutput (fastMapState s)) &&
      checkedNatRange (transitionSymbolCheck s) 0 19)

theorem transitionMaskCheck_sound (s : Nat)
    (h : transitionMaskCheck s = true) : transitionMaskRow s := by
  have hp :
      decide (fastMapState s < quotientStates) = true ∧
        (decide (fastOriginalOutput s = fastQuotientOutput (fastMapState s)) &&
          checkedNatRange (transitionSymbolCheck s) 0 19) = true :=
    Bool.and_eq_true_iff.mp h
  have htail :
      decide (fastOriginalOutput s = fastQuotientOutput (fastMapState s)) = true ∧
        checkedNatRange (transitionSymbolCheck s) 0 19 = true :=
    Bool.and_eq_true_iff.mp hp.2
  refine ⟨of_decide_eq_true hp.1, of_decide_eq_true htail.1, ?_⟩
  intro a
  have ha0 := checkedNatRange_sound (transitionSymbolCheck s) 19 0
    htail.2 a.val a.isLt
  have ha : transitionSymbolCheck s a.val = true := by
    simpa only [Nat.zero_add] using ha0
  have hstep :
      decide (fastOriginalStep s a < originalStates) = true ∧
        decide (fastMapState (fastOriginalStep s a) =
          fastQuotientStep (fastMapState s) a) = true :=
    Bool.and_eq_true_iff.mp ha
  exact ⟨of_decide_eq_true hstep.1, of_decide_eq_true hstep.2⟩

theorem checkedRows_sound (start count : Nat)
    (h : checkedNatRange transitionMaskCheck start count = true) :
    ∀ i : Fin count, transitionMaskRow (start + i.val) := by
  intro i
  exact transitionMaskCheck_sound (start + i.val)
    (checkedNatRange_sound transitionMaskCheck count start h i.val i.isLt)


#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.fastMapState_eq
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.fastOriginalStep_eq
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.fastQuotientStep_eq
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.fastOriginalOutput_eq
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.fastQuotientOutput_eq
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.checkedNatRange_sound
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.checkedNatRange_append
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transitionMaskCheck_sound
#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.checkedRows_sound

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
