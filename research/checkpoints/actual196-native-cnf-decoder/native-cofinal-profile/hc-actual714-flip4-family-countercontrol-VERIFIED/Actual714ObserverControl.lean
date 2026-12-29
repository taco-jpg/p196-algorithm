import Actual714Hit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- A distinct auxiliary two-state abelian group, flipping on letter4.
    It is not claimed to be Closed or Safe. -/
def h4Group : DFA 2 where
  positive := by decide
  step s q := if q=4 then parityOf (s.val+1) else s
  final _ _ := false

theorem h4_group_abelian : AbelianLetterAction h4Group := by
  refine ⟨?_,?_⟩
  · intro q hq a b he
    by_cases h : q=4
    · have hf : ∀ a b : Fin 2, parityOf (a.val+1)=parityOf (b.val+1) → a=b := by decide
      apply hf a b
      simpa [h4Group,h] using he
    · simpa [h4Group,h] using he
  · intro q r hq hr s
    by_cases h : q=4 <;> by_cases h' : r=4 <;> simp [h4Group,h,h']

theorem h4_group_unmarked (xs : List Nat) (s : Fin 2) (h : 4∉xs) :
    h4Group.run s xs=s := by
  induction xs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have hq : q≠4 := fun he => h (by simp [he])
    have ht : 4∉qs := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [DFA.run_cons,ih _ ht]
    simp [h4Group,hq]

theorem actual714_count4 : (actualWord 714).pairs.count 4=3 := by
  rw [actual714_original_word]
  decide +kernel

theorem actual714_family_count4 (n : Nat) :
    (h3iUInOne n).pairs.count 4=0 ∧
    (h3iUInZero n).pairs.count 4=0 ∧
    (h3iUAltOne n).pairs.count 4=0 ∧
    (h3iUAltZero n).pairs.count 4=0 := by
  refine ⟨List.count_eq_zero_of_not_mem ?_,List.count_eq_zero_of_not_mem ?_,
    List.count_eq_zero_of_not_mem ?_,List.count_eq_zero_of_not_mem ?_⟩
  · simp [h3iUInOne,h3iInInOne]
  · simp [h3iUInZero,h3iInInZero]
  · simp [h3iUAltOne,h3iInAltOne]
  · simp [h3iUAltZero,h3iInAltZero]

theorem actual714_h4_state : h4Group.run h4Group.start (actualWord 714).pairs=1 := by
  rw [actual714_original_word]
  decide +kernel

/-- All four existing genuine cofinal outgoing family sources of the
    actual t714 HC source have no 4 anywhere. No familywise arbitrary-
    observer matching with the actual accepted source can be assumed. -/
theorem actual714_h4_family_states (n : Nat) :
    h4Group.run h4Group.start (h3iUInOne n).pairs=0 ∧
    h4Group.run h4Group.start (h3iUInZero n).pairs=0 ∧
    h4Group.run h4Group.start (h3iUAltOne n).pairs=0 ∧
    h4Group.run h4Group.start (h3iUAltZero n).pairs=0 := by
  refine ⟨h4_group_unmarked _ _ ?_,h4_group_unmarked _ _ ?_,
    h4_group_unmarked _ _ ?_,h4_group_unmarked _ _ ?_⟩
  · simp [h3iUInOne,h3iInInOne]
  · simp [h3iUInZero,h3iInInZero]
  · simp [h3iUAltOne,h3iInAltOne]
  · simp [h3iUAltZero,h3iInAltZero]

theorem actual714_h4_no_family_overlap (n : Nat) :
    h4Group.run h4Group.start (actualWord 714).pairs ≠ h4Group.run h4Group.start (h3iUInOne n).pairs ∧
    h4Group.run h4Group.start (actualWord 714).pairs ≠ h4Group.run h4Group.start (h3iUInZero n).pairs ∧
    h4Group.run h4Group.start (actualWord 714).pairs ≠ h4Group.run h4Group.start (h3iUAltOne n).pairs ∧
    h4Group.run h4Group.start (actualWord 714).pairs ≠ h4Group.run h4Group.start (h3iUAltZero n).pairs := by
  rw [actual714_h4_state,(actual714_h4_family_states n).1,
    (actual714_h4_family_states n).2.1,(actual714_h4_family_states n).2.2.1,
    (actual714_h4_family_states n).2.2.2]
  decide

#print axioms h4Group
#print axioms h4_group_abelian
#print axioms h4_group_unmarked
#print axioms actual714_count4
#print axioms actual714_family_count4
#print axioms actual714_h4_state
#print axioms actual714_h4_family_states
#print axioms actual714_h4_no_family_overlap
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
