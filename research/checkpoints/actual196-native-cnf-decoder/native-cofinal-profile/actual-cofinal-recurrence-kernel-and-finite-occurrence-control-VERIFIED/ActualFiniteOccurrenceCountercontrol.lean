import HCWeightedModActual714
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Saturated literal pair-length observer, NOT a proposed checker.
    State records min(pair length,cap), with no wraparound. -/
def saturatedLength (cap : Nat) : DFA (cap+1) where
  positive := Nat.succ_pos _
  step s _ := ⟨min (s.val+1) cap,by have := Nat.min_le_right (s.val+1) cap; omega⟩
  final _ _ := false

theorem saturatedLength_run (cap : Nat) (s : Fin (cap+1)) (xs : List Nat) :
    ((saturatedLength cap).run s xs).val=min (s.val+xs.length) cap := by
  induction xs generalizing s with
  | nil =>
    change s.val=min (s.val+0) cap
    simp only [Nat.add_zero]
    exact (Nat.min_eq_left (by have := s.isLt; omega)).symm
  | cons q xs ih =>
    rw [DFA.run_cons,ih]
    change min (min (s.val+1) cap+xs.length) cap=min (s.val+(xs.length+1)) cap
    by_cases h : s.val+1≤cap
    · rw [Nat.min_eq_left h]
      congr 1
      omega
    · rw [Nat.min_eq_right (by omega : cap≤s.val+1),
          Nat.min_eq_right (by omega : cap≤cap+xs.length),
          Nat.min_eq_right (by omega : cap≤s.val+(xs.length+1))]

theorem saturatedLength_start_run (cap : Nat) (xs : List Nat) :
    ((saturatedLength cap).run (saturatedLength cap).start xs).val=min xs.length cap := by
  rw [saturatedLength_run]
  change min (0+xs.length) cap=min xs.length cap
  rw [Nat.zero_add]

/-- A universal arbitrary-observer cofinal overlap cannot follow from
    one finite physical word, regardless of how many original families
    are generated. This countercontrol concerns any longer word,
    not merely an identified candidate family. -/
theorem finite_word_longer_observer_separation (u : Word) :
    ∀ v : Word, u.pairs.length<v.pairs.length →
      (saturatedLength (u.pairs.length+1)).run (saturatedLength (u.pairs.length+1)).start u.pairs ≠
      (saturatedLength (u.pairs.length+1)).run (saturatedLength (u.pairs.length+1)).start v.pairs := by
  intro v hv he
  have h := congrArg Fin.val he
  rw [saturatedLength_start_run,saturatedLength_start_run,
    Nat.min_eq_left (by omega : u.pairs.length≤u.pairs.length+1),
    Nat.min_eq_right (by omega : u.pairs.length+1≤v.pairs.length)] at h
  omega

/-- Actual finite hit t714 is separated from EVERY larger pair width
    by one actual finite 156-state observer. No proposal for its finals
    or original Closed/Safe conditions is made. -/
theorem actual714_no_longer_arbitrary_observer_match :
    ∀ v : Word, 155≤v.pairs.length →
      (saturatedLength 155).run (saturatedLength 155).start (actualWord 714).pairs ≠
        (saturatedLength 155).run (saturatedLength 155).start v.pairs := by
  intro v hv he
  have h := congrArg Fin.val he
  rw [saturatedLength_start_run,saturatedLength_start_run,actual714_signature.1,
    Nat.min_eq_left (by decide : 154≤155),Nat.min_eq_right hv] at h
  omega

#print axioms saturatedLength
#print axioms saturatedLength_run
#print axioms saturatedLength_start_run
#print axioms finite_word_longer_observer_separation
#print axioms actual714_no_longer_arbitrary_observer_match
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
