import HCFreeBlockOrbit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

theorem gcFreeBody_sum_mod9 (bs : List Bool) : (gcFreeBody bs).sum%9=0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [gcFreeBody,pair_sum_append]
    cases b
    · change (9+(gcFreeBody bs).sum)%9=0
      omega
    · change (36+(gcFreeBody bs).sum)%9=0
      omega

/-- Auxiliary nine-state countercontrol. Same additive state action
    as the checked weighted9 observer, but final labels enforce the
    two forbidden-family exclusions and accept actual t4 and t8.
    NOT an original Safe or Closed certificate. -/
def gcModControl : DFA 9 where
  positive := by decide
  step := weighted9Group.step
  final s c := !((c==some 14 && s.val==0) || (c==some 4 && s.val==5))

theorem gcModControl_run (s : Fin 9) (xs : List Nat) :
    gcModControl.run s xs=weighted9Group.run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,DFA.run_cons,ih]
    rfl

theorem gcModControl_run_val (xs : List Nat) :
    (gcModControl.run gcModControl.start xs).val=xs.sum%9 := by
  rw [gcModControl_run,weighted9_run]
  change (0+xs.sum)%9=xs.sum%9
  rw [Nat.zero_add]

/-- Exact singleton block orbit; both generators have zero weight
    modulo9. This is a state-action counterexample to unconditional
    alias forcing, simultaneously over every block sequence. -/
theorem gcModControl_orbit (s : Fin 9) : gcBlockOrbit gcModControl s ↔ s=4 := by
  constructor
  · rintro ⟨bs,he⟩
    have hh := gcModControl_run_val ([4]++gcFreeBody bs)
    rw [he,pair_sum_append] at hh
    have hmod := gcFreeBody_sum_mod9 bs
    apply Fin.ext
    change s.val=4
    change s.val=(4+(gcFreeBody bs).sum)%9 at hh
    omega
  · rintro rfl
    exact ⟨[],by decide +kernel⟩

theorem gcModControl_actual_prefix_outside :
    ¬gcBlockOrbit gcModControl (gcModControl.run gcModControl.start [10,6]) := by
  rw [gcModControl_orbit]
  decide +kernel

theorem gcModControl_actual_final_outside {s : Fin 9} (h : gcBlockOrbit gcModControl s) :
    gcModControl.run gcModControl.start [4,11]≠gcModControl.run s [14] := by
  rw [gcModControl_orbit] at h
  rw [h]
  decide +kernel

theorem gcModControl_reject (bs : List Bool) :
    ¬gcModControl.accepts (gcFreeSource8 bs) ∧
    ¬gcModControl.accepts (gcFreeSource3 bs) := by
  have hmod := gcFreeBody_sum_mod9 bs
  have ha := gcModControl_run_val (gcFreeSource8 bs).pairs
  have hb := gcModControl_run_val (gcFreeSource3 bs).pairs
  change (gcModControl.run gcModControl.start (gcFreeSource8 bs).pairs).val=
    (([4]++gcFreeBody bs)++[14]).sum%9 at ha
  change (gcModControl.run gcModControl.start (gcFreeSource3 bs).pairs).val=
    (([4]++gcFreeBody bs)++[14,14]).sum%9 at hb
  simp only [pair_sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at ha hb
  have h8 : gcModControl.run gcModControl.start (gcFreeSource8 bs).pairs=0 := by apply Fin.ext; change _=0; omega
  have h3 : gcModControl.run gcModControl.start (gcFreeSource3 bs).pairs=5 := by apply Fin.ext; change _=5; omega
  constructor
  · intro h
    unfold DFA.accepts at h
    rw [h8] at h
    exact Bool.false_ne_true h
  · intro h
    unfold DFA.accepts at h
    rw [h3] at h
    exact Bool.false_ne_true h

theorem gcModControl_accepts_three :
    gcModControl.accepts ⟨[7],some 18⟩ ∧
      gcModControl.accepts (actualWord 4) ∧ gcModControl.accepts (actualWord 8) := by
  rw [actual4_word,gc_actual8_word]
  unfold DFA.accepts
  decide +kernel

/-- The countercontrol is not an original Safe DFA. It accepts the
    legal forbidden word [2], no center. Hence these exact necessary
    constraints alone do not solve the original checker problem. -/
theorem gcModControl_not_safe : ¬ Safe gcModControl := by
  intro hs
  exact ready_bad_rejected gcModControl hs (w:=⟨[2],none⟩)
    (by decide +kernel) (by decide +kernel) (by unfold DFA.accepts; decide +kernel)

#print axioms gcFreeBody_sum_mod9
#print axioms gcModControl
#print axioms gcModControl_run
#print axioms gcModControl_run_val
#print axioms gcModControl_orbit
#print axioms gcModControl_actual_prefix_outside
#print axioms gcModControl_actual_final_outside
#print axioms gcModControl_reject
#print axioms gcModControl_accepts_three
#print axioms gcModControl_not_safe
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
