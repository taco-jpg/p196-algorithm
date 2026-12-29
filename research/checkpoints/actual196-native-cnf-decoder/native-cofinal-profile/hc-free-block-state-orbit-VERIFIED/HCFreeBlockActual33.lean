import HCFreeBlockAnchorBad
import Actual714Numeric000
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

def gcActual33Number : Nat := 17653692772973576
def gcActual33Digit (i : Nat) : Nat := (gcActual33Number/10^i)%10
def gcActual33Literal : Word := ⟨[7,14,11,8,10,15,11,9],some 14⟩

theorem gcActual33_numeric : Lychrel196.orbit 196 33=gcActual33Number := by
  calc
    Lychrel196.orbit 196 33=Lychrel196.orbit (Lychrel196.orbit 196 20) 13 := orbit_add_exact 196 20 13
    _=gcActual33Number := by rw [actual714_chunk000]; decide +kernel

theorem gcActual33_canonical : Canonical gcActual33Number gcActual33Digit 17 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  intro i _
  have h : gcActual33Digit i<10 := Nat.mod_lt _ (by decide)
  omega

theorem gcActual33_fold : foldPrefix 17 (columnSum gcActual33Digit 17)=gcActual33Literal := by decide +kernel

theorem gcActual33_original : actualWord 33=gcActual33Literal := by
  have h : Canonical (Lychrel196.orbit 196 33) gcActual33Digit 17 := by
    rw [gcActual33_numeric]
    exact gcActual33_canonical
  exact (actualWord_of_canonical_iterate 33 17 gcActual33Digit h).trans gcActual33_fold

/-- Exact integer sum collision at an actual word, not just a
    congruence or finite set of tested moduli. The false-block
    length9 yields the forbidden word [4] followed by nine 9s
    at the same literal center14. -/
theorem gcActual33_sum_alias :
    (actualWord 33).pairs.sum=(gcAnchorBadSource (List.replicate 9 false)).pairs.sum ∧
      (actualWord 33).center=(gcAnchorBadSource (List.replicate 9 false)).center := by
  rw [gcActual33_original]
  decide +kernel

theorem gcActual33_state_outside (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gcBlockOrbit M (M.run M.start (actualWord 33).pairs) := by
  intro hmem
  have hr := gcBlockOrbit_reject_center14 M hc hsafe hs hmem
  have ha := actual_accepts_every M hc hs 33
  change M.final (M.run M.start (actualWord 33).pairs) (actualWord 33).center=true at ha
  have he : (actualWord 33).center=some 14 := by rw [gcActual33_original]; rfl
  rw [he,hr] at ha
  contradiction

/-- Uniform theorem for every state count and every original DFA
    whose start-run factors through the exact coefficient sum.
    There is a verified ACTUAL alias at t33; no assumed recurrence,
    no modular-size enumeration, no HC factorization. This remains
    a strict restriction on transition action, not every DFA. -/
theorem no_original_sum_action (M : DFA J)
    (hsum : ∀ xs ys : List Nat, xs.sum=ys.sum → M.run M.start xs=M.run M.start ys) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  let bs := List.replicate 9 false
  have hm := hsum (actualWord 33).pairs (gcAnchorBadSource bs).pairs gcActual33_sum_alias.1
  have ha := actual_accepts_every M hc hs 33
  change M.final (M.run M.start (actualWord 33).pairs) (actualWord 33).center=true at ha
  rw [hm,gcActual33_sum_alias.2] at ha
  exact gcAnchorBadSource_reject M hc hsafe hs bs ha

/-- Common-power action is an explicit transition-level sufficient
    condition for sum factorization. Letter q acts as q repetitions
    of a single letter's action, without requiring invertibility or
    a chosen modulo period. -/
theorem gcCommonPower_run (M : DFA J) (a : Nat)
    (hpow : ∀ (s : Fin J) (q : Nat), M.step s q=M.run s (List.replicate q a))
    (s : Fin J) (xs : List Nat) :
    M.run s xs=M.run s (List.replicate xs.sum a) := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
    rw [DFA.run_cons,ih,hpow,List.sum_cons,repeat_add_exact,DFA.run_append]

theorem no_original_common_power_action (M : DFA J) (a : Nat)
    (hpow : ∀ (s : Fin J) (q : Nat), M.step s q=M.run s (List.replicate q a)) :
    Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  apply no_original_sum_action M
  intro xs ys he
  rw [gcCommonPower_run M a hpow M.start xs,gcCommonPower_run M a hpow M.start ys,he]

#print axioms gcActual33Number
#print axioms gcActual33Digit
#print axioms gcActual33Literal
#print axioms gcActual33_numeric
#print axioms gcActual33_canonical
#print axioms gcActual33_fold
#print axioms gcActual33_original
#print axioms gcActual33_sum_alias
#print axioms gcActual33_state_outside
#print axioms no_original_sum_action
#print axioms gcCommonPower_run
#print axioms no_original_common_power_action
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
