import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Adapter
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Empty

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def PinPhase (t : Nat) : Prop :=
  t=7 ∨ t=15 ∨ t=37 ∨ t=45 ∨ t=53 ∨ t=75

instance (t : Nat) : Decidable (PinPhase t) := by
  unfold PinPhase
  infer_instance

private theorem pin_fields : ∀ i : Fin 76, PinPhase i.val →
    let f := tableFrame i.val
    let g := tableFrame ((i.val+1)%76)
    f.highLeft0=[] ∧ f.highLeft1=[] ∧
    f.highRight0.length=1 ∧ f.highRight1.length=1 ∧
    f.targetLeft.length=1 ∧ f.targetRight=[] ∧
    g.highLeft0.length=1 ∧ g.highLeft1.length=1 ∧
    g.highRight0=[] ∧ g.highRight1=[] ∧
    g.targetLeft=[] ∧ g.targetRight.length=1 := by decide +kernel

theorem uniform_value_mod228 (t r : Nat) :
    uniformValue (t%228) r=uniformValue t r := by
  simp only [value_eq,sixValue_mod228]

theorem uniform_next (t r : Nat) :
    uniformValue (t+1) r=uniformDigit t r+uniformDigit t r := by
  simp only [value_eq,digit_eq]
  have h := six_next228 r t
  rw [sixValue_mod228] at h
  exact h

theorem uniform_carry (t r : Nat) :
    uniformCarry t r=uniformValue t r/10 := by
  rw [carry_eq,value_eq]
  rfl

theorem uniform_digit (t r : Nat) :
    uniformDigit t r=(uniformValue t r+uniformValue t r/10)%10 := by
  rw [digit_eq,value_eq]
  rfl

theorem uniform_six (t r : Nat) :
    N76UniformCapGluing.LeftTail.Six (uniformValue t r) := by
  have h : ∀ i : Fin 6,
      N76UniformCapGluing.LeftTail.Six (sixCycle.getD i.val 0) := by
    unfold N76UniformCapGluing.LeftTail.Six
    decide
  rw [value_eq]
  exact h ⟨(t+r)%6,Nat.mod_lt _ (by decide)⟩

private theorem split_last (Q : List Nat) (h : Q ≠ []) :
    Q=Q.dropLast++[Q.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

/-- Two actual accepted edges pin the successor last cell and predecessor
exit carry, at every finite width, including the phase 227-to-0 edge. -/
theorem returning_left_pin (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228)
    (hphase : PinPhase (t%76)) :
    (Q ((t+1)%228)).getLastD 0=uniformValue ((t+1)%228) r ∧
    exitCarry (Q t) (tableFrame (t%76)).lowIn=uniformCarry t r := by
  let s := (t+1)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hsource : Q t ≠ [] := returning_left_ne_nil r Q h t ht
  have htarget : Q s ≠ [] := returning_left_ne_nil r Q h s hs
  let P := (Q t).dropLast
  let Z := (Q s).dropLast
  let x := (Q t).getLastD 0
  let y := (Q s).getLastD 0
  have hP : Q t=P++[x] := split_last _ hsource
  have hZ : Q s=Z++[y] := split_last _ htarget
  have hb := h t ht
  have hn := h s hs
  simp only [leftCapStep,Nat.mod_eq_of_lt ht] at hb
  simp only [leftCapStep,Nat.mod_eq_of_lt hs] at hn
  have hm : s%76=(t%76+1)%76 := by dsimp [s]; omega
  obtain ⟨hH0,hH1,hR0,hR1,hTL,hTR,gH0,gH1,gR0,gR1,gTL,gTR⟩ :=
    pin_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩ hphase
  rw [← hm] at gH0 gH1 gR0 gR1 gTL gTR
  have hul : (tableFrame (t%76)).lowIn≤1 :=
    (table_shape _ (Nat.mod_lt _ (by decide))).lowIn
  have hsl : (tableFrame (s%76)).lowIn≤1 :=
    (table_shape _ (Nat.mod_lt _ (by decide))).lowIn
  have hc : uniformCarry t r≤1 := by
    rw [uniform_carry,value_eq]
    have hbound := six_bound r t
    omega
  have hr : ∀ b, b≤1 → (uniformValue t r+b)/10=uniformCarry t r := by
    intro b hb'
    simpa only [value_eq,carry_eq] using six_reset r t b hb'
  have hd : (uniformValue t r+uniformCarry t r)%10=uniformDigit t r := by
    rw [uniform_carry,uniform_digit]
  have hv : uniformValue s r=uniformDigit t r+uniformDigit t r := by
    dsimp [s]
    rw [uniform_value_mod228,uniform_next]
  have hv' : uniformValue (t+1) r=uniformDigit t r+uniformDigit t r := uniform_next t r
  have hvn : uniformValue (s+1) r=
      2*((uniformValue s r+uniformValue s r/10)%10) := by
    rw [uniform_next,uniform_digit]
    omega
  have hn' : Accept (leftFrame (tableFrame (s%76)) (uniformCarry s r)
      (uniformDigit s r) (uniformValue (s+1) r))
      (Z++[y,uniformValue s r,uniformValue s r])
      (Q ((s+1)%228)++List.replicate 2
        (2*((uniformValue s r+uniformValue s r/10)%10))) := by
    rw [hZ] at hn
    simpa only [List.append_assoc,List.singleton_append,hvn,
      List.replicate_succ,List.replicate_zero] using hn
  have hres := N76UniformCapGluing.LeftTail.shifted_accept_tail
    (leftFrame (tableFrame (s%76)) (uniformCarry s r)
      (uniformDigit s r) (uniformValue (s+1) r))
    Z (Q ((s+1)%228)) (uniformValue s r) y
    (uniform_six s r) hsl (uniform_carry s r)
    (by simp only [leftFrame,uniform_digit])
    (by simp only [leftFrame,uniform_digit])
    gH0 gH1
    (by simp only [leftFrame,gR0,List.length_nil,List.replicate_zero])
    (by simp only [leftFrame,gR0,gR1,List.length_nil,List.replicate_zero])
    gTL (by simp only [leftFrame,gTR,hvn,List.replicate_succ,List.replicate_zero]) hn'
  have hb' : Accept (leftFrame (tableFrame (t%76)) (uniformCarry t r)
      (uniformDigit t r) (uniformValue (t+1) r))
      (P++[x,uniformValue t r,uniformValue t r])
      (Z++[y,uniformDigit t r+uniformDigit t r,uniformDigit t r+uniformDigit t r]) := by
    rw [hP,hZ] at hb
    simpa only [List.append_assoc,List.singleton_append,hv'] using hb
  have hp := unshifted_moving_accept_pin
    (leftFrame (tableFrame (t%76)) (uniformCarry t r)
      (uniformDigit t r) (uniformValue (t+1) r))
    P Z (uniformValue t r) x (uniformCarry t r) (uniformDigit t r) y
    hul hc hr hd rfl rfl rfl hH0 hH1
    (by simp only [leftFrame,hR0,List.replicate_succ,List.replicate_zero])
    (by simp only [leftFrame,hR0,hR1,List.replicate_succ,List.replicate_zero])
    hTL (by simp only [leftFrame,hTR,List.length_nil,List.replicate_zero]) hb'
    (by rw [← hv]; exact hres.1)
  constructor
  · change y=uniformValue s r
    rw [hv]
    exact hp.1
  · rw [hP,exit_append]
    simpa only [exitCarry] using hp.2

theorem returning_left_root_last (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) : (Q 0).getLastD 0=uniformValue 0 r := by
  have hp := returning_left_pin r Q h 227 (by decide) (by decide)
  simpa using hp.1

theorem checked_left_pin (r : Nat) (rows : List (List Nat))
    (h : leftRowsB r rows=true) (t : Nat) (ht : t<228)
    (hphase : PinPhase (t%76)) :
    (rowFn rows ((t+1)%228)).getLastD 0=uniformValue ((t+1)%228) r ∧
    exitCarry (rowFn rows t) (tableFrame (t%76)).lowIn=uniformCarry t r := by
  exact returning_left_pin r (rowFn rows) (returning_left_of_checked r rows h) t ht hphase

#print axioms uniform_six
#print axioms returning_left_pin
#print axioms returning_left_root_last
#print axioms checked_left_pin
end UniformCapLeftTailDynamics
