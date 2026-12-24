import P196.UniformCapAccounting.AutomaticWidth

/-! Complete physical LEFT forward checks, with exact next-word extraction. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def leftNextFree (t r : Nat) (Q : List Nat) : List Nat :=
  let f := leftFrame (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r)
  ((frameWindow f (Q++[uniformValue t r,uniformValue t r])).drop
    f.targetLeft.length).take Q.length

def leftNextChecked (t r : Nat) (Q : List Nat) : Bool :=
  acceptB (leftFrame (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r))
    (Q++[uniformValue t r,uniformValue t r])
    (leftNextFree t r Q++[uniformValue (t+1) r,uniformValue (t+1) r])

def leftSurvivesB (t r : Nat) (Q : List Nat) : Nat → Bool
  | 0 => true
  | n+1 => leftNextChecked t r Q && leftSurvivesB (t+1) r (leftNextFree t r Q) n

theorem left_next_of_actual (t r : Nat) (Q Z : List Nat)
    (h : leftCapStep t r Q Z) : leftNextFree t r Q=Z := by
  have hl := left_cap_step_width t r Q Z h
  have hw := h.2.2.1
  unfold leftNextFree
  dsimp only
  rw [hw,hl]
  simp only [List.append_assoc,List.drop_left,List.take_left]

theorem left_survives_of_actual (t r n : Nat) (W : Nat → List Nat)
    (h : ∀ i, i<n → leftCapStep (t+i) r (W i) (W (i+1))) :
    leftSurvivesB t r (W 0) n=true := by
  induction n generalizing t W with
  | zero => rfl
  | succ n ih =>
    have h0 : leftCapStep t r (W 0) (W 1) := by
      simpa only [Nat.add_zero] using h 0 (by omega)
    have hn := left_next_of_actual t r (W 0) (W 1) h0
    have hb : leftNextChecked t r (W 0)=true := by
      unfold leftNextChecked
      rw [hn]
      exact (acceptB_iff _ _ _).mpr h0
    change (leftNextChecked t r (W 0) &&
      leftSurvivesB (t+1) r (leftNextFree t r (W 0)) n)=true
    rw [hb,hn,Bool.true_and]
    apply ih (t+1) (fun i => W (i+1))
    intro i hi
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by omega)

/-- Retains the actual228 root wrap and independently indexed cap words. -/
theorem returning_left_survives_initial (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (n : Nat) (hn : n≤228) :
    leftSurvivesB 0 r (Q 0) n=true := by
  have hh := left_survives_of_actual 0 r n (fun i => Q (i%228)) (by
    intro i hi
    simpa only [Nat.zero_add] using h i (by omega))
  simpa only [Nat.zero_mod] using hh

#print axioms left_next_of_actual
#print axioms left_survives_of_actual
#print axioms returning_left_survives_initial
end UniformCapLeftTailDynamics
