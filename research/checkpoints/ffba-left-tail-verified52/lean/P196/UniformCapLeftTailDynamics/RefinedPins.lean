import P196.UniformCapLeftTailDynamics.Pins
import P196.UniformCapLeftTailDynamics.Arithmetic

/-! Thirty-eight certified tail phases in each canonical six-cycle rotation.
The proof composes actual accepted rows and retains independent 76-step laps. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def ShiftedMovePhase (t : Nat) : Prop := t=22 ∨ t=30 ∨ t=60 ∨ t=68
def PropagationPhase (t : Nat) : Prop := t=0 ∨ t=8 ∨ t=16 ∨ t=38 ∨ t=46 ∨ t=54
def RefinementPhase (t : Nat) : Prop := ShiftedMovePhase t ∨ PropagationPhase t

instance (t : Nat) : Decidable (ShiftedMovePhase t) := by unfold ShiftedMovePhase; infer_instance
instance (t : Nat) : Decidable (PropagationPhase t) := by unfold PropagationPhase; infer_instance
instance (t : Nat) : Decidable (RefinementPhase t) := by unfold RefinementPhase; infer_instance

private def ShiftedFields (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Prop :=
  f.highLeft0.length=1 ∧ f.highLeft1.length=1 ∧
  f.highRight0=[] ∧ f.highRight1=[] ∧
  (∀ p∈f.highLeft0,p≤9) ∧ (∀ p∈f.highLeft1,p≤9)
private def UnshiftedFields (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Prop :=
  f.highLeft0=[] ∧ f.highLeft1=[] ∧ f.highRight0.length=1 ∧ f.highRight1.length=1
private def StationaryFields (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Prop := f.targetLeft=[] ∧ f.targetRight.length=1
private def MovingFields (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Prop := f.targetLeft.length=1 ∧ f.targetRight=[]

private instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Decidable (ShiftedFields f) := by unfold ShiftedFields; infer_instance
private instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Decidable (UnshiftedFields f) := by unfold UnshiftedFields; infer_instance
private instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Decidable (StationaryFields f) := by unfold StationaryFields; infer_instance
private instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Decidable (MovingFields f) := by unfold MovingFields; infer_instance

private theorem refinement_fields : ∀ i : Fin 76, RefinementPhase i.val →
    ShiftedFields (tableFrame i.val) ∧
    (ShiftedMovePhase i.val → MovingFields (tableFrame i.val)) ∧
    (PropagationPhase i.val → StationaryFields (tableFrame i.val)) ∧
    UnshiftedFields (tableFrame ((i.val+1)%76)) ∧
    StationaryFields (tableFrame ((i.val+1)%76)) ∧
    ShiftedFields (tableFrame ((i.val+2)%76)) ∧
    StationaryFields (tableFrame ((i.val+2)%76)) := by decide +kernel

private theorem propagation_predecessor : ∀ i : Fin 76,
    PropagationPhase i.val → PinPhase ((i.val+75)%76) := by decide +kernel

private abbrev capFrame (r t : Nat) : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  leftFrame (tableFrame (t%76)) (uniformCarry t r) (uniformDigit t r) (uniformValue (t+1) r)

private theorem carry_bound (t r : Nat) : uniformCarry t r≤1 := by
  rw [uniform_carry,value_eq]
  have hb := six_bound r t
  omega

private theorem uniform_reset' (t r : Nat) :
    ∀ b,b≤1 → (uniformValue t r+b)/10=uniformCarry t r := by
  intro b hb
  simpa only [value_eq,carry_eq] using six_reset r t b hb

private theorem uniform_digit' (t r : Nat) :
    (uniformValue t r+uniformCarry t r)%10=uniformDigit t r := by
  rw [uniform_carry,uniform_digit]

theorem uniform_nextBulk (t r : Nat) :
    uniformValue (t+1) r=nextBulk (uniformValue t r) := by
  rw [uniform_next,uniform_digit]
  simp only [nextBulk,Nat.two_mul]

private theorem tail_split (r : Nat) (Q : Nat → List Nat) (h : ReturningLeftCap r Q)
    (t : Nat) (ht : t<228) : Q t=(Q t).dropLast++[(Q t).getLastD 0] := by
  have hn := returning_left_ne_nil r Q h t ht
  have he := List.dropLast_concat_getLast hn
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast hn,
    Option.getD_some] using he.symm

private theorem tail_bounds (r : Nat) (Q : Nat → List Nat) (h : ReturningLeftCap r Q)
    (t : Nat) (ht : t<228) :
    (Q t).getLastD 0≤18 ∧ (∀ y∈(Q t).dropLast,y≤18) := by
  have hb := h t ht
  simp only [leftCapStep,Nat.mod_eq_of_lt ht] at hb
  have hQ : ∀ y∈Q t,y≤18 := by
    intro y hy
    exact hb.1 y (List.mem_append_left _ hy)
  rw [tail_split r Q h t ht] at hQ
  constructor
  · exact hQ _ (by simp)
  · intro y hy
    exact hQ y (List.mem_append_left _ hy)

private theorem accepted_tail (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t+1<228) :
    Accept (capFrame r t)
      ((Q t).dropLast++[(Q t).getLastD 0,uniformValue t r,uniformValue t r])
      ((Q (t+1)).dropLast++[(Q (t+1)).getLastD 0,
        uniformDigit t r+uniformDigit t r,uniformDigit t r+uniformDigit t r]) := by
  have hlt : t<228 := by omega
  have hb := h t hlt
  simp only [leftCapStep,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt ht] at hb
  rw [tail_split r Q h t hlt,tail_split r Q h (t+1) ht] at hb
  simpa only [capFrame,List.append_assoc,List.singleton_append,uniform_next] using hb

private theorem propagation_source_pin (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228)
    (hp : PropagationPhase (t%76)) :
    (Q t).getLastD 0=uniformValue t r := by
  let p := (t+227)%228
  have hphase : PinPhase (p%76) := by
    have hm : p%76=(t%76+75)%76 := by dsimp [p]; omega
    rw [hm]
    exact propagation_predecessor ⟨t%76,Nat.mod_lt _ (by decide)⟩ hp
  have he : (p+1)%228=t := by dsimp [p]; omega
  have hs := returning_left_pin r Q h p (Nat.mod_lt _ (by decide)) hphase
  simpa only [he] using hs.1

/-- Three actual rows pin the next two tails and their incoming prefix carry. -/
theorem returning_left_refinement (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t+2<228)
    (hp : RefinementPhase (t%76))
    (hu : uniformValue t r=4 ∨ uniformValue t r=14) :
    (Q (t+1)).getLastD 0=uniformValue (t+1) r ∧
    (Q (t+2)).getLastD 0=uniformValue (t+2) r ∧
    exitCarry (Q (t+1)).dropLast (tableFrame ((t+1)%76)).lowIn=uniformCarry (t+1) r := by
  have ht0 : t<228 := by omega
  have ht1 : t+1<228 := by omega
  obtain ⟨fS,fM,fN,gU,gN,jS,jN⟩ := refinement_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩ hp
  have hm1 : (t+1)%76=(t%76+1)%76 := by omega
  have hm2 : (t+2)%76=(t%76+2)%76 := by omega
  rw [← hm1] at gU gN
  rw [← hm2] at jS jN
  obtain ⟨fH0,fH1,fR0,fR1,fB0,fB1⟩ := fS
  obtain ⟨gH0,gH1,gR0,gR1⟩ := gU
  obtain ⟨gTL,gTR⟩ := gN
  obtain ⟨jH0,jH1,jR0,jR1,jB0,jB1⟩ := jS
  obtain ⟨jTL,jTR⟩ := jN
  have l0 := (table_shape (t%76) (Nat.mod_lt _ (by decide))).lowIn
  have l1 := (table_shape ((t+1)%76) (Nat.mod_lt _ (by decide))).lowIn
  have l2 := (table_shape ((t+2)%76) (Nat.mod_lt _ (by decide))).lowIn
  obtain ⟨x0b,p0b⟩ := tail_bounds r Q h t ht0
  obtain ⟨x1b,p1b⟩ := tail_bounds r Q h (t+1) ht1
  obtain ⟨x2b,p2b⟩ := tail_bounds r Q h (t+2) ht
  have a0b := exit_bound (Q t).dropLast (tableFrame (t%76)).lowIn l0 p0b
  have a1b := exit_bound (Q (t+1)).dropLast (tableFrame ((t+1)%76)).lowIn l1 p1b
  have hb0 := accepted_tail r Q h t ht1
  have hb1 := accepted_tail r Q h (t+1) (by omega)
  have e1 := unshifted_stationary_accept_tail (capFrame r (t+1))
    (Q (t+1)).dropLast (Q (t+2)).dropLast
    (uniformValue (t+1) r) ((Q (t+1)).getLastD 0)
    (uniformCarry (t+1) r) (uniformDigit (t+1) r) ((Q (t+2)).getLastD 0)
    l1 (carry_bound _ _) (uniform_reset' _ _) (uniform_digit' _ _)
    rfl rfl rfl gH0 gH1
    (by simp only [capFrame,leftFrame,gR0,List.replicate_succ,List.replicate_zero])
    (by simp only [capFrame,leftFrame,gR0,gR1,List.replicate_succ,List.replicate_zero])
    gTL (by simp only [capFrame,leftFrame,gTR,uniform_next,List.replicate_succ,List.replicate_zero])
    (by simpa only [Nat.add_assoc] using hb1)
  have hs1 : Accept (capFrame r (t+1))
      ((Q (t+1)).dropLast++[(Q (t+1)).getLastD 0,uniformValue (t+1) r,uniformValue (t+1) r])
      (Q (t+2)++List.replicate 2 (2*((uniformValue (t+1) r+uniformValue (t+1) r/10)%10))) := by
    have hh := h (t+1) ht1
    simp only [leftCapStep,Nat.mod_eq_of_lt ht1] at hh
    rw [tail_split r Q h (t+1) ht1] at hh
    simpa only [capFrame,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.mod_eq_of_lt ht,uniform_next,uniform_digit,Nat.two_mul,
      List.replicate_succ,List.replicate_zero] using hh
  have c1 := N76UniformCapGluing.LeftTail.unshifted_accept_tail (capFrame r (t+1))
    (Q (t+1)).dropLast (Q (t+2)) (uniformValue (t+1) r) ((Q (t+1)).getLastD 0)
    (uniform_six _ _) l1 (uniform_carry _ _)
    (by simp only [capFrame,leftFrame,uniform_digit])
    (by simp only [capFrame,leftFrame,uniform_digit]) gH0 gH1
    (by simp only [capFrame,leftFrame,gR0,uniform_digit,List.replicate_succ,List.replicate_zero])
    (by simp only [capFrame,leftFrame,gR0,gR1,uniform_digit,List.replicate_succ,List.replicate_zero])
    gTL (by simp only [capFrame,leftFrame,gTR,uniform_next,uniform_digit,Nat.two_mul,
      List.replicate_succ,List.replicate_zero]) hs1
  have hs2 : Accept (capFrame r (t+2))
      ((Q (t+2)).dropLast++[(Q (t+2)).getLastD 0,uniformValue (t+2) r,uniformValue (t+2) r])
      (Q ((t+3)%228)++List.replicate 2 (2*((uniformValue (t+2) r+uniformValue (t+2) r/10)%10))) := by
    have hh := h (t+2) ht
    simp only [leftCapStep,Nat.mod_eq_of_lt ht] at hh
    rw [tail_split r Q h (t+2) ht] at hh
    simpa only [capFrame,List.append_assoc,List.singleton_append,Nat.add_assoc,
      uniform_next,uniform_digit,Nat.two_mul,List.replicate_succ,List.replicate_zero] using hh
  have res2 := N76UniformCapGluing.LeftTail.shifted_accept_tail (capFrame r (t+2))
    (Q (t+2)).dropLast (Q ((t+3)%228)) (uniformValue (t+2) r) ((Q (t+2)).getLastD 0)
    (uniform_six _ _) l2 (uniform_carry _ _)
    (by simp only [capFrame,leftFrame,uniform_digit])
    (by simp only [capFrame,leftFrame,uniform_digit]) jH0 jH1
    (by simp only [capFrame,leftFrame,jR0,List.length_nil,List.replicate_zero])
    (by simp only [capFrame,leftFrame,jR0,jR1,List.length_nil,List.replicate_zero])
    jTL (by simp only [capFrame,leftFrame,jTR,uniform_next,uniform_digit,Nat.two_mul,
      List.replicate_succ,List.replicate_zero]) hs2
  have ev : uniformValue (t+1) r=nextBulk (uniformValue t r) := uniform_nextBulk _ _
  have ew : uniformValue (t+2) r=nextBulk (nextBulk (uniformValue t r)) := by
    have hh := uniform_nextBulk (t+1) r
    simpa only [Nat.add_assoc,ev] using hh
  rw [uniform_carry,ev] at e1
  rw [ev] at c1
  have hres := res2.1
  rw [ew] at hres
  have hout :
      (Q (t+1)).getLastD 0=nextBulk (uniformValue t r) ∧
      (Q (t+2)).getLastD 0=nextBulk (nextBulk (uniformValue t r)) ∧
      exitCarry (Q (t+1)).dropLast (tableFrame ((t+1)%76)).lowIn=nextBulk (uniformValue t r)/10 := by
    rcases hp with hp | hp
    · obtain ⟨fTL,fTR⟩ := fM hp
      have e0 := shifted_moving_accept_tail (capFrame r t) (Q t).dropLast (Q (t+1)).dropLast
        (uniformValue t r) ((Q t).getLastD 0) (uniformCarry t r) (uniformDigit t r)
        ((Q (t+1)).getLastD 0) l0 (carry_bound _ _) (uniform_reset' _ _) (uniform_digit' _ _)
        rfl rfl rfl fH0 fH1
        (by simp only [capFrame,leftFrame,fR0,List.length_nil,List.replicate_zero])
        (by simp only [capFrame,leftFrame,fR0,fR1,List.length_nil,List.replicate_zero])
        fTL (by simp only [capFrame,leftFrame,fTR,List.length_nil,List.replicate_zero]) hb0
      rw [uniform_carry] at e0
      have hh := shifted_three_edge_pin (uniformValue t r) ((Q t).getLastD 0)
        (exitCarry (Q t).dropLast (tableFrame (t%76)).lowIn)
        (exitCarry (Q (t+1)).dropLast (tableFrame ((t+1)%76)).lowIn)
        ((Q (t+1)).getLastD 0) ((Q (t+2)).getLastD 0) hu x0b a0b a1b e0 e1 c1 hres
      exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
    · obtain ⟨fTL,fTR⟩ := fN hp
      obtain ⟨q,hq,e0⟩ := shifted_stationary_accept_tail_bounded (capFrame r t)
        (Q t).dropLast (Q (t+1)).dropLast
        (uniformValue t r) ((Q t).getLastD 0) (uniformCarry t r) (uniformDigit t r)
        ((Q (t+1)).getLastD 0) l0 (carry_bound _ _) (uniform_reset' _ _) (uniform_digit' _ _)
        rfl rfl rfl fH0 fH1 fB0 fB1
        (by simp only [capFrame,leftFrame,fR0,List.length_nil,List.replicate_zero])
        (by simp only [capFrame,leftFrame,fR0,fR1,List.length_nil,List.replicate_zero])
        fTL (by simp only [capFrame,leftFrame,fTR,uniform_next,List.replicate_succ,List.replicate_zero]) hb0
      rw [propagation_source_pin r Q h t ht0 hp] at e0
      exact uniform_source_three_edge_pin (uniformValue t r)
        (exitCarry (Q t).dropLast (tableFrame (t%76)).lowIn) q
        (exitCarry (Q (t+1)).dropLast (tableFrame ((t+1)%76)).lowIn)
        ((Q (t+1)).getLastD 0) ((Q (t+2)).getLastD 0) hu a0b hq a1b e0 e1 c1 hres
  rw [← ew,← ev] at hout
  simpa only [uniform_carry] using hout

/-- Explicit certified phases in the two canonical bulk rotations. -/
def refinedPinPhases (r : Nat) : List Nat := if r=0 then
  [0,8,16,17,18,23,24,38,46,47,48,54,76,77,78,84,92,107,108,114,122,130,131,132,137,138,152,160,161,162,168,190,191,192,198,206,221,222]
  else
  [0,1,2,8,16,31,32,38,46,54,55,56,61,62,76,84,85,86,92,114,115,116,122,130,145,146,152,160,168,169,170,175,176,190,198,199,200,206]

private theorem phase_coverage : ∀ r : Fin 2, ∀ t : Fin 228,
    t.val∈refinedPinPhases r.val →
    (PinPhase (((t.val+227)%228)%76) ∧ (((t.val+227)%228)+1)%228=t.val) ∨
    (1≤t.val ∧ t.val+1<228 ∧ RefinementPhase ((t.val-1)%76) ∧
      (uniformValue (t.val-1) r.val=4 ∨ uniformValue (t.val-1) r.val=14)) ∨
    (2≤t.val ∧ RefinementPhase ((t.val-2)%76) ∧
      (uniformValue (t.val-2) r.val=4 ∨ uniformValue (t.val-2) r.val=14)) := by decide +kernel

theorem refined_pin_phases_checked (r : Fin 2) :
    (refinedPinPhases r.val).length=38 ∧ (refinedPinPhases r.val).Nodup ∧
    ∀ t∈refinedPinPhases r.val,t<228 := by
  have hc : ∀ r : Fin 2,
      (refinedPinPhases r.val).length=38 ∧ (refinedPinPhases r.val).Nodup ∧
      ∀ t∈refinedPinPhases r.val,t<228 := by decide +kernel
  exact hc r

/-- Every actual returning cap satisfies all 38 listed tail pins in its
canonical rotation. This does not assert that other phases are unpinned. -/
theorem returning_left_refined_pins (r : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap r.val Q) (t : Nat) (hm : t∈refinedPinPhases r.val) :
    (Q t).getLastD 0=uniformValue t r.val := by
  have ht := (refined_pin_phases_checked r).2.2 t hm
  have hc := phase_coverage r ⟨t,ht⟩ hm
  dsimp only at hc
  rcases hc with hb | hs | hs
  · obtain ⟨hp,he⟩ := hb
    have hh := returning_left_pin r.val Q h ((t+227)%228) (Nat.mod_lt _ (by decide)) hp
    simpa only [he] using hh.1
  · obtain ⟨ht1,ht2,hp,hu⟩ := hs
    have hh := returning_left_refinement r.val Q h (t-1) (by omega) hp hu
    have he : t-1+1=t := by omega
    simpa only [he] using hh.1
  · obtain ⟨ht2,hp,hu⟩ := hs
    have hh := returning_left_refinement r.val Q h (t-2) (by omega) hp hu
    have he : t-2+2=t := by omega
    simpa only [he] using hh.2.1

theorem checked_left_refined_pins (r : Fin 2) (rows : List (List Nat))
    (h : leftRowsB r.val rows=true) (t : Nat) (hm : t∈refinedPinPhases r.val) :
    (rowFn rows t).getLastD 0=uniformValue t r.val := by
  exact returning_left_refined_pins r (rowFn rows)
    (returning_left_of_checked r.val rows h) t hm

#print axioms uniform_nextBulk
#print axioms returning_left_refinement
#print axioms refined_pin_phases_checked
#print axioms returning_left_refined_pins
#print axioms checked_left_refined_pins

end UniformCapLeftTailDynamics
