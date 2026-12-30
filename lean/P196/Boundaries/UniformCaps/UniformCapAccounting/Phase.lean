import P196.Boundaries.UniformCaps.UniformCapAccounting.Checker

namespace N76UniformCapAccounting

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def RightFields (f : CapFrame) : Prop :=
  f.lowHead0=[f.lowHead0.headD 0] ∧
  f.lowHead1=[f.lowHead0.headD 0+1] ∧ f.highRight1=f.highRight0

private instance (f : CapFrame) : Decidable (RightFields f) := by
  unfold RightFields
  infer_instance

private theorem table_right_fields : ∀ i : Fin 76, RightFields (tableFrame i) := by decide

def chargeCoefficient (f : CapFrame) : Int :=
  paritySign f.targetLeft.length * (1+paritySign f.highLeft0.length)

def chargeOffset (f : CapFrame) (c d v : Nat) (s : Int) : Int :=
  paritySign f.targetLeft.length *
    ((1+paritySign f.highLeft0.length)*(c:Int) +
      s*((f.lowHead0.headD 0:Int)+paritySign f.highLeft0.length *
        (alternatingSum f.highRight0-(f.highIn:Int))) +
      alternatingSum (List.replicate f.highLeft0.length d) -
      alternatingSum (List.replicate f.targetLeft.length v) -
      paritySign f.targetLeft.length*s*alternatingSum f.targetRight)

/-- Exact physical right-port accounting, after the two reset collar cells.
Both target alignments and both source alignments are retained. -/
theorem right_frame_charge (f : CapFrame) (u c d v : Nat) (Q Z : List Nat)
    (hf : Shape f) (hF : RightFields f)
    (hc : c≤1) (hreset : ∀ b, b≤1 → (u+b)/10=c)
    (hlen : Q.length=Z.length)
    (h : Accept (rightFrame f c d v) ([u,u]++Q) ([v,v]++Z)) :
    alternatingSum Z%11 =
      (chargeCoefficient f*alternatingSum Q+
        chargeOffset f c d v (paritySign Q.length))%11 := by
  let X := [u,u]++Q
  have hQ : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_right [u,u] hx)
  have hx := (collar_interfaces f [] Q u c ((u+c)%10)
    hf (by simp [bounded]) hQ hc hreset rfl).2.1
  change exitCarry X.reverse f.highIn=c at hx
  have he : exitCarry X c≤1 := exit_bound X c hc h.1
  have hpad : (if exitCarry X c=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X c] := by
    have hb : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin := h.2.2.1
  change window X c f.highIn
    (if exitCarry X c=0 then f.lowHead0 else f.lowHead1)
    (if exitCarry X.reverse f.highIn=0 then List.replicate f.highLeft0.length d
      else List.replicate f.highLeft0.length d)
    (if exitCarry X c=0 then f.highRight0 else f.highRight1) =
    List.replicate f.targetLeft.length v++([v,v]++Z)++f.targetRight at hwin
  simp only [ite_self,hpad,hF.2.2] at hwin
  have hw := window_charge X [f.lowHead0.headD 0+exitCarry X c]
    (List.replicate f.highLeft0.length d) f.highRight0 c f.highIn
    (by simpa only [List.length_cons,List.length_nil,List.length_replicate] using hf.highSum.symm)
  rw [hwin,hx] at hw
  simp only [X,alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,List.length_replicate,paritySign_add,paritySign,
    Int.ofNat_add,Int.sub_zero,Int.sub_self,Int.neg_neg,Int.one_mul,
    Int.zero_add,Int.add_zero,Int.mul_zero,Int.zero_mul,Int.neg_mul,Int.mul_one] at hw
  rw [← hlen] at hw
  unfold chargeCoefficient chargeOffset
  rcases paritySign_cases Q.length with hs | hs <;>
    rcases paritySign_cases f.highLeft0.length with ha | ha <;>
    rcases paritySign_cases f.targetLeft.length with hb | hb <;>
    simp only [hs,ha,hb,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,
      Int.neg_neg] at hw ⊢ <;> omega

def phaseCoefficient (t : Nat) : Int := chargeCoefficient (tableFrame (t%76))
def phaseChargeOffset (r width t : Nat) : Int :=
  chargeOffset (tableFrame (t%76)) (uniformCarry t r) (uniformDigit t r)
    (uniformValue (t+1) r) (paritySign width)

theorem returning_right_charge_step (r : Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q) (t : Nat) (ht : t<228) :
    alternatingSum (Q ((t+1)%228))%11 =
      (phaseCoefficient t*alternatingSum (Q t)+
        phaseChargeOffset r (Q 0).length t)%11 := by
  have hs := h t ht
  rw [Nat.mod_eq_of_lt ht] at hs
  have hc : uniformCarry t r≤1 := by
    rw [carry_eq]
    have hu := six_bound r t
    unfold sixCarry
    omega
  have hr : ∀ b, b≤1 → (uniformValue t r+b)/10=uniformCarry t r := by
    intro b hb
    simpa only [value_eq,carry_eq] using six_reset r t b hb
  have hh := right_frame_charge (tableFrame (t%76))
    (uniformValue t r) (uniformCarry t r) (uniformDigit t r)
    (uniformValue (t+1) r) (Q t) (Q ((t+1)%228))
    (table_shape (t%76) (Nat.mod_lt _ (by decide)))
    (table_right_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩) hc hr
    ((hW t ht).trans (hW ((t+1)%228) (Nat.mod_lt _ (by decide))).symm) hs
  simpa only [phaseCoefficient,phaseChargeOffset,hW t ht] using hh

#print axioms right_frame_charge
#print axioms returning_right_charge_step
end N76UniformCapAccounting
