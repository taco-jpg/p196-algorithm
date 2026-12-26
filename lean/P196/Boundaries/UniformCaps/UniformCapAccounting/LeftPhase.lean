import P196.Boundaries.UniformCaps.UniformCapAccounting.Phase

namespace N76UniformCapAccounting

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- The contribution of the actual high exit together with its physical
left pad.  Phases 26 and 68 retain the real decimal wrap from 9 to 0. -/
def leftBoundaryCharge (f : CapFrame) : Int :=
  if f.highLeft0.length=0 then (if f.prefix0 then 0 else 1)
  else if f.prefix0 then (f.highLeft0.headD 0:Int)
  else (f.highLeft1.headD 0:Int)-1

/-- Both possible actual high exits are inspected, subject to the original
prefix guard.  This is a finite field property of the physical frame. -/
def LeftFields (f : CapFrame) : Prop :=
  ∀ e : Fin 2,
    (if e.val=0 then f.prefix0 else f.prefix1)=true →
    paritySign f.highLeft0.length*(e.val:Int)+
      alternatingSum (if e.val=0 then f.highLeft0 else f.highLeft1)=
      leftBoundaryCharge f

private instance (f : CapFrame) : Decidable (LeftFields f) := by
  unfold LeftFields
  infer_instance

private theorem table_left_fields : ∀ i : Fin 76, LeftFields (tableFrame i) := by decide

def leftChargeOffset (f : CapFrame) (c d v : Nat) (s : Int) : Int :=
  paritySign f.targetLeft.length *
    ((f.lowIn:Int)+leftBoundaryCharge f-
      (1+paritySign f.highLeft0.length)*s*(c:Int)+s*(d:Int)+
      paritySign f.highLeft0.length*s*
        alternatingSum (List.replicate f.highRight0.length d)-
      alternatingSum f.targetLeft-
      paritySign f.targetLeft.length*s*
        alternatingSum (List.replicate f.targetRight.length v))

/-- Exact left-port charge after the two reset collar cells, with the
physical prefix guard and all four source/target alignments retained. -/
theorem left_frame_charge (f : CapFrame) (u c d v : Nat) (Q Z : List Nat)
    (hf : Shape f) (hF : LeftFields f)
    (hc : c≤1) (hreset : ∀ b, b≤1 → (u+b)/10=c)
    (hlen : Q.length=Z.length)
    (h : Accept (leftFrame f c d v) (Q++[u,u]) (Z++[v,v])) :
    alternatingSum Z%11 =
      (chargeCoefficient f*alternatingSum Q+
        leftChargeOffset f c d v (paritySign Q.length))%11 := by
  let X := Q++[u,u]
  let H := if exitCarry X.reverse c=0 then f.highLeft0 else f.highLeft1
  have hQ : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_left [u,u] hx)
  have hx := (collar_interfaces f Q [] u c ((u+c)%10)
    hf hQ (by simp [bounded]) hc hreset rfl).1
  change exitCarry X f.lowIn=c at hx
  have he : exitCarry X.reverse c≤1 :=
    exit_bound X.reverse c hc (by simpa only [bounded,List.mem_reverse] using h.1)
  have hguard := h.2.1
  change (if exitCarry X.reverse c=0 then f.prefix0 else f.prefix1)=true at hguard
  have hboundary := hF ⟨exitCarry X.reverse c,by omega⟩ hguard
  change paritySign f.highLeft0.length*(exitCarry X.reverse c:Int)+
    alternatingSum H=leftBoundaryCharge f at hboundary
  have hH : H.length=f.highLeft0.length := by
    dsimp only [H]
    split <;> simp only [hf.highLeft]
  have hwin := h.2.2.1
  change window X f.lowIn c
    (if exitCarry X f.lowIn=0 then [d] else [d]) H
    (if exitCarry X f.lowIn=0 then List.replicate f.highRight0.length d
      else List.replicate f.highRight0.length d) =
    f.targetLeft++(Z++[v,v])++List.replicate f.targetRight.length v at hwin
  simp only [ite_self] at hwin
  have hw := window_charge X [d] H (List.replicate f.highRight0.length d)
    f.lowIn c (by simpa only [List.length_cons,List.length_nil,
      List.length_replicate,hH] using hf.highSum.symm)
  rw [hwin,hx,hH] at hw
  simp only [X,alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,List.length_replicate,paritySign_add,paritySign,
    Int.ofNat_add,Int.sub_zero,Int.sub_self,Int.neg_neg,Int.one_mul,
    Int.zero_add,Int.add_zero,Int.mul_zero,Int.zero_mul,Int.neg_mul,Int.mul_one] at hw
  rw [← hlen] at hw
  simp only [X] at hboundary
  unfold chargeCoefficient leftChargeOffset
  rcases paritySign_cases Q.length with hs | hs <;>
    rcases paritySign_cases f.highLeft0.length with ha | ha <;>
    rcases paritySign_cases f.targetLeft.length with hb | hb <;>
    simp only [hs,ha,hb,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,
      Int.neg_neg] at hw hboundary ⊢ <;> omega

def leftCapStep (t r : Nat) (Q Z : List Nat) : Prop :=
  Accept (leftFrame (tableFrame (t%76)) (uniformCarry t r)
      (uniformDigit t r) (uniformValue (t+1) r))
    (Q++[uniformValue t r,uniformValue t r])
    (Z++[uniformValue (t+1) r,uniformValue (t+1) r])

def ReturningLeftCap (r : Nat) (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → leftCapStep t r (Q (t%228)) (Q ((t+1)%228))

def leftPhaseChargeOffset (r width t : Nat) : Int :=
  leftChargeOffset (tableFrame (t%76)) (uniformCarry t r) (uniformDigit t r)
    (uniformValue (t+1) r) (paritySign width)

theorem returning_left_charge_step (r : Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228) :
    alternatingSum (Q ((t+1)%228))%11 =
      (phaseCoefficient t*alternatingSum (Q t)+
        leftPhaseChargeOffset r (Q 0).length t)%11 := by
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
  have hh := left_frame_charge (tableFrame (t%76))
    (uniformValue t r) (uniformCarry t r) (uniformDigit t r)
    (uniformValue (t+1) r) (Q t) (Q ((t+1)%228))
    (table_shape (t%76) (Nat.mod_lt _ (by decide)))
    (table_left_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩) hc hr
    ((hW t ht).trans (hW ((t+1)%228) (Nat.mod_lt _ (by decide))).symm) hs
  simpa only [phaseCoefficient,leftPhaseChargeOffset,hW t ht] using hh

theorem returning_left_of_checked (r : Nat) (rows : List (List Nat))
    (h : leftRowsB r rows=true) : ReturningLeftCap r (rowFn rows) := by
  have hs : ∀ t ∈ List.range 228, leftRowB r rows t=true := by
    have hp : rows.length=228 ∧
        ∀ t ∈ List.range 228, leftRowB r rows t=true := by
      simpa only [leftRowsB,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using h
    exact hp.2
  intro t ht
  have hb := hs t (List.mem_range.mpr ht)
  unfold leftRowB at hb
  have ha := (acceptB_iff _ _ _).mp hb
  simpa only [leftCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using ha

#print axioms left_frame_charge
#print axioms returning_left_charge_step
#print axioms returning_left_of_checked
end N76UniformCapAccounting
