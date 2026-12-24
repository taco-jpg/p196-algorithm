import P196.NeutralNineBoundaryClock.PredecessorTrace.Main

/-! The complementary cropped-predecessor case. On a moving odd edge,
a source with two free coefficients before its neutral suffix emits a
first coefficient that is removed by the ORIGINAL target-left crop.
That coefficient must equal the actual exterior target value. The
same supplied predecessor state and genuine inlet are retained. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The physical crop is not a free discarded digit. The actual odd
window forces its value to the original target-left coefficient. -/
theorem odd_leading_pair_crop (P P' : List Nat) (w x r t : Nat)
    (hp : P=[w,x]++List.replicate r 9)
    (ho : t%2=1) (hm : move t=1)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9])) :
    (w+(tableFrame (t%76)).lowIn)%10+
      (w+(x+(1-leftCarry P t))/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0 := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let l := f.lowIn
  let k := (x+(1-c))/10
  let v := (w+l)%10+(w+k)%10
  have hsrc : P=[w]++[x]++List.replicate r 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  have hraw := odd_defect_raw P P' [w] x r t hsrc ho h
  change targetWord t P'=
    NeutralRunInverse.aligned [w] l k++
      [(x+exitCarry [w] l)%10+(x+(1-c))%10]++
        List.replicate (r+3) 9 at hraw
  have hsingle : NeutralRunInverse.aligned [w] l k=[v] := by
    simp [NeutralRunInverse.aligned,digits,exitCarry,v]
  rw [hsingle] at hraw
  have hL : f.targetLeft.length=1 := by
    exact (table_facts t).2.2.1.trans hm
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hL
  have htarget : targetWord t P'=
      [b]++P'++List.replicate (3-move t) 9 := by
    rw [target_as_nines]
    change f.targetLeft++P'++List.replicate (3-move t) 9=_
    rw [hb]
  have hhead := congrArg (fun Q : List Nat => Q.headD 0)
    (htarget.symm.trans hraw)
  change b=v at hhead
  change v=f.targetLeft.headD 0
  rw [hb]
  exact hhead.symm

/-- This fills only the missing Some-to-None moving odd edge.
Retained-pair equations remain the existing PredecessorEdge. -/
def LeavingPredecessorEdge (t : Nat) (s z : BoundaryState)
    (p q : PredecessorState) : Prop :=
  t%2=1 → move t=1 → z.run=s.run+move t → q.previous=none →
    match p.previous with
    | none => False
    | some w =>
        (w+p.inlet)%10+
          (w+(s.defect+(1-s.carry))/10)%10=
            (tableFrame (t%76)).targetLeft.headD 0

instance (t : Nat) (s z : BoundaryState) (p q : PredecessorState) :
    Decidable (LeavingPredecessorEdge t s z p q) := by
  unfold LeavingPredecessorEdge
  cases p.previous <;> infer_instance

/-- Actual original228 acceptance supplies the cropped-value equation.
No target row is identified with the row76 phases earlier. The source
prefix is proved empty from the supplied width/run witnesses, so its
inlet is the genuine original low inlet. -/
theorem actual_leaving_predecessor (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (s z : BoundaryState)
    (p q : PredecessorState)
    (hRs : RealizesBoundary P t s)
    (hGood : GoodPredecessor t s p)
    (hGood' : GoodPredecessor ((t+1)%228) z q)
    (hP : RealizesPredecessor (P t) t s p) :
    LeavingPredecessorEdge t s z p q := by
  intro ho hm hRun hq
  have hz : z.run=19 := by
    have hh : z.run=19 ∧
        q.inlet=(tableFrame (((t+1)%228)%76)).lowIn := by
      simpa only [hq] using hGood'.2.1
    exact hh.1
  have hr : s.run=18 := by omega
  cases hp : p.previous with
  | none =>
      have hh : s.run=19 ∧ p.inlet=(tableFrame (t%76)).lowIn := by
        simpa only [hp] using hGood.2.1
      omega
  | some w =>
      obtain ⟨E,hE,hIn⟩ := realizes_pair (P t) t s p w hP hp
      have hlen := congrArg List.length hE
      simp only [hw t ht,hr,List.length_append,List.length_cons,
        List.length_nil,List.length_replicate] at hlen
      have hE0 : E=[] := List.length_eq_zero_iff.mp (by omega)
      have hsource : P t=[w,s.defect]++List.replicate 18 9 := by
        simpa only [hE0,hr,List.nil_append] using hE
      have hInlet : p.inlet=(tableFrame (t%76)).lowIn := by
        simpa only [hE0,exitCarry,digits] using hIn
      have hvalue := odd_leading_pair_crop (P t) (P ((t+1)%228))
        w s.defect 18 t hsource ho hm (hL t ht)
      simpa only [hp,hInlet,hRs.2.1] using hvalue

#print axioms odd_leading_pair_crop
#print axioms actual_leaving_predecessor
end NeutralNineBoundaryClock.PredecessorTrace
