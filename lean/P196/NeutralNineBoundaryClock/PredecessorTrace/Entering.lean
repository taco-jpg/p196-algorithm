import P196.NeutralNineBoundaryClock.PredecessorTrace.Main

/-! The previously omitted entering-predecessor case. On a stationary
even edge from a row with nineteen trailing nines, the physical high pad
supplies the next row's first predecessor. Its value and inlet are tied
to the SAME supplied source/target states and original frame. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem actual_window :
    ∀ (P P' : List Nat) (t : Nat),
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      let c := leftCarry P t
      let h := exitCarry (P++[9,9]).reverse (1-c)
      window (P++[9,9]) (tableFrame (t%76)).lowIn (1-c) [9*(1-c)]
        (highPrefix (tableFrame (t%76)) h)
        (List.replicate (tableFrame (t%76)).highRight0.length (9*c))=
          targetWord t P' := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineTailBudget.Physical
      `NeutralNineTailBudget.accepted_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- The reverse exit is computed from the actual sole defect after its
twenty-one neutral cells. It is not replaced by a guessed exterior port. -/
def enteringValue (t x c : Nat) : Nat :=
  (x+(tableFrame (t%76)).lowIn)%10+
    (highPrefix (tableFrame (t%76)) ((x+(1-c))/10)).headD 0

theorem even_entry_coefficient (P T : List Nat) (x y t : Nat)
    (hp : P=x::List.replicate 19 9)
    (he : t%2=0) (hm : move t=0)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) ((y::T)++[9,9])) :
    y=enteringValue t x (leftCarry P t) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hQ : P++[9,9]=x::List.replicate 21 9 := by
    rw [hp]
    rfl
  have hx : x≤18 := h.1 x (by rw [hQ]; simp)
  have hl : f.lowIn≤1 := hf.lowIn
  have hxcarry : (x+f.lowIn)/10≤1 := by omega
  have hreset : (x+f.lowIn)/10=c := by
    change (x+f.lowIn)/10=exitCarry (P++[9,9]) f.lowIn
    rw [hQ]
    change (x+f.lowIn)/10=exitCarry (List.replicate 21 9) ((x+f.lowIn)/10)
    exact (nine_exit 21 ((x+f.lowIn)/10) hxcarry).symm
  have hj : j=(x+(1-c))/10 := by
    change exitCarry (P++[9,9]).reverse (1-c)=(x+(1-c))/10
    rw [hQ,List.reverse_cons,List.reverse_replicate,exit_append,
      nine_exit 21 (1-c) (by omega)]
    rfl
  have hH : (highPrefix f j).length=1 := by
    simpa only [he,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hH
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,he,if_pos rfl] using (table_facts t).2.1
  have hSum : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
  have hR : f.highRight0.length=0 := by omega
  have hTL : f.targetLeft=[] := by
    apply List.length_eq_zero_iff.mp
    exact (table_facts t).2.2.1.trans hm
  have hwin := actual_window P (y::T) t h
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
    (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
      targetWord t (y::T) at hwin
  rw [hQ,hb,hR,List.replicate_zero,
    even_tail_window x f.lowIn c 21 b hc hreset] at hwin
  change [(x+f.lowIn)%10+b,9*(1-c)+(x+(1-c))%10]++
      List.replicate 21 9=
    f.targetLeft++((y::T)++[9,9])++List.replicate f.targetRight.length 9 at hwin
  rw [hTL,List.nil_append] at hwin
  have hhead := congrArg (fun A : List Nat => A.headD 0) hwin
  change (x+f.lowIn)%10+b=y at hhead
  change y=(x+f.lowIn)%10+(highPrefix f ((x+(1-c))/10)).headD 0
  rw [← hj,hb]
  exact hhead.symm

def EnteringPredecessorEdge (t : Nat) (s z : BoundaryState)
    (p q : PredecessorState) : Prop :=
  t%2=0 → move t=0 → p.previous=none →
    q.previous=some (enteringValue t s.defect s.carry) ∧
      q.inlet=(tableFrame (((t+1)%228)%76)).lowIn

instance (t : Nat) (s z : BoundaryState) (p q : PredecessorState) :
    Decidable (EnteringPredecessorEdge t s z p q) := by
  unfold EnteringPredecessorEdge
  infer_instance

/-- The entering coefficient is the actual target predecessor. The
source/target words and both inlet witnesses are the supplied ones. -/
theorem actual_entering_predecessor (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (s z : BoundaryState)
    (p q : PredecessorState)
    (hRs : RealizesBoundary P t s)
    (hBase : RefinedBoundaryEdge t s z)
    (hGood : GoodPredecessor t s p)
    (hGood' : GoodPredecessor ((t+1)%228) z q)
    (hP : RealizesPredecessor (P t) t s p)
    (hP' : RealizesPredecessor (P ((t+1)%228)) ((t+1)%228) z q) :
    EnteringPredecessorEdge t s z p q := by
  intro he hm hp
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hs : s.run=19 := by
    have hh : s.run=19 ∧ p.inlet=(tableFrame (t%76)).lowIn := by
      simpa only [hp] using hGood.2.1
    exact hh.1
  have hEdge := hBase.1
  simp only [BoundaryEdge,if_pos he] at hEdge
  have hz : z.run=18 := by omega
  have hsource : P t=s.defect::List.replicate 19 9 := by
    rcases hP with ⟨E,hE,hNone,hIn⟩
    have hE0 := hNone hp
    simpa only [hp,previousWord,hE0,hs,List.nil_append,List.singleton_append] using hE
  cases hq : q.previous with
  | none =>
      have hh : z.run=19 ∧ q.inlet=(tableFrame (j%76)).lowIn := by
        simpa only [hq] using hGood'.2.1
      omega
  | some v =>
      obtain ⟨D,hD,hOut⟩ := realizes_pair (P j) j z q v hP' hq
      have hdsize := congrArg List.length hD
      simp only [hw j hj,List.length_append,List.length_cons,List.length_nil,
        List.length_replicate,hz] at hdsize
      have hD0 : D=[] := List.length_eq_zero_iff.mp (by omega)
      have htarget : P j=v::z.defect::List.replicate 18 9 := by
        simpa only [hD0,hz,List.nil_append,List.cons_append] using hD
      have hA : Accept (leftFrameAt t (leftCarry (P t) t))
          (P t++[9,9]) ((v::z.defect::List.replicate 18 9)++[9,9]) := by
        have hA0 : Accept (leftFrameAt t (leftCarry (P t) t))
            (P t++[9,9]) (P j++[9,9]) := hL t ht
        simpa only [htarget] using hA0
      have hv := even_entry_coefficient (P t)
        (z.defect::List.replicate 18 9) s.defect v t hsource he hm hA
      refine ⟨?_,?_⟩
      · apply congrArg some
        simpa only [hRs.2.1] using hv
      · rw [hD0] at hOut
        exact hOut

#print axioms even_entry_coefficient
#print axioms actual_entering_predecessor
end NeutralNineBoundaryClock.PredecessorTrace
