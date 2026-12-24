import P196.NeutralNineBoundaryClock.PredecessorTrace.Main
import P196.NeutralNineOddAbsorption.Route

/-! The actual boundary of an odd moving LEFT edge with target run18.
The same seventeen source coefficients form the accepted inverse Route.
Its true high exit is also used in all three source-prefix equations:
the cropped head, the retained target predecessor, and the target defect.

This is the target-Some counterpart of researcher12's accepted target19
interface in PredecessorTrace.SaturatedTarget. The two target cases stay
distinct. No route language, normalization, finite census, or independent
port choice is introduced here. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.TargetEighteen

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
open NeutralNineBoundaryClock.PredecessorTrace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the accepted whole-word physical normalization exactly. -/
private theorem odd_aligned_output :
    ∀ (P P' : List Nat) (t : Nat), t%2=1 →
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      NeutralRunInverse.aligned P (tableFrame (t%76)).lowIn (1-leftCarry P t)++
        List.replicate 3 9=targetWord t P' := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineOddAbsorption.Route
      `NeutralNineOddAbsorption.odd_aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- The cropped head and both retained target coefficients share the
very same suffix exit and the same genuine low inlet. This is a necessary
condition on the complete original Accept edge, with its guard retained. -/
theorem odd_moving_target_eighteen (P P' : List Nat) (t w x : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (ho : t%2=1) (hm : move t=1)
    (hshape : P'=[w,x]++List.replicate 18 9)
    (htail : tailNines P'=18)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9])) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry P t
    ∃ a b d B, P=[a,b,d]++B ∧ B.length=17 ∧
      NeutralRunInverse.Route
        (state ((d+(b+(a+l)/10)/10)/10) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      (a+l)%10+(a+(b+(d+exitCarry B.reverse (1-c))/10)/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0 ∧
      (b+(a+l)/10)%10+(b+(d+exitCarry B.reverse (1-c))/10)%10=w ∧
      (d+(b+(a+l)/10)/10)%10+(d+exitCarry B.reverse (1-c))%10=x := by
  dsimp only
  obtain ⟨A,B,hP,hB,hroute⟩ :=
    NeutralNineOddAbsorption.odd_target_suffix_route P P' t hw hw' ho h
  have hB17 : B.length=17 := by simpa only [htail,hm] using hB
  have hA3 : A.length=3 := by
    have hl := congrArg List.length hP
    simp only [hw,List.length_append,hB17] at hl
    omega
  obtain ⟨a,b,d,rfl⟩ : ∃ a b d, A=[a,b,d] := by
    cases A with
    | nil => simp at hA3
    | cons a A =>
      cases A with
      | nil => simp at hA3
      | cons b A =>
        cases A with
        | nil => simp at hA3
        | cons d R =>
          have hR : R=[] := by
            apply List.length_eq_zero_iff.mp
            simp only [List.length_cons] at hA3
            omega
          exact ⟨a,b,d,by rw [hR]⟩
  let f := tableFrame (t%76)
  let l := f.lowIn
  let c := leftCarry P t
  let k := exitCarry B.reverse (1-c)
  let u := (a+l)%10+(a+(b+(d+k)/10)/10)%10
  let v := (b+(a+l)/10)%10+(b+(d+k)/10)%10
  let z := (d+(b+(a+l)/10)/10)%10+(d+k)%10
  have hprefix : NeutralRunInverse.aligned [a,b,d] l k=[u,v,z] := by
    simp [NeutralRunInverse.aligned,digits,exitCarry,u,v,z]
  have hraw : NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9=
      targetWord t P' := odd_aligned_output P P' t ho h
  have hsource :
      (NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9).take 3=[u,v,z] := by
    rw [hP,aligned_append]
    change ((NeutralRunInverse.aligned [a,b,d] l k++
      NeutralRunInverse.aligned B (exitCarry [a,b,d] l) (1-c))++
        List.replicate 3 9).take 3=[u,v,z]
    rw [hprefix]
    simp
  have hL : f.targetLeft.length=1 := (table_facts t).2.2.1.trans hm
  obtain ⟨pad,hpad⟩ := List.length_eq_one_iff.mp hL
  have htarget : (targetWord t P').take 3=[pad,w,x] := by
    rw [target_as_nines]
    change (f.targetLeft++P'++List.replicate (3-move t) 9).take 3=[pad,w,x]
    rw [hpad,hshape]
    simp
  have hboth : [u,v,z]=[pad,w,x] :=
    hsource.symm.trans ((congrArg (fun W : List Nat => W.take 3) hraw).trans htarget)
  simp only [List.cons.injEq] at hboth
  refine ⟨a,b,d,B,hP,hB17,?_,?_,?_,?_⟩
  · simpa only [exitCarry,digits] using hroute
  · change u=f.targetLeft.headD 0
    rw [hpad]
    exact hboth.1
  · exact hboth.2.1
  · exact hboth.2.2.1

/-- Apply the three-prefix interface to the SAME supplied actual target
boundary and predecessor state. At target run18 the prefix before its
predecessor is empty, so its inlet is the actual next-frame low inlet.
The genuine edge at t=227 targets P 0; no 76-row identification is used. -/
theorem actual_target_eighteen (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1) (hm : move t=1)
    (z : BoundaryState) (q : PredecessorState)
    (hRz : RealizesBoundary P ((t+1)%228) z)
    (hRq : RealizesPredecessor (P ((t+1)%228)) ((t+1)%228) z q)
    (hGood : GoodPredecessor ((t+1)%228) z q)
    (hz : z.run=18) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry (P t) t
    ∃ w a b d B, q.previous=some w ∧
      q.inlet=(tableFrame (((t+1)%228)%76)).lowIn ∧
      P t=[a,b,d]++B ∧ B.length=17 ∧
      NeutralRunInverse.Route
        (state ((d+(b+(a+l)/10)/10)/10) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      (a+l)%10+(a+(b+(d+exitCarry B.reverse (1-c))/10)/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0 ∧
      (b+(a+l)/10)%10+(b+(d+exitCarry B.reverse (1-c))/10)%10=w ∧
      (d+(b+(a+l)/10)/10)%10+(d+exitCarry B.reverse (1-c))%10=z.defect := by
  dsimp only
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  obtain ⟨w,hq⟩ : ∃ w, q.previous=some w := by
    cases hp : q.previous with
    | none =>
      have hn : z.run=19 ∧ q.inlet=(tableFrame (j%76)).lowIn := by
        simpa only [hp] using hGood.2.1
      omega
    | some w => exact ⟨w,by simp only [hp]⟩
  obtain ⟨E,hE,hIn⟩ := realizes_pair (P j) j z q w hRq hq
  have hE0 : E=[] := by
    have hn := congrArg List.length hE
    simp only [hw j hj,hz,List.length_append,List.length_cons,
      List.length_nil,List.length_replicate] at hn
    apply List.length_eq_zero_iff.mp
    omega
  have hshape : P j=[w,z.defect]++List.replicate 18 9 := by
    simpa only [hE0,hz,List.nil_append] using hE
  have hIn0 : q.inlet=(tableFrame (j%76)).lowIn := by
    simpa only [hE0,exitCarry,digits] using hIn
  have htail : tailNines (P j)=18 := hRz.1.symm.trans hz
  obtain ⟨a,b,d,B,hP,hB,hroute,hhead,hprevious,hdefect⟩ :=
    odd_moving_target_eighteen (P t) (P j) t w z.defect
      (hw t ht) (hw j hj) ho hm hshape htail (hL t ht)
  exact ⟨w,a,b,d,B,hq,hIn0,hP,hB,hroute,hhead,hprevious,hdefect⟩

#print axioms odd_moving_target_eighteen
#print axioms actual_target_eighteen
end NeutralNineBoundaryClock.PredecessorTrace.TargetEighteen
