import P196.NeutralNineBoundaryClock.PredecessorTrace.Main
import P196.NeutralNineOddAbsorption.Route

/-! Exact outer boundary of an odd moving edge whose genuine target has
nineteen trailing nines.  The existing inverse Route is retained on the
same eighteen source coefficients.  Its omitted two-cell prefix supplies
both the actual cropped value and the actual retained target defect.
No independent port or replacement predecessor state is introduced. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
open NeutralNineBoundaryClock.PredecessorTrace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the already accepted whole-word physical normalization.  This
is an exact reference to its proof term, not another normalization proof. -/
private theorem odd_aligned_output :
    ∀ (P P' : List Nat) (t : Nat), t%2=1 →
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      NeutralRunInverse.aligned P (tableFrame (t%76)).lowIn (1-leftCarry P t)++
        List.replicate 3 9=targetWord t P' := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineOddAbsorption.Route
      `NeutralNineOddAbsorption.odd_aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- A saturated target fixes the entire physical prefix/route interface.
The suffix high exit in both prefix equations is the very same exit
used at the initial state of the original inverse Route. -/
theorem odd_moving_target_nineteen (P P' : List Nat) (t x : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (ho : t%2=1) (hm : move t=1)
    (hshape : P'=[x]++List.replicate 19 9)
    (htail : tailNines P'=19)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9])) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry P t
    ∃ a b B, P=[a,b]++B ∧ B.length=18 ∧
      NeutralRunInverse.Route
        (state ((b+(a+l)/10)/10) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      (a+l)%10+(a+(b+exitCarry B.reverse (1-c))/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0 ∧
      (b+(a+l)/10)%10+(b+exitCarry B.reverse (1-c))%10=x := by
  dsimp only
  obtain ⟨A,B,hP,hB,hroute⟩ :=
    NeutralNineOddAbsorption.odd_target_suffix_route P P' t hw hw' ho h
  have hB18 : B.length=18 := by simpa only [htail,hm] using hB
  have hA2 : A.length=2 := by
    have hl := congrArg List.length hP
    simp only [hw,List.length_append,hB18] at hl
    omega
  obtain ⟨a,b,rfl⟩ : ∃ a b, A=[a,b] := by
    cases A with
    | nil => simp at hA2
    | cons a A =>
      cases A with
      | nil => simp at hA2
      | cons b R =>
        have hR : R=[] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at hA2
          omega
        exact ⟨a,b,by rw [hR]⟩
  let f := tableFrame (t%76)
  let l := f.lowIn
  let c := leftCarry P t
  let k := exitCarry B.reverse (1-c)
  let u := (a+l)%10+(a+(b+k)/10)%10
  let v := (b+(a+l)/10)%10+(b+k)%10
  have hprefix : NeutralRunInverse.aligned [a,b] l k=[u,v] := by
    simp [NeutralRunInverse.aligned,digits,exitCarry,u,v]
  have hraw : NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9=
      targetWord t P' := odd_aligned_output P P' t ho h
  have hsource :
      (NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9).take 2=[u,v] := by
    rw [hP,aligned_append]
    change ((NeutralRunInverse.aligned [a,b] l k++
      NeutralRunInverse.aligned B (exitCarry [a,b] l) (1-c))++
        List.replicate 3 9).take 2=[u,v]
    rw [hprefix]
    simp
  have hL : f.targetLeft.length=1 := (table_facts t).2.2.1.trans hm
  obtain ⟨pad,hpad⟩ := List.length_eq_one_iff.mp hL
  have htarget : (targetWord t P').take 2=[pad,x] := by
    rw [target_as_nines]
    change (f.targetLeft++P'++List.replicate (3-move t) 9).take 2=[pad,x]
    rw [hpad,hshape]
    simp
  have hboth : [u,v]=[pad,x] :=
    hsource.symm.trans ((congrArg (fun W : List Nat => W.take 2) hraw).trans htarget)
  simp only [List.cons.injEq] at hboth
  refine ⟨a,b,B,hP,hB18,?_,?_,?_⟩
  · simpa only [exitCarry,digits] using hroute
  · change u=f.targetLeft.headD 0
    rw [hpad]
    exact hboth.1
  · exact hboth.2.1

/-- Apply the boundary equations to the same supplied target state.
The optional predecessor is absent exactly at its actual run19 boundary.
All source carries come from the physical word, and t=227 uses P 0. -/
theorem actual_saturated_target (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1) (hm : move t=1)
    (z : BoundaryState) (q : PredecessorState)
    (hRz : RealizesBoundary P ((t+1)%228) z)
    (hGood : GoodPredecessor ((t+1)%228) z q)
    (hq : q.previous=none) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry (P t) t
    ∃ a b B, P t=[a,b]++B ∧ B.length=18 ∧
      NeutralRunInverse.Route
        (state ((b+(a+l)/10)/10) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      (a+l)%10+(a+(b+exitCarry B.reverse (1-c))/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0 ∧
      (b+(a+l)/10)%10+(b+exitCarry B.reverse (1-c))%10=z.defect := by
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hz : z.run=19 := by
    have hh : z.run=19 ∧
        q.inlet=(tableFrame (j%76)).lowIn := by
      simpa only [hq] using hGood.2.1
    exact hh.1
  obtain ⟨A,hA⟩ := hRz.2.2
  change P j=A++[z.defect]++List.replicate z.run 9 at hA
  have hA0 : A=[] := by
    have hn := congrArg List.length hA
    simp only [hw j hj,hz,List.length_append,List.length_cons,
      List.length_nil,List.length_replicate] at hn
    apply List.length_eq_zero_iff.mp
    omega
  have hshape : P j=[z.defect]++List.replicate 19 9 := by
    simpa only [hA0,hz,List.nil_append] using hA
  have htail : tailNines (P j)=19 := hRz.1.symm.trans hz
  exact odd_moving_target_nineteen (P t) (P j) t z.defect
    (hw t ht) (hw j hj) ho hm hshape htail (hL t ht)

#print axioms odd_moving_target_nineteen
#print axioms actual_saturated_target
end NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget
