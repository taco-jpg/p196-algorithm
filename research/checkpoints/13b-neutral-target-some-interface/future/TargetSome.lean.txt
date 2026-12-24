import P196.NeutralNineBoundaryClock.PredecessorTrace.Main
import P196.NeutralNineOddAbsorption.Route

/-! The complete target-Some prefix shares the SAME physical source cut
with the existing odd neutral inverse Route. The target prefix E comes
from its supplied realized predecessor state. No suffix port is chosen
independently, and no route grammar or normalization is reproved.

TargetEighteen is the E=[] / run18 specialization. Researcher12's
SaturatedTarget retains its separate run19 / predecessor-None scope. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.TargetSome

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
open NeutralNineBoundaryClock.PredecessorTrace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Exact reuse of the accepted original full odd-window normalization. -/
private theorem odd_aligned_output :
    ∀ (P P' : List Nat) (t : Nat), t%2=1 →
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      NeutralRunInverse.aligned P (tableFrame (t%76)).lowIn (1-leftCarry P t)++
        List.replicate 3 9=targetWord t P' := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineOddAbsorption.Route
      `NeutralNineOddAbsorption.odd_aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem take_prefix (A B : List Nat) :
    (A++B).take A.length=A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
      change a::(A++B).take A.length=a::A
      rw [ih]

/-- The SAME source split returned by the accepted suffix theorem also
normalizes to the complete cropped-head/target-prefix pair. The target
prefix E is an input, not a replacement existential witness. The r=1
case retains the empty suffix Route. The r=0 case is not asserted. -/
theorem odd_moving_target_some (P P' E : List Nat) (t w x r : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (ho : t%2=1) (hm : move t=1) (hr : 1≤r)
    (hshape : P'=E++[w,x]++List.replicate r 9)
    (htail : tailNines P'=r)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9])) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry P t
    ∃ A B, P=A++B ∧ B.length=r-1 ∧ A.length=E.length+3 ∧
      NeutralRunInverse.Route
        (state (exitCarry A l) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      NeutralRunInverse.aligned A l (exitCarry B.reverse (1-c))=
        (tableFrame (t%76)).targetLeft++E++[w,x] := by
  dsimp only
  obtain ⟨A,B,hP,hB,hroute⟩ :=
    NeutralNineOddAbsorption.odd_target_suffix_route P P' t hw hw' ho h
  have hBlen : B.length=r-1 := by simpa only [htail,hm] using hB
  have hAlen : A.length=E.length+3 := by
    have hs := congrArg List.length hP
    have ht := congrArg List.length hshape
    simp only [hw,List.length_append] at hs
    simp only [hw',List.length_append,List.length_cons,List.length_nil,
      List.length_replicate] at ht
    omega
  let f := tableFrame (t%76)
  let l := f.lowIn
  let c := leftCarry P t
  let k := exitCarry B.reverse (1-c)
  have hAL : (NeutralRunInverse.aligned A l k).length=A.length := by
    simp [NeutralRunInverse.aligned,digits_length]
  have hraw : NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9=
      targetWord t P' := odd_aligned_output P P' t ho h
  have hsource :
      (NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9).take A.length=
        NeutralRunInverse.aligned A l k := by
    rw [hP,aligned_append]
    change ((NeutralRunInverse.aligned A l k++
      NeutralRunInverse.aligned B (exitCarry A l) (1-c))++
        List.replicate 3 9).take A.length=NeutralRunInverse.aligned A l k
    rw [List.append_assoc]
    simpa only [hAL] using take_prefix (NeutralRunInverse.aligned A l k)
      (NeutralRunInverse.aligned B (exitCarry A l) (1-c)++List.replicate 3 9)
  have hL : f.targetLeft.length=1 := (table_facts t).2.2.1.trans hm
  have hTL : (f.targetLeft++E++[w,x]).length=A.length := by
    simp only [List.length_append,List.length_cons,List.length_nil,hL]
    omega
  have hwhole : targetWord t P'=(f.targetLeft++E++[w,x])++
      (List.replicate r 9++List.replicate (3-move t) 9) := by
    rw [target_as_nines]
    change (f.targetLeft++P'++List.replicate (3-move t) 9)=_
    rw [hshape]
    simp only [List.append_assoc]
  have htarget : (targetWord t P').take A.length=f.targetLeft++E++[w,x] := by
    rw [hwhole]
    simpa only [hTL] using take_prefix (f.targetLeft++E++[w,x])
      (List.replicate r 9++List.replicate (3-move t) 9)
  refine ⟨A,B,hP,hBlen,hAlen,hroute,?_⟩
  exact hsource.symm.trans
    ((congrArg (fun W : List Nat => W.take A.length) hraw).trans htarget)

/-- Retain the SAME target prefix E, supplied target state z and supplied
predecessor q. Its inlet is the genuine low exit of E at the actual next
frame. The literal edge at227 targets0. No fixed carry schedule, global
odd-carry preservation, or76-row identification is assumed. -/
theorem actual_target_some (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1) (hm : move t=1)
    (z : BoundaryState) (q : PredecessorState) (w : Nat)
    (hRz : RealizesBoundary P ((t+1)%228) z)
    (hRq : RealizesPredecessor (P ((t+1)%228)) ((t+1)%228) z q)
    (hq : q.previous=some w) (hr : 1≤z.run) :
    let l := (tableFrame (t%76)).lowIn
    let c := leftCarry (P t) t
    ∃ E A B,
      P ((t+1)%228)=E++[w,z.defect]++List.replicate z.run 9 ∧
      q.inlet=exitCarry E (tableFrame (((t+1)%228)%76)).lowIn ∧
      P t=A++B ∧ B.length=z.run-1 ∧ A.length=E.length+3 ∧
      NeutralRunInverse.Route
        (state (exitCarry A l) (exitCarry B.reverse (1-c)))
        B (state c (1-c)) ∧
      NeutralRunInverse.aligned A l (exitCarry B.reverse (1-c))=
        (tableFrame (t%76)).targetLeft++E++[w,z.defect] := by
  dsimp only
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  obtain ⟨E,hE,hIn⟩ := realizes_pair (P j) j z q w hRq hq
  have htail : tailNines (P j)=z.run := hRz.1.symm
  obtain ⟨A,B,hP,hB,hA,hroute,hprefix⟩ :=
    odd_moving_target_some (P t) (P j) E t w z.defect z.run
      (hw t ht) (hw j hj) ho hm hr hE htail (hL t ht)
  exact ⟨E,A,B,hE,hIn,hP,hB,hA,hroute,hprefix⟩

#print axioms odd_moving_target_some
#print axioms actual_target_some
end NeutralNineBoundaryClock.PredecessorTrace.TargetSome
