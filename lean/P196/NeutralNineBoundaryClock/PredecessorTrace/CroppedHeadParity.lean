import P196.NeutralNineBoundaryClock.PredecessorTrace.Leaving

/-! A carry pin from the actual cropped head. This is a necessary
condition for arbitrary actual neutral LEFT carries, with no prescribed
carry schedule and no odd same-carry hypothesis. It reuses the exact
physical crop equation and the accepted actual source-carry lemma. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem source_defect_carry :
    ∀ (P A : List Nat) (x r t : Nat),
      P=A++[x]++List.replicate r 9 → bounded (P++[9,9]) →
      let a := exitCarry A (tableFrame (t%76)).lowIn
      x≤18 ∧ a≤1 ∧ leftCarry P t=(x+a)/10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.Even
      `NeutralNineBoundaryClock.carry_at_defect
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem reverse_defect_inlet (x a c : Nat)
    (hx : x≤18) (ha : a≤1) (hc : c≤1) (hn : x≠9)
    (hcarry : (x+a)/10=c) : (x+(1-c))/10=c := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hcases with rfl | rfl <;> omega

private theorem doubled_head_parity (w l c : Nat) :
    ((w+l)%10+(w+c)%10)%2=(l+c)%2 := by
  omega

/-- The original target-left coefficient and original low inlet determine
the carry whenever the last defect has exactly one preceding cell. -/
def croppedHeadCarry (t : Nat) : Nat :=
  ((tableFrame (t%76)).targetLeft.headD 0+
    (tableFrame (t%76)).lowIn)%2

theorem odd_pair_crop_carry (P P' : List Nat) (w x r t : Nat)
    (hp : P=[w,x]++List.replicate r 9) (hn : x≠9)
    (ho : t%2=1) (hm : move t=1)
    (h : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9])) :
    leftCarry P t=croppedHeadCarry t := by
  have hsrc : P=[w]++[x]++List.replicate r 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  have hs := source_defect_carry P [w] x r t hsrc h.1
  dsimp only at hs
  have hc : leftCarry P t≤1 :=
    exit_bound (P++[9,9]) _ (low_in_bound t) h.1
  have hk := reverse_defect_inlet x
    (exitCarry [w] (tableFrame (t%76)).lowIn) (leftCarry P t)
    hs.1 hs.2.1 hc hn hs.2.2.symm
  have hv := odd_leading_pair_crop P P' w x r t hp ho hm h
  rw [hk] at hv
  have hpar := congrArg (fun n : Nat => n%2) hv
  change ((w+(tableFrame (t%76)).lowIn)%10+(w+leftCarry P t)%10)%2 =
    ((tableFrame (t%76)).targetLeft.headD 0)%2 at hpar
  rw [doubled_head_parity] at hpar
  have hl := low_in_bound t
  unfold croppedHeadCarry
  omega

/-- A direct necessary constraint on the actual cap. Only the source
width20 and exact source run18 are used. The target is the actual
P((t+1)%228), including P0 at phase227. No fixed carry sequence, target
width, target run, shared mass root or abstract trace is assumed. -/
theorem left20_moving_odd_tail_eighteen_carry (P : Nat → List Nat)
    (hL : LeftCaps228 P) (t : Nat) (ht : t<228)
    (hw : (P t).length=20) (ho : t%2=1) (hm : move t=1)
    (hr : tailNines (P t)=18) :
    leftCarry (P t) t=croppedHeadCarry t := by
  rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hp⟩
  · have hlen := congrArg List.length hall
    simp only [hw,hr,List.length_replicate] at hlen
    omega
  · have hlen := congrArg List.length hp
    simp only [hw,hr,List.length_append,List.length_cons,
      List.length_nil,List.length_replicate] at hlen
    have hA : A.length=1 := by omega
    obtain ⟨w,hAw⟩ := List.length_eq_one_iff.mp hA
    have hsource : P t=[w,x]++List.replicate 18 9 := by
      simpa only [hAw,hr,List.append_assoc,List.cons_append,
        List.nil_append] using hp
    exact odd_pair_crop_carry (P t) (P ((t+1)%228)) w x 18 t
      hsource hx ho hm (hL t ht)

#print axioms odd_pair_crop_carry
#print axioms left20_moving_odd_tail_eighteen_carry
end NeutralNineBoundaryClock.PredecessorTrace
