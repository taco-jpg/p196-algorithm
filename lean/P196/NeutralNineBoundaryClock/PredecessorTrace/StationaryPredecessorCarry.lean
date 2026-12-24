import P196.NeutralNineBoundaryClock.PredecessorTrace.CroppedHeadParity

/-! The actual preceding-even consequence of the checked cropped-head
carry pin. The original low inlet and target head remain inside
croppedHeadCarry; no fixed carry schedule or odd carry-preservation
premise is introduced. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A stationary even source with nineteen trailing nines must have the
complement of the next moving-odd cropped-head carry. Only these two
source widths are used. The odd edge is the actual cap edge, including
227-to0 when the even source is226; no period76 identification of cap
words, target-run assumption or prescribed carry sequence is used. -/
theorem left20_stationary_even_tail_nineteen_carry (P : Nat → List Nat)
    (hL : LeftCaps228 P) (t : Nat) (ht : t<228)
    (hw : (P t).length=20) (hwNext : (P (t+1)).length=20)
    (he : t%2=0) (hm : move t=0) (hmNext : move (t+1)=1)
    (hr : tailNines (P t)=19) :
    leftCarry (P t) t=1-croppedHeadCarry (t+1) := by
  have hnext : t+1<228 := by omega
  have hmod : (t+1)%228=t+1 := Nat.mod_eq_of_lt hnext
  have hfirst : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P (t+1)++[9,9]) := by
    simpa only [hmod] using hL t ht
  have hbNext : bounded (P (t+1)++[9,9]) := (hL (t+1) hnext).1
  have hc : leftCarry (P t) t≤1 :=
    exit_bound (P t++[9,9]) _ (low_in_bound t) hfirst.1
  rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hp⟩
  · have hlen := congrArg List.length hall
    simp only [hw,hr,List.length_replicate] at hlen
    omega
  · have hp19 : P t=A++[x]++List.replicate 19 9 := by
      simpa only [hr] using hp
    obtain ⟨A',hword,hrun,hflip⟩ :=
      even_defect_transport (P t) (P (t+1)) A x 19 t
        hw hwNext hp19 hx he hfirst hbNext
    have hrunNext : tailNines (P (t+1))=18 := by omega
    have hodd : (t+1)%2=1 := by omega
    have hpin := left20_moving_odd_tail_eighteen_carry P hL (t+1)
      hnext hwNext hodd hmNext hrunNext
    rw [hpin] at hflip
    omega

#print axioms left20_stationary_even_tail_nineteen_carry
end NeutralNineBoundaryClock.PredecessorTrace
