import NestedZeroGluing
import MultiwallRechargeEndpoints
namespace Fusion196.ClockedMultiwallRecharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.NestedZeroGluing
open Fusion196.MultiwallRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def g (t:Nat):Nat:=if t%4=0 then 1 else 0
theorem g_bound (t:Nat):g t≤1:=by unfold g;split <;> omega
theorem g_shift4 (t k:Nat):g (t+4*k)=g t:=by
  unfold g
  rw [show (t+4*k)%4=t%4 by omega]
theorem cal_shift4 (t k n:Nat):calendar g (t+4*k) n=calendar g t n:=by
  induction n generalizing t with
  |zero=>rfl
  |succ n ih=>
    rw [calendar,calendar,g_shift4,show t+4*k+1=t+1+4*k by omega,ih]
theorem cal_zero_add (k n:Nat):calendar g (4*k) n=calendar g 0 n:=by
  simpa only [Nat.zero_add] using cal_shift4 0 k n
theorem cal24_add (k n:Nat):calendar g 0 (24*k+n)=calendar g 0 (24*k)++calendar g 0 n:=by
  rw [calendar_add]
  rw [show 0+24*k=4*(6*k) by omega,cal_zero_add]
theorem cal24_prepend (k:Nat):calendar g 0 (24*(k+1))=calendar g 0 24++calendar g 0 (24*k):=by
  rw [show 24*(k+1)=24+24*k by omega,calendar_add]
  have h:=cal_zero_add 6 (24*k)
  exact congrArg (fun xs=>calendar g 0 24++xs) h
theorem phase_clock : ∀t:Fin 139,(phase t.val).g=g t.val:=by decide +kernel
theorem clock (t u v:Nat)(ht:t<139):ClockStep (g t) (Fusion196.MultiwallRecharge.row t u v) (Fusion196.MultiwallRecharge.row (t+1) u v):=by
  rw [←phase_clock ⟨t,ht⟩]
  obtain ⟨_,hP,hX,hXe,hM,hY,hYe,hT,hEnd,hTail,hC⟩:=finite_valid ⟨t,ht⟩
  have P:=check_sound _ _ _ _ _ hP
  have M:=check_sound _ _ _ _ _ hM
  have T:=check_sound _ _ _ _ _ hT
  have X:=repeat_column _ _ _ u hX hXe
  have Y:=repeat_column _ _ _ v hY hYe
  refine ⟨st t (raw t).length,
    pre (t+1)++List.replicate u (x (t+1))++mid (t+1)++List.replicate v (y (t+1))++ordTail t,
    ?_,hEnd,?_,hC⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk P X) M) Y) T
  · change (pre (t+1)++List.replicate u (x (t+1))++mid (t+1)++List.replicate v (y (t+1))++ordTail t)++
      (terminalExtra (st t (raw t).length) (phase t).center).toList=(Fusion196.MultiwallRecharge.row (t+1) u v).pairs
    simp only [List.append_assoc,hTail,Fusion196.MultiwallRecharge.row]
theorem recharge (u v:Nat):SafeClockPath (calendar g 0 139) (Fusion196.MultiwallRecharge.row 0 u v) (Fusion196.MultiwallRecharge.row 139 u v):=by
  exact safe_of_rows g (fun t=>Fusion196.MultiwallRecharge.row t u v) 0 139
    (fun t _ ht=>clock t u v (by omega))
    (fun t _ ht=>safe_row t u v (by omega))
    (fun t _ _=>g_bound t)
#print axioms phase_clock
#print axioms recharge
end Fusion196.ClockedMultiwallRecharge
