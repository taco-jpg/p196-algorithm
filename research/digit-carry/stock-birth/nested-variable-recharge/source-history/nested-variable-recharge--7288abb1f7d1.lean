import NestedMultiwallBirth
import NestedOuterHead
import NestedInnerEntry
import ClockedVariableRecharge
namespace Fusion196.NestedVariableRecharge
open Agent107.FoldedTransducer Fusion196.NestedZeroGluing Fusion196.ClockedMultiwallRecharge
open Fusion196.NestedOuterHead Fusion196.NestedInnerEntry
open Fusion196.MultiwallTimerData (seed)
open Fusion196.MultiwallRecharge (P0 W0 Wr Wc A139 M139 S139)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def prefixCalendar:List Nat:=[0,0,0,1,0,0,0]
def gs (K:Nat):List Nat:=prefixCalendar++calendar g 0 (24*K+187)
theorem cal_len (f:Nat→Nat)(t n:Nat):(calendar f t n).length=n:=by
  induction n generalizing t with
  |zero=>rfl
  |succ n ih=>simp only [calendar,List.length_cons,ih]
theorem gs_len (K:Nat):(gs K).length=24*K+194:=by
  unfold gs
  rw [List.length_append,cal_len]
  change 7+(24*K+187)=24*K+194
  omega
theorem head_repeat (k u v:Nat):HeadPath (calendar g 0 (24*k))
    (H 0 u (v+6*k)) (H 0 (u+6*k) v):=by
  induction k generalizing u with
  |zero=>simp only [Nat.mul_zero,Nat.add_zero,calendar];exact HeadPath.nil _
  |succ k ih=>
    have h1:=lap u (v+6*k+6)
    rw [lap_reset] at h1
    change HeadPath (calendar g 0 24) _ _ at h1
    have h2:=ih (u+6)
    have h:=head_append h1 h2
    rw [←cal24_prepend,show v+6*k+6=v+6*(k+1) by omega,
      show u+6+6*k=u+6*(k+1) by omega] at h
    exact h
theorem head_tail (K u:Nat):HeadPath (calendar g 0 (24*K+187))
    (H 0 u (6*(K+7))) (H 19 (u+6*(K+7)) 0):=by
  have h1:=head_repeat (K+7) u 0
  simp only [Nat.zero_add] at h1
  have h2:=lastpart (u+6*(K+7)) 0
  change HeadPath (calendar g 0 19) _ _ at h2
  have h:=head_append h1 h2
  rw [←cal24_add,show 24*(K+7)+19=24*K+187 by omega] at h
  exact h
theorem outer_path (K u:Nat):HeadPath (gs K)
    (H 5 (u+6) (6*(K+7)+3)) (H 19 (u+9+6*(K+7)) 0):=by
  have h1:=entry (u+6) (6*(K+7)+3)
  rw [entry_reset] at h1
  have h2:=head_tail K (u+9)
  exact head_append h1 h2
theorem entry_seed (a b d e:Nat):
    row 7 a b d e=seed (a+25) (b+39) (d+27) (e+22):=by
  rw [shape7]
  unfold seed
  rw [←show cap7_0++[9,9]=P0 by decide +kernel,
    show cap7_1=Fusion196.MultiwallRecharge.W0 by decide +kernel, show cap7_2=Wr by decide +kernel,
    show cap7_3=Wc by decide +kernel,show cap7_4=[] by decide +kernel]
  simp only [List.append_nil]
  rw [←show List.replicate 2 9++List.replicate (a+25) 9=List.replicate (a+27) 9 by
    rw [List.replicate_append_replicate];congr 1;omega]
  simp only [List.append_assoc]
  rfl
theorem inner_path (k a d:Nat):SafeClockPath (gs (k+5))
    (row 0 a (6*k+4) d (3*k))
    ⟨A139++List.replicate (a+6*(k+5)+58) 18++
      M139++List.replicate (d+6*(k+5)+62) 0++S139,some 2⟩:=by
  have h1:=path a (6*k+4) d (3*k)
  rw [entry_seed] at h1
  have h2:=Fusion196.ClockedVariableRecharge.variable_path (k+5) (a+10) (d+12)
  rw [show 15+(a+10)=a+25 by omega,show 6*(k+5)+13=6*k+4+39 by omega,
    show 15+(d+12)=d+27 by omega,show 3*(k+5)+7=3*k+22 by omega,
    show a+10+6*(k+5)+48=a+6*(k+5)+58 by omega,
    show d+12+6*(k+5)+50=d+6*(k+5)+62 by omega] at h2
  exact safe_append h1 h2
def C:List Nat:=Fusion196.NestedMultiwallBirth.C9_2
theorem C_bound:∀x∈C,x≤18:=by
  have h:List.all C (fun x=>decide (x≤18))=true:=by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)
theorem source_shape (k u r w a d:Nat):
    Fusion196.NestedMultiwallBirth.row 9 u (6*(k+5)+35+r+(gs (k+5)).length)
      (w+(gs (k+5)).length) a (6*k+4) d (3*k)
    =joinWord (H 5 (u+6) (6*((k+5)+7)+3)) C (r+(gs (k+5)).length)
      (w+23+(gs (k+5)).length+1) (row 0 a (6*k+4) d (3*k)):=by
  rw [Fusion196.NestedMultiwallBirth.shape9,shape5,Fusion196.NestedInnerEntry.shape0]
  unfold joinWord C
  rw [show A5=Fusion196.NestedMultiwallBirth.C9_0 by decide +kernel,
    show W5=Fusion196.NestedMultiwallBirth.C9_1 by decide +kernel,
    show cap0_0=Fusion196.NestedMultiwallBirth.C9_3 by decide +kernel,
    show cap0_1=Fusion196.NestedMultiwallBirth.C9_4 by decide +kernel,
    show cap0_2=Fusion196.NestedMultiwallBirth.C9_5 by decide +kernel,
    show cap0_3=Fusion196.NestedMultiwallBirth.C9_6 by decide +kernel,
    show cap0_4=[] by decide +kernel,
    show Fusion196.NestedMultiwallBirth.C9_7=[] by decide +kernel]
  simp only [List.append_assoc,List.append_nil,Fusion196.NestedOuterHead.repJoin,List.replicate_append_replicate]
  rw [show 6*(k+5)+35+r+(gs (k+5)).length+19=6*(k+5+7)+3+9+(r+(gs (k+5)).length) by omega,
      show w+(gs (k+5)).length+24=w+23+(gs (k+5)).length+1 by omega]
theorem nested_recharge (k u r w a d:Nat):
    ∃D,(∀x∈D,x≤18)∧
    SafeClockPath (gs (k+5))
      (Fusion196.NestedMultiwallBirth.row 9 u (6*(k+5)+35+r+(gs (k+5)).length)
        (w+(gs (k+5)).length) a (6*k+4) d (3*k))
      (joinWord (H 19 (u+9+6*((k+5)+7)) 0) D r (w+24)
        ⟨A139++List.replicate (a+6*(k+5)+58) 18++
          M139++List.replicate (d+6*(k+5)+62) 0++S139,some 2⟩):=by
  obtain ⟨D,hD,h⟩:=nested_path (outer_path (k+5) u) (inner_path k a d) C C_bound r (w+23)
  rw [←source_shape] at h
  exact ⟨D,hD,h⟩
theorem birth_path (u v w a b d e:Nat):SafeClockPath [1,0,0,0,1,0,0,0,1]
    (Fusion196.NestedMultiwallBirth.row 0 u v w a b d e)
    (Fusion196.NestedMultiwallBirth.row 9 u v w a b d e):=by
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high0 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid0)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high1 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid1)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high2 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid2)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high3 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid3)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high4 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid4)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high5 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid5)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high6 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid6)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high7 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid7)
  apply SafeClockPath.cons (by decide) (Fusion196.NestedMultiwallBirth.high8 u v w a b d e)
    (block_clock_of_valid _ _ _ _ Fusion196.NestedMultiwallBirth.valid8)
  exact SafeClockPath.nil _ (Fusion196.NestedMultiwallBirth.high9 u v w a b d e)
theorem complete_nested_recharge (k u r w a d:Nat):
    ∃D,(∀x∈D,x≤18)∧
    SafeClockPath ([1,0,0,0,1,0,0,0,1]++gs (k+5))
      (Fusion196.NestedMultiwallBirth.row 0 u (6*(k+5)+35+r+(gs (k+5)).length)
        (w+(gs (k+5)).length) a (6*k+4) d (3*k))
      (joinWord (H 19 (u+9+6*((k+5)+7)) 0) D r (w+24)
        ⟨A139++List.replicate (a+6*(k+5)+58) 18++
          M139++List.replicate (d+6*(k+5)+62) 0++S139,some 2⟩):=by
  obtain ⟨D,hD,h⟩:=nested_recharge k u r w a d
  exact ⟨D,hD,safe_append (birth_path _ _ _ _ _ _ _) h⟩
theorem total_clocks (k:Nat):([1,0,0,0,1,0,0,0,1]++gs (k+5)).length=24*(k+5)+203:=by
  rw [List.length_append,gs_len]
  change 9+(24*(k+5)+194)=24*(k+5)+203
  omega
#print axioms complete_nested_recharge
#print axioms total_clocks
#print axioms nested_recharge
end Fusion196.NestedVariableRecharge
