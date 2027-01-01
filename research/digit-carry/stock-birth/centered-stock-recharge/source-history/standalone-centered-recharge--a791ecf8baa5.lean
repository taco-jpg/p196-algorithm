import StandaloneCenteredRechargeGate0
import StandaloneCenteredRechargeGate1
import StandaloneCenteredRechargeGate2
import StandaloneCenteredRechargeGate3
import StandaloneCenteredRechargeGate4
import StandaloneCenteredRechargeGate5
import StandaloneCenteredRechargeGate6
namespace Fusion196.StandaloneCenteredRecharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallCutMacro
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem allGate (t:Nat)(ht:t<139):Gate t ∧ GoodPrefix t:=by
  by_cases h0:t<20
  · exact gateBlock0 t (by omega) h0
  by_cases h1:t<40
  · exact gateBlock1 t (by omega) h1
  by_cases h2:t<60
  · exact gateBlock2 t (by omega) h2
  by_cases h3:t<80
  · exact gateBlock3 t (by omega) h3
  by_cases h4:t<100
  · exact gateBlock4 t (by omega) h4
  by_cases h5:t<120
  · exact gateBlock5 t (by omega) h5
  exact gateBlock6 t (by omega) ht
theorem clocked_steps (t n:Nat)(ht:t<139):
    CompleteStep (row t n) (row (t+1) n):=
  step_of_valid _ _ _ _ (allGate t ht).1
theorem high139:GoodPrefix 139:=by decide +kernel
theorem all_high (t n:Nat)(ht:t≤139):∃x∈(row t n).pairs,9<x∧x≠11:=by
  apply prefix_high
  by_cases he:t=139
  · rw [he];exact high139
  exact (allGate t (by omega)).2

theorem high_safe (z:Nat)(w:Word)(h:Realizes z w)
    (hh:∃x∈w.pairs,9<x∧x≠11):¬Lychrel196.Palindrome (Lychrel196.step z):=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  obtain ⟨x,hx,hxH,hx11⟩:=hh
  have hP:=congrArg Word.pairs hfold
  rw [←hP] at hx
  change x∈List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val) at hx
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
  have hLi:i.val<L:=by have e:=i.isLt;omega
  intro hp
  rw [←hcan.2.2.2] at hp
  rcases (step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1).mp hp with hlo|hex
  · have e:=hlo i.val hLi;omega
  · have e:=hex.2 i.val hLi;omega

theorem initial_odd (n:Nat):∃x∈(row 0 n).pairs,x%2=1:=by
  refine ⟨7,?_,by decide⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 7∈segment (phase 0) 0 60))

theorem numeric (n:Nat):∃z,0<z ∧ ¬Lychrel196.Palindrome z ∧
    (∀t,t≤139→Realizes (Lychrel196.orbit z t) (row t n)) ∧
    (∀t,t≤139→¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit z t))) :=by
  obtain ⟨z,hz,hR⟩:=complete_numeric_realization (clocked_steps 0 n (by decide))
  have hreal:∀t,t≤139→Realizes (Lychrel196.orbit z t) (row t n):=by
    intro t ht
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (clocked_steps t n (by omega)) _ (ih (by omega))
  refine ⟨z,hz,real_odd_not_palindrome _ _ hR (initial_odd n),hreal,?_⟩
  intro t ht
  exact high_safe _ _ (hreal t ht) (all_high t n ht)

#print axioms clocked_steps
#print axioms all_high
#print axioms numeric
end Fusion196.StandaloneCenteredRecharge
