import P196.DigitCarry.RunDynamics.SharpReserves.Controls
import P196.DigitCarry.RunDynamics.SharpReserves.Interfaces

/-! Exact source accounting, with explicit zero-step counts and the
original interval coordinates. No abstract clock is assumed physical. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory

def zeroCount (g : Nat→Nat) : Nat→Nat
  | 0 => 0
  | t+1 => zeroCount g t+(if g t=0 then 1 else 0)

theorem zero_count_balance (g : Nat→Nat) (hb : ∀i,g i≤1) (t : Nat) :
    zeroCount g t+sumN g t=t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hh:=hb t
    simp only [zeroCount,sumN]
    split <;> omega

theorem selected_zero_accounting (g label : Nat→Nat) (t l r m : Nat)
    (h : Selection g label t l r m) (hb : ∀i,g i≤1) :
    m≤r ∧ zeroCount g t=r+m ∧ l+r=t+zeroCount g t-2*m := by
  have hm : m≤r := by
    induction h with
    | nil => exact Nat.le_refl _
    | @single t l r m hp ih => have hh:=hb t; omega
    | @pair t l r m hp h0 h1 he ih => omega
  have ha:=selection_accounting g label t l r m h hb
  have hz:=zero_count_balance g hb t
  omega

theorem actual_zero_count (q : Nat→Nat) (L t : Nat) (ha : Admissible L q) :
    zeroCount (clockAt q L) t=t-overflows q L t := by
  have hh:=zero_count_balance (clockAt q L) (fun i=>clock_bit q L i ha) t
  change zeroCount (clockAt q L) t+overflows q L t=t at hh
  omega

/-- The displayed source interval [A+t-M,B-N0+M], translated from inclusive
to half-open right endpoints. -/
theorem selected_source_interval (q : Nat→Nat) (L a b s t l r m : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9)
    (hsel : Selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s) t l r m)
    (hsize : a+2*t<b+overflows q L t+2*m) :
    Band (iterPairs q L t).2 (a+t-m) (b+overflows q L t+m-t) (P196.Agent3.iterPhase t s) ∧
      0<(b+overflows q L t+m-t)-(a+t-m) ∧
      (((b+overflows q L t+m-t)-(a+t-m):Nat):Int)=
        (b:Int)-(a:Int)-(t:Int)-(zeroCount (clockAt q L) t:Int)+2*(m:Int) := by
  have hh:=selection_accounting _ _ t l r m hsel (fun j=>clock_bit q L j ha)
  change t=l+m ∧ t=r+m+overflows q L t at hh
  have hp : a+l+r<b := by omega
  have hband:=selected_core q L a b s t l r m ha hab hb hr hn hsel hp
  have hl : a+l=a+t-m := by omega
  have hright : b-r=b+overflows q L t+m-t := by omega
  rw [hl,hright] at hband
  have hz:=actual_zero_count q L t ha
  exact ⟨hband,by omega,by omega⟩

theorem fast_unmatched_bound (g : Nat→Nat) (s t : Nat) (hb : ∀i,g i≤1) (hs : FastCycle s) :
    ∃l r m,Selection g (fun j=>P196.Agent3.iterPhase j s) t l r m ∧
      zeroCount g t-2*m≤(t+1)/2 ∧ l+r≤reserveFast t := by
  obtain ⟨l,r,m,hp,hbound⟩:=fast_selection g (fun j=>P196.Agent3.iterPhase j s) hb
    (fun j=>(fast_phase _ (fast_iter s j hs)).2.1) t
  have hh:=selected_zero_accounting _ _ _ _ _ _ hp hb
  have hz:=selection_accounting _ _ _ _ _ _ hp hb
  refine ⟨l,r,m,hp,?_,hbound⟩
  unfold reserveFast at hbound
  omega

theorem six_unmatched_bound (g : Nat→Nat) (s t : Nat) (hb : ∀i,g i≤1) (hs : SixCycle s) :
    ∃l r m,Selection g (fun j=>P196.Agent3.iterPhase j s) t l r m ∧
      zeroCount g t-2*m≤(2*t+2)/3 ∧ l+r≤reserveSix t := by
  have he (j : Nat) : Eligible (P196.Agent3.iterPhase j s) ∨ Eligible (P196.Agent3.iterPhase (j+1) s) := by
    rw [iterPhase_succ_right]
    exact (six_phase _ (six_iter s j hs)).2.1
  obtain ⟨l,r,m,hp,hbound⟩:=six_selection g (fun j=>P196.Agent3.iterPhase j s) hb he t
  have hh:=selected_zero_accounting _ _ _ _ _ _ hp hb
  have hz:=selection_accounting _ _ _ _ _ _ hp hb
  refine ⟨l,r,m,hp,?_,hbound⟩
  unfold reserveSix at hbound
  omega

theorem exact_ceiling_reserves (t : Nat) :
    3*t≤2*reserveFast t ∧ 2*reserveFast t<3*t+2 ∧
      5*t≤3*reserveSix t ∧ 3*reserveSix t<5*t+3 := by
  unfold reserveFast reserveSix
  omega

end PaperSharpReserves
