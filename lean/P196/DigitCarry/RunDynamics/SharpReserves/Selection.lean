import P196.DigitCarry.RunDynamics.SharpReserves.Paired

/-! Disjoint chronological pairs, with exact left/right losses. The clock
in the ordinary theorem is the original computed terminal carry. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory

/-- A tiling of the first `t` steps by single steps and eligible `00`
pairs. Its indices record left loss, right loss, and number of pairs. -/
inductive Selection (clock label : Nat→Nat) : Nat→Nat→Nat→Nat→Prop where
  | nil : Selection clock label 0 0 0 0
  | single {t l r m : Nat} (prev : Selection clock label t l r m) :
      Selection clock label (t+1) (l+1) (r+1-clock t) m
  | pair {t l r m : Nat} (prev : Selection clock label t l r m)
      (first : clock t=0) (second : clock (t+1)=0) (phase : Eligible (label t)) :
      Selection clock label (t+2) (l+1) (r+1) (m+1)

theorem selection_accounting (clock label : Nat→Nat) (t l r m : Nat)
    (h : Selection clock label t l r m) (hb : ∀i,clock i≤1) :
    t=l+m ∧ t=r+m+sumN clock t := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @single t l r m hp ih =>
    have hc:=hb t
    change t+1=l+1+m ∧ t+1=(r+1-clock t)+m+(sumN clock t+clock t)
    omega
  | @pair t l r m hp h0 h1 he ih =>
    change t+2=l+1+(m+1) ∧ t+2=r+1+(m+1)+(sumN clock t+clock t+clock (t+1))
    rw [h0,h1]
    omega

theorem selection_pair_bound (clock label : Nat→Nat) (t l r m : Nat)
    (h : Selection clock label t l r m) : m≤l ∧ m≤r+sumN clock t := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,by simp [sumN]⟩
  | @single t l r m hp ih =>
    simp only [sumN]
    omega
  | @pair t l r m hp h0 h1 he ih =>
    simp only [sumN,h0,h1,Nat.add_zero]
    omega

theorem selection_source_formula (clock label : Nat→Nat) (t l r m : Nat)
    (h : Selection clock label t l r m) (hb : ∀i,clock i≤1) :
    l=t-m ∧ r=t-sumN clock t-m ∧
      l+r=t+(t-sumN clock t)-2*m := by
  have hh:=selection_accounting clock label t l r m h hb
  omega

theorem phase_two (t s : Nat) (hs : s≤18) (hn : s≠9) :
    P196.Agent3.iterPhase (t+2) s=F (F (P196.Agent3.iterPhase t s)) := by
  have h0:=iterPhase_regular t s hs hn
  have h1:=iterPhase_regular (t+1) s hs hn
  rw [show t+2=(t+1)+1 by omega,iterPhase_succ_right,phase_eq_F _ h1.2,
    iterPhase_succ_right,phase_eq_F _ h0.2]

/-- Exact source equation (11), in half-open coordinates. A positive final
core supplies all intermediate size guards, including length three at a pair. -/
theorem selected_core (q : Nat→Nat) (L a b s t l r m : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9)
    (hsel : Selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s) t l r m)
    (hsize : a+l+r<b) :
    Band (iterPairs q L t).2 (a+l) (b-r) (P196.Agent3.iterPhase t s) := by
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  induction hsel with
  | nil => simpa only [iterPairs,P196.Agent3.iterPhase,Nat.add_zero,Nat.sub_zero] using hr
  | @single t l r m hp ih =>
    have hc:=clock_bit q L t ha
    have hw:=iter_width q L t ha
    have hph:=iterPhase_regular t s hs hn
    have hh:=protected_step (iterPairs q L t).2 (iterPairs q L t).1
      (a+l) (b-r) (P196.Agent3.iterPhase t s) (iterPairs_admissible q L t ha)
      (by omega) (by omega) (ih (by omega)) hph.2
    change Band (nextColumns (iterPairs q L t).2 (iterPairs q L t).1)
      (a+l+1) (b-r-1+clockAt q L t) (F (P196.Agent3.iterPhase t s)) at hh
    change Band (nextColumns (iterPairs q L t).2 (iterPairs q L t).1)
      (a+(l+1)) (b-(r+1-clockAt q L t)) (P196.Agent3.iterPhase (t+1) s)
    rw [iterPhase_succ_right,phase_eq_F _ hph.2]
    simpa only [show a+l+1=a+(l+1) by omega,
      show b-r-1+clockAt q L t=b-(r+1-clockAt q L t) by omega] using hh
  | @pair t l r m hp h0 h1 he ih =>
    have hw:=iter_width q L t ha
    have hz0 : carry (iterPairs q L t).2 (iterPairs q L t).1=0 := h0
    have hz1 : carry (nextColumns (iterPairs q L t).2 (iterPairs q L t).1)
        (iterPairs q L t).1=0 := by
      simpa only [clockAt,iterPairs,nextWidth,hz0,if_true] using h1
    have hh:=paired_step (iterPairs q L t).2 (iterPairs q L t).1
      (a+l) (b-r) (P196.Agent3.iterPhase t s) (iterPairs_admissible q L t ha)
      (by omega) (by omega) (ih (by omega)) he hz0 hz1
    have hrow : (iterPairs q L (t+2)).2=
        nextColumns (nextColumns (iterPairs q L t).2 (iterPairs q L t).1)
          (iterPairs q L t).1 := by
      change nextColumns (nextColumns (iterPairs q L t).2 (iterPairs q L t).1)
        (nextWidth (iterPairs q L t).2 (iterPairs q L t).1)=_
      simp only [nextWidth,hz0,if_true]
    rw [hrow,phase_two t s hs hn]
    simpa only [show a+l+1=a+(l+1) by omega,show b-r-1=b-(r+1) by omega] using hh

theorem selected_core_length (q : Nat→Nat) (L a b s t l r m : Nat)
    (ha : Admissible L q)
    (hsel : Selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s) t l r m)
    (hsize : a+l+r≤b) :
    (b-r)-(a+l)=(b-a)+2*m-t-(t-overflows q L t) := by
  have hh:=selection_accounting _ _ t l r m hsel (fun j=>clock_bit q L j ha)
  change t=l+m ∧ t=r+m+overflows q L t at hh
  omega

end PaperSharpReserves
