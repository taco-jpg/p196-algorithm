import P196.DigitCarry.RunDynamics.SharpReserves.Budgets
import P196.DigitCarry.RunDynamics.BandBudgets.Budget

/-! REPORT210 section6. Maximal runs are the established literal finite
intervals, not a supplied decomposition or a chosen splitting of a run. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

def LongRuns (q : Nat→Nat) (L : Nat) : Prop :=
  ∀ s a b,MaximalRun q L s a b→3≤b-a

theorem low_F (c : Nat) (hc : c≤8) : F c=2*c := by
  simp [F,base,kap,show ¬10≤c by omega]

theorem high_F (c : Nat) (hc : 1≤c) (hh : c≤8) : F (18-c)=18-2*c := by
  simp only [F,base,kap,show 10≤18-c by omega,if_true]
  omega

theorem long_run_bulk (q : Nat→Nat) (L s i : Nat) (ha : Admissible L q)
    (hl : LongRuns q L) (hi : i<L) (hq : q i=s) (hn : s≠9) :
    ∃j,j<nextWidth q L ∧ nextColumns q L j=F s := by
  obtain ⟨a,b,hr,hai,hib⟩:=maximal_run_exists q L s i hi hq
  have hlen:=hl s a b hr
  have hb:=hr.2.1
  have hc:=protected_step q L a b s ha hr.1 hr.2.1 hr.2.2.1 hn
  refine ⟨a+1,?_,hc (a+1) (by omega) (by omega)⟩
  unfold nextWidth
  split <;> omega

theorem interface_odd (q : Nat→Nat) (L c j : Nat) (ha : Admissible L q)
    (hc : 1≤c) (hh : c≤8) (hj : 1<j) (hL : j<L)
    (hp : ∀i,i<L→q i=c ∨ q i=18-c)
    (he : q (j-2)=q (j-1)) (hne : q (j-1)≠q j) :
    ∃i,i<nextWidth q L ∧ nextColumns q L i%2=1 := by
  have hn (i : Nat) (hi : i<L) : q i≠9 := by rcases hp i hi with h|h <;> omega
  have h0:=hp (j-1) (by omega)
  have h1:=hp j hL
  by_cases hg : carry q L=0
  · have hv:=reset_whole_no_overflow q L ha hn hg (j-1) (by omega)
    have hl : leftHigh q (j-1)=kap (q (j-1)) := by
      simp only [leftHigh,show j-1≠0 by omega,if_false,show j-1-1=j-2 by omega,he]
    have hr : rightHigh q L (j-1)=kap (q j) := by
      simp only [rightHigh,show j-1+1=j by omega,hL,if_true]
    rw [hl,hr] at hv
    refine ⟨j-1,by simp only [nextWidth,hg,if_true]; omega,?_⟩
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1
    · exact False.elim (hne (h0.trans h1.symm))
    · rw [h0,h1,low_F c hh] at hv
      simp only [kap,show ¬10≤c by omega,show 10≤18-c by omega,if_false,if_true] at hv
      omega
    · rw [h0,h1,high_F c hc hh] at hv
      simp only [kap,show ¬10≤c by omega,show 10≤18-c by omega,if_false,if_true] at hv
      omega
    · exact False.elim (hne (h0.trans h1.symm))
  · have hg1 : carry q L=1 := by
      have hbit:=carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      omega
    have hv:=reset_overflow_interior q L ha hn hg1 j (by omega) hL
    refine ⟨j,by simp only [nextWidth,hg,if_false]; omega,?_⟩
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1
    · exact False.elim (hne (h0.trans h1.symm))
    · rw [h0,h1,(complementary_interface c hc hh).1] at hv
      omega
    · rw [h0,h1,Nat.add_comm,(complementary_interface c hc hh).1] at hv
      omega
    · exact False.elim (hne (h0.trans h1.symm))

/-- Two complementary symbols and genuine maximal runs of length at least
three force two distinct even bulk symbols and a third, odd interface symbol. -/
theorem pure_complementary_not_closed (q : Nat→Nat) (L c : Nat)
    (ha : Admissible L q) (hc : 1≤c) (hh : c≤8)
    (hp : ∀i,i<L→q i=c ∨ q i=18-c)
    (hlow : ∃i,i<L ∧ q i=c) (hhigh : ∃i,i<L ∧ q i=18-c)
    (hl : LongRuns q L) :
    ∃i j k,i<nextWidth q L ∧ j<nextWidth q L ∧ k<nextWidth q L ∧
      nextColumns q L i=2*c ∧ nextColumns q L j=18-2*c ∧
      nextColumns q L k%2=1 ∧
      nextColumns q L i≠nextColumns q L j ∧
      nextColumns q L i≠nextColumns q L k ∧ nextColumns q L j≠nextColumns q L k := by
  obtain ⟨il,hil,hql⟩:=hlow
  obtain ⟨ih,hih,hqh⟩:=hhigh
  obtain ⟨i,hi,hqi⟩:=long_run_bulk q L c il ha hl hil hql (by omega)
  obtain ⟨j,hj,hqj⟩:=long_run_bulk q L (18-c) ih ha hl hih hqh (by omega)
  rw [low_F c hh] at hqi
  rw [high_F c hc hh] at hqj
  obtain ⟨a,b,hr,ha0,hb0⟩:=maximal_run_exists q L (q 0) 0 ha.1 rfl
  have haz : a=0 := by omega
  subst a
  have hbL : b<L := by
    apply Classical.byContradiction
    intro hb
    have hb' : b=L := by have:=hr.2.1; omega
    have he0:=hr.2.2.1 il (by omega) (by omega)
    have he1:=hr.2.2.1 ih (by omega) (by omega)
    omega
  have hlen:=hl (q 0) 0 b hr
  have hlast:=hr.2.2.1 (b-1) (by omega) (by omega)
  have hprev:=hr.2.2.1 (b-2) (by omega) (by omega)
  have hne : q (b-1)≠q b := by
    rw [hlast]
    exact Ne.symm (hr.2.2.2.2.resolve_left (by omega))
  obtain ⟨k,hk,hodd⟩:=interface_odd q L c b ha hc hh (by omega) hbL hp
    (hprev.trans hlast.symm) hne
  exact ⟨i,j,k,hi,hj,hk,hqi,hqj,hodd,by omega,by omega,by omega⟩

/-- Exact componentwise bulk evolution without overflow is possible only
for the wholly low word. Both implications retain the physical endpoints. -/
theorem componentwise_iff_low (q : Nat→Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀i,i<L→q i≠9) (hg : carry q L=0) :
    (∀i,i<L→nextColumns q L i=F (q i)) ↔ ∀i,i<L→q i≤8 := by
  constructor
  · intro he
    have hk (i : Nat) : i<L→kap (q i)=0 := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        have hv:=reset_whole_no_overflow q L ha hn hg i hi
        rw [he i hi] at hv
        have hl : leftHigh q i=0 := by
          by_cases hz : i=0
          · simp [leftHigh,hz]
          · simp only [leftHigh,hz,if_false]
            exact ih (i-1) (by omega) (by omega)
        have hr : rightHigh q L i≤1 := by
          unfold rightHigh
          split
          · exact kap_bit _
          · omega
        rw [hl] at hv
        omega
    intro i hi
    have hx:=hk i hi
    have hne:=hn i hi
    unfold kap at hx
    split at hx <;> omega
  · intro he i hi
    have hl : leftHigh q i=0 := by
      unfold leftHigh
      split
      · rfl
      · have hh:=he (i-1) (by omega)
        simp [kap,show ¬10≤q (i-1) by omega]
    have hr : rightHigh q L i=0 := by
      unfold rightHigh
      split
      · have hh:=he (i+1) (by omega)
        simp [kap,show ¬10≤q (i+1) by omega]
      · rfl
    have hk : kap (q i)=0 := by have hh:=he i hi; simp [kap,show ¬10≤q i by omega]
    have hv:=reset_whole_no_overflow q L ha hn hg i hi
    rw [hl,hr,hk] at hv
    omega

end PaperSharpReserves
