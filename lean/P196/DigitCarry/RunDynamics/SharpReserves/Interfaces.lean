import P196.DigitCarry.RunDynamics.SharpReserves.Closure

/-! The four literal interface values in REPORT210 section6. The
nonoverflow cases retain both boundary columns; overflow retains the bond. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

def interfaceValue (c s : Nat) : Nat := if s=c then 2*c+1 else 17-2*c

private theorem local_preceding_carry (q : Nat→Nat) (L i : Nat) (ha : Admissible L q)
    (hi : 0<i) (hj : i≤L) (hn : q (i-1)≠9) : carry q i=kap (q (i-1)) := by
  have hh:=carry_reset q L (q (i-1)) (i-1) ha (by omega) rfl hn
  simpa only [show i-1+1=i by omega] using hh

private theorem local_reflected_after (q : Nat→Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hn : q i≠9) : carry q (L-i)=kap (q i) := by
  have hh:=carry_reset q L (q i) (L-1-i) ha (by omega)
    (ha.2.2.2.1 i hi).symm hn
  simpa only [show L-1-i+1=L-i by omega] using hh

private theorem local_reflected_carry (q : Nat→Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i+1<L) (hn : q (i+1)≠9) : carry q (L-1-i)=kap (q (i+1)) := by
  simpa only [show L-(i+1)=L-1-i by omega] using local_reflected_after q L (i+1) ha hi hn

theorem complementary_interface_no_overflow (q : Nat→Nat) (L c j : Nat)
    (ha : Admissible L q) (hc : 1≤c) (hh : c≤8) (hj : 1<j) (hL : j+1<L)
    (hg : carry q L=0)
    (hl : q (j-1)=c ∨ q (j-1)=18-c) (hr : q j=c ∨ q j=18-c)
    (hd : q (j-1)≠q j) (hll : q (j-2)=q (j-1)) (hrr : q (j+1)=q j) :
    nextColumns q L (j-1)=interfaceValue c (q (j-1)) ∧
      nextColumns q L j=interfaceValue c (q j) := by
  have hnl : q (j-1)≠9 := by rcases hl with h|h <;> omega
  have hnr : q j≠9 := by rcases hr with h|h <;> omega
  have hx : carry q (j-1)=kap (q (j-1)) := by
    have hh:=local_preceding_carry q L (j-1) ha (by omega) (by omega)
      (by simpa only [show j-1-1=j-2 by omega,hll] using hnl)
    simpa only [show j-1-1=j-2 by omega,hll] using hh
  have hy : carry q (L-1-(j-1))=kap (q j) := by
    simpa only [show j-1+1=j by omega] using
      local_reflected_carry q L (j-1) ha (by omega) (by simpa only [show j-1+1=j by omega] using hnr)
  have hz:=local_preceding_carry q L j ha (by omega) (by omega) hnl
  have hw : carry q (L-1-j)=kap (q j) := by
    simpa only [hrr] using local_reflected_carry q L j ha hL (by rwa [hrr])
  rw [next_no_overflow q L (j-1) ha hg (by omega),next_no_overflow q L j ha hg (by omega),hx,hy,hz,hw]
  have hlow : kap c=0 := by simp [kap,show ¬10≤c by omega]
  have hhigh : kap (18-c)=1 := by simp [kap,show 10≤18-c by omega]
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact False.elim (hd (hl.trans hr.symm))
  · rw [hl,hr,hlow,hhigh]
    simp only [interfaceValue,hl,hr,if_true,if_neg (by omega : 18-c≠c)]
    omega
  · rw [hl,hr,hlow,hhigh]
    simp only [interfaceValue,hl,hr,if_true,if_neg (by omega : 18-c≠c)]
    omega
  · exact False.elim (hd (hl.trans hr.symm))

theorem complementary_interface_overflow (q : Nat→Nat) (L c j : Nat)
    (ha : Admissible L q) (hc : 1≤c) (hh : c≤8) (hj : 0<j) (hL : j<L)
    (hg : carry q L=1)
    (hl : q (j-1)=c ∨ q (j-1)=18-c) (hr : q j=c ∨ q j=18-c)
    (hd : q (j-1)≠q j) : nextColumns q L j=9 := by
  have hnl : q (j-1)≠9 := by rcases hl with h|h <;> omega
  have hnr : q j≠9 := by rcases hr with h|h <;> omega
  have hx:=local_preceding_carry q L j ha hj (by omega) hnl
  have hy:=local_reflected_after q L j ha hL hnr
  rw [next_overflow_pos q L j ha hg hj hL,hx,hy,
    reset_adjacent_balance (q j) (q (j-1)) (ha.2.2.1 j hL) (ha.2.2.1 (j-1) (by omega)) hnr hnl]
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact False.elim (hd (hl.trans hr.symm))
  · rw [hl,hr,Nat.add_comm]
    exact (complementary_interface c hc hh).1
  · rw [hl,hr]
    exact (complementary_interface c hc hh).1
  · exact False.elim (hd (hl.trans hr.symm))

end PaperSharpReserves
