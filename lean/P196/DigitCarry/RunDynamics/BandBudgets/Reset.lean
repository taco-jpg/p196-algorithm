import P196.DigitCarry.RunDynamics.BandBudgets.Runs

/-! REPORT220 Theorem3. Exact whole-word formulas for reset-only inputs,
including both physical endpoints and width one. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns

def leftHigh (q : Nat → Nat) (i : Nat) : Nat := if i=0 then 0 else kap (q (i-1))
def rightHigh (q : Nat → Nat) (L i : Nat) : Nat := if i+1<L then kap (q (i+1)) else 0

theorem reset_pair_balance (s x y : Nat) (hs : s≤18) (hn : s≠9)
    (hx : x≤1) (hy : y≤1) :
    (((s+x)%10+(s+y)%10:Nat):Int)=
      (F s:Int)+(x:Int)+(y:Int)-2*(kap s:Int) := by
  simp only [F,base,kap]
  split <;> omega

theorem reset_adjacent_balance (s t : Nat) (hs : s≤18) (ht : t≤18)
    (hsn : s≠9) (htn : t≠9) :
    (s+kap t)%10+(t+kap s)%10=base s+base t := by
  by_cases hh : 10≤s <;> by_cases hk : 10≤t <;>
    simp only [base,kap,hh,hk,if_true,if_false] <;> omega

theorem carry_leftHigh (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hn : ∀ j, j<L → q j≠9) : carry q i=leftHigh q i := by
  by_cases hz : i=0
  · subst i
    simp only [carry,leftHigh,if_true]
  · rw [leftHigh,if_neg hz,←show i-1+1=i by omega]
    exact carry_reset q L (q (i-1)) (i-1) ha (by omega) rfl (hn _ (by omega))

theorem carry_rightHigh (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hn : ∀ j, j<L → q j≠9) : carry q (L-1-i)=rightHigh q L i := by
  by_cases hh : i+1<L
  · have hs := ha.2.2.2.1 (i+1) hh
    have hr := carry_reset q L (q (i+1)) (L-1-(i+1)) ha (by omega) hs.symm (hn _ hh)
    simpa only [show L-1-(i+1)+1=L-1-i by omega,rightHigh,hh,if_true] using hr
  · have he : L-1-i=0 := by omega
    simp only [he,carry,rightHigh,hh,if_false]

theorem reset_whole_no_overflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀ i, i<L → q i≠9) (hg : carry q L=0) (i : Nat) (hi : i<L) :
    (nextColumns q L i:Int)=(F (q i):Int)+(leftHigh q i:Int)+
      (rightHigh q L i:Int)-2*(kap (q i):Int) := by
  have hx := carry_bounded q L ha.2.2.1 i (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  rw [next_no_overflow q L i ha hg hi]
  rw [reset_pair_balance (q i) _ _ (ha.2.2.1 i hi) (hn i hi) hx hy,
    carry_leftHigh q L i ha hi hn,carry_rightHigh q L i ha hi hn]

theorem reset_overflow_outer (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀ i, i<L → q i≠9) (hg : carry q L=1) :
    nextColumns q L 0=base (q 0) ∧ nextColumns q L L=base (q (L-1)) := by
  have hL := ha.1
  have hs := ha.2.2.2.1 0 hL
  simp only [Nat.sub_zero] at hs
  have hr := carry_reset q L (q 0) (L-1) ha (by omega) hs.symm (hn 0 hL)
  rw [show L-1+1=L by omega,hg] at hr
  have hb := ha.2.2.1 0 hL
  have hbase : q 0%10+1=base (q 0) := by
    unfold base
    rw [←hr]
    have hk : 10≤q 0 := by unfold kap at hr; split at hr <;> omega
    omega
  rw [next_overflow_zero q L ha hg,next_overflow_top q L ha hg,←hs,hbase]
  exact ⟨rfl,by omega⟩

theorem reset_overflow_interior (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀ i, i<L → q i≠9) (hg : carry q L=1) (i : Nat)
    (hi : 0<i) (hj : i<L) :
    nextColumns q L i=base (q (i-1))+base (q i) := by
  have hl := carry_reset q L (q (i-1)) (i-1) ha (by omega) rfl (hn _ (by omega))
  rw [show i-1+1=i by omega] at hl
  have hr := carry_reset q L (q i) (L-1-i) ha (by omega)
    (ha.2.2.2.1 i hj).symm (hn i hj)
  rw [show L-1-i+1=L-i by omega] at hr
  rw [next_overflow_pos q L i ha hg hi hj,hl,hr,
    reset_adjacent_balance (q i) (q (i-1)) (ha.2.2.1 i hj) (ha.2.2.1 _ (by omega))
      (hn i hj) (hn _ (by omega))]
  omega

/-- Complete overflowing formula. At width one the quantified interior
is empty and the two proved physical endpoints remain. -/
theorem reset_whole_overflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀ i, i<L → q i≠9) (hg : carry q L=1) :
    nextColumns q L 0=base (q 0) ∧
      (∀ i, 0<i → i<L → nextColumns q L i=base (q (i-1))+base (q i)) ∧
      nextColumns q L L=base (q (L-1)) :=
  ⟨(reset_overflow_outer q L ha hn hg).1,
    reset_overflow_interior q L ha hn hg,(reset_overflow_outer q L ha hn hg).2⟩

theorem complementary_interface (a : Nat) (ha : 1≤a) (hb : a≤8) :
    base a+base (18-a)=9 ∧ 2*a+1+(17-2*a)=18 ∧
      (a=4 → 2*a+1=9 ∧ 17-2*a=9) := by
  have hl : ¬10≤a := by omega
  have hh : 10≤18-a := by omega
  simp only [base,kap,hl,hh,if_false,if_true]
  omega

#print axioms PaperBandBudgets.reset_whole_no_overflow
#print axioms PaperBandBudgets.reset_whole_overflow
#print axioms PaperBandBudgets.complementary_interface

end PaperBandBudgets
