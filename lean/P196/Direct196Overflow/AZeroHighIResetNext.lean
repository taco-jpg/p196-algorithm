import P196.Direct196Overflow.AZeroLowHUpperFour

/-!
The surviving I9 reset has two correlated next-column profiles.
All original P..E equations are shared. The P balance stays six;
the G4 and G7 branches retain their distinct upper and lower ports.
This is a necessary continuation, with neither branch excluded.
-/
namespace Direct196Overflow.AZeroHighIResetNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroLowHUpperFour
set_option autoImplicit false
set_option Elab.async false

def HighIResetNext (s t : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 6+9*(s 1).high ∧ a 2 = 12 ∧ a 3 = 6 ∧ a 4 = 13 ∧
  ((t 1).overflow = 1 ∧ (t 1).low = (s 1).high ∧
    (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
    (t 1).delay.toNat+(t 1).low = 6+(t 1).high) ∧
  ((t 2).overflow = 0 ∧ (t 2).low = 1 ∧ (t 2).high = 1) ∧
  ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0) ∧
  ZeroTailNext (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6)) ∧
  ((a 5 = 6 ∧ a 6 = 13 ∧ a 7 = 4 ∧
      ((t 4).overflow = 0 ∧ (t 4).low = 1 ∧ (t 4).high = 0) ∧
      ((t 5).overflow = 0 ∧ (t 5).low = 0 ∧ (t 5).high = 0)) ∨
    (a 5 = 7 ∧ a 6 = 16 ∧ a 7 = 7 ∧
      ((t 4).overflow = 0 ∧ (t 4).low = 1 ∧ (t 4).high = 1) ∧
      ((t 5).overflow = 0 ∧ (t 5).low = 0 ∧ (t 5).high = 1)))

private theorem upper_reset_numbers
    (l k j i h bl bk bj bi : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (hc : h = 13 ∨ h = 16) :
    l = 12 ∧ k = 6 ∧ j = 13 ∧ bl = 1 ∧ bk = 0 ∧
      ((h = 13 ∧ i = 6 ∧ bj = 0 ∧ bi = 0) ∨
       (h = 16 ∧ i = 7 ∧ bj = 1 ∧ bi = 1)) := by
  have in9 : i ≠ 9 := by
    intro hi9
    have bi0 : bi = 0 := by omega
    simp only [hi9,bi0,Nat.reduceAdd,Nat.reduceMod] at ei
    rcases hc with h13 | h16 <;> omega
  have il1 : i+1 < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il1,Nat.mod_eq_of_lt ilb] at ei
  have iv : (h = 13 ∧ i = 6 ∧ bi = 0) ∨
      (h = 16 ∧ i = 7 ∧ bi = 1) := by
    rcases hc with h13 | h16
    · exact Or.inl ⟨h13,by omega,by omega⟩
    · exact Or.inr ⟨h16,by omega,by omega⟩
  have jn9 : j ≠ 9 := by
    intro hj9
    have bj1 : bj = 1 := by omega
    simp only [hj9,bj1,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases iv with hi | hi <;> omega
  have jd : j/10 = 1 := by omega
  have jr1 := Nat.mod_add_div j 10
  have jr2 := Nat.mod_add_div (j+bj) 10
  rw [jd] at jr1
  rw [_qj] at jr2
  have j13 : j = 13 := by
    rcases iv with hi | hi <;> omega
  have kn9 : k ≠ 9 := by
    intro hk9
    have bk0 : bk = 0 := by omega
    simp only [hk9,bk0,Nat.reduceAdd,Nat.reduceMod] at ek
    omega
  have kl1 : k+1 < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl1,Nat.mod_eq_of_lt klb] at ek
  have k6 : k = 6 := by omega
  have bk0 : bk = 0 := by omega
  have ln9 : l ≠ 9 := by
    intro hl9
    have bl1 : bl = 1 := by omega
    simp only [hl9,bl1,Nat.reduceAdd,Nat.reduceMod] at el
    omega
  have ld : (l+1)/10 = 1 := by omega
  have lr1 := Nat.mod_add_div (l+1) 10
  have lr2 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lr1
  rw [_ql] at lr2
  refine ⟨by omega,k6,j13,by omega,bk0,?_⟩
  rcases iv with ⟨h13,i6,bi0⟩ | ⟨h16,i7,bi1⟩
  · exact Or.inl ⟨h13,i6,by omega,bi0⟩
  · exact Or.inr ⟨h16,i7,by omega,bi1⟩

theorem high_I_reset_binary_next_cases :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : HighIReset s) (_hbinary : a 10 = 0 ∨ a 10 = 11),
    HighIResetNext s t a := by
  intro s t a ht he hp hbinary
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have hzero := balance_zero_binary_tail_next_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+6) (by omega) (by omega))
    h.1 (by simpa only [h.2.1] using (Nat.le_refl 1))
    (by rw [h.2.1,h.2.2.1,h.2.2.2]) g f e hbinary
  have hin : a 6 = a 7+9*(s 6).high := hzero.1
  have hcases : a 6 = 13 ∨ a 6 = 16 := by
    rw [h.2.2.1] at hin
    rcases hzero.2.2 with h4 | h7
    · exact Or.inl (by have hg : a 7 = 4 := h4.1; omega)
    · exact Or.inr (by have hg : a 7 = 7 := h7.1; omega)
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1]
      using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1]
      using he 5 (by decide) (by decide)
  have vals := upper_reset_numbers (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).1 (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1 (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei hcases
  obtain ⟨l12,k6,j13,bl1,bk0,arms⟩ := vals
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow := by
    intro r hr hrl
    have hx := congrArg State.overflow (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, 1 ≤ r → r < 10 → (t r).low = (a r+(s r).low)/10 := by
    intro r hr hrl
    have hx := congrArg State.low (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have hpem : (a 1+(s 1).low)%10+(s 1).delay.toNat = 12 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,l12]
      using he 1 (by decide) (by decide)
  have pnum := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 6 12
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1 pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb hpem
    (by decide) (by decide)
  have pinput : a 1 = 6+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [pnum.1] at hm
    omega
  have pnextlow : (t 1).low = (s 1).high :=
    (nl 1 (by decide) (by decide)).trans pnum.1
  have pnextdelay : (t 1).delay.toNat = (a 1+(t 1).high)%10 := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 1 (by decide) (by decide)).2.2.2.2
    simpa [nextState,pg] using hx
  have pnextbal : (t 1).delay.toNat+(t 1).low = 6+(t 1).high := by
    have hx := pnum.2
    rw [← pnextdelay,← nl 1 (by decide) (by decide)] at hx
    omega
  have pnext : (t 1).overflow = 1 ∧ (t 1).low = (s 1).high ∧
      (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
      (t 1).delay.toNat+(t 1).low = 6+(t 1).high :=
    ⟨(no 1 (by decide) (by decide)).trans pg,pnextlow,by omega,
      (ht 1 (by decide) (by decide)).2.2.1,pnextbal⟩
  have lnext : (t 2).overflow = 0 ∧ (t 2).low = 1 ∧ (t 2).high = 1 := by
    refine ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl1⟩
    simpa only [l12,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 2 (by decide) (by decide)
  have knext : (t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0 := by
    refine ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩
    simpa only [k6,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 3 (by decide) (by decide)
  refine ⟨pinput,l12,k6,j13,pnext,lnext,knext,hzero,?_⟩
  rcases arms with ⟨h13,i6,bj0,bi0⟩ | ⟨h16,i7,bj1,bi1⟩
  · have g4 : a 7 = 4 := by rw [h.2.2.1] at hin; omega
    apply Or.inl
    refine ⟨i6,h13,g4,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj0⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi0⟩⟩
    · simpa only [j13,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i6,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)
  · have g7 : a 7 = 7 := by rw [h.2.2.1] at hin; omega
    apply Or.inr
    refine ⟨i7,h16,g7,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj1⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi1⟩⟩
    · simpa only [j13,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i7,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)

theorem physical_high_I_reset_binary_next_cases :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hbinary : q 10 j = 0 ∨ q 10 j = 11),
    HighIResetNext
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => q r j) := by
  intro W q j ha hcols hfit hp hbinary
  apply high_I_reset_binary_next_cases
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => q r j) ?_ ?_ hp hbinary
  · intro r hr hrl
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j
      (hfit r hr (by omega))
  · intro r hr hrl
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
      (hfit r hr (by omega))).trans
        (hcols r hrl j (hfit (r+1) (by omega) (by omega))).symm

#print axioms high_I_reset_binary_next_cases
#print axioms physical_high_I_reset_binary_next_cases
end Direct196Overflow.AZeroHighIResetNext
