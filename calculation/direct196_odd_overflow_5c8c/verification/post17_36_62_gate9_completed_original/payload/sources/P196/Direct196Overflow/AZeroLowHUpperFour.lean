import P196.Direct196Overflow.AZeroLowHDoubleNine
import P196.Direct196Overflow.AZeroUpperResetExclusion

/-!
The remaining UpperOne profile has two correlated G4 resets. The
original I input is either 4 or 9. A further original binary column
excludes only the first reset, using the separate LowIReset theorem.
All P..E states and both column tuples are shared throughout.
-/
namespace Direct196Overflow.AZeroLowHUpperFour
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroBalanceFourExit
open Direct196Overflow.AZeroLowHDoubleNine
open Direct196Overflow.AZeroUpperResetExclusion
set_option autoImplicit false
set_option Elab.async false

/-- The I9 reset is retained as a necessary profile, not excluded. -/
def HighIReset (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).high = 1 ∧ (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def FourResetCases (s t : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 6+9*(s 1).high ∧ a 2 = 15 ∧ a 6 = 9 ∧ a 7 = 4 ∧
  a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
  ((t 1).overflow = 1 ∧ (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
    (t 1).delay.toNat+(t 1).low = 6+(t 1).high) ∧
  ((a 3 = 11 ∧ a 4 = 2 ∧ a 5 = 4 ∧ LowIReset t) ∨
   (a 3 = 12 ∧ a 4 = 4 ∧ a 5 = 9 ∧ HighIReset t))

private theorem upper_four_numbers
    (l k j i h bl bk bj bi : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (_hc : h = 0 ∨ h = 9) :
    h = 9 ∧ l = 15 ∧
      ((k = 11 ∧ j = 2 ∧ i = 4 ∧ bl = 0 ∧ bk = 0 ∧ bj = 0 ∧ bi = 0) ∨
       (k = 12 ∧ j = 4 ∧ i = 9 ∧ bl = 1 ∧ bk = 0 ∧ bj = 1 ∧ bi = 0)) := by
  have ilb : i+bi < 10 := by omega
  have iv : h = 9 ∧ ((i = 4 ∧ bi = 0) ∨ (i = 9 ∧ bi = 0)) := by
    by_cases hi9 : i = 9
    · have hb0 : bi = 0 := by omega
      simp only [hi9,hb0,Nat.reduceAdd,Nat.reduceMod] at ei
      exact ⟨by omega,Or.inr ⟨hi9,hb0⟩⟩
    · have il1 : i+1 < 10 := by omega
      rw [Nat.mod_eq_of_lt il1,Nat.mod_eq_of_lt ilb] at ei
      have hh : h = 9 := by omega
      exact ⟨hh,Or.inl ⟨by omega,by omega⟩⟩
  have jl : j < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl,Nat.mod_eq_of_lt jlb] at ej
  have jv : (j = 2 ∧ i = 4 ∧ bj = 0) ∨ (j = 4 ∧ i = 9 ∧ bj = 1) := by
    rcases iv.2 with hi | hi
    · exact Or.inl ⟨by omega,hi.1,by omega⟩
    · exact Or.inr ⟨by omega,hi.1,by omega⟩
  have kn9 : k ≠ 9 := by
    intro hk9
    have bk1 : bk = 1 := by omega
    simp only [hk9,bk1,Nat.reduceAdd,Nat.reduceMod] at ek
    rcases jv with hj | hj <;> omega
  have kd : k/10 = 1 := by omega
  have kr1 := Nat.mod_add_div k 10
  have kr2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at kr1
  rw [_qk] at kr2
  have ld : (l+1)/10 = 1 := by omega
  have lr1 := Nat.mod_add_div (l+1) 10
  have lr2 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lr1
  rw [_ql] at lr2
  refine ⟨iv.1,?_,?_⟩
  · rcases jv with hj | hj <;> omega
  · rcases jv with hj | hj
    · exact Or.inl ⟨by omega,hj.1,hj.2.1,by omega,by omega,hj.2.2,by omega⟩
    · exact Or.inr ⟨by omega,hj.1,hj.2.1,by omega,by omega,hj.2.2,by omega⟩

theorem upper_one_four_reset_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : UpperOne (fun r => s (r+1)))
    (hg : a 7 = 4) (hb : a 10 = 0 ∨ a 10 = 11) :
    FourResetCases s t a := by
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have hbal : (s 6).delay.toNat+(s 6).low = 4+(s 6).high := by
    have hl : (s 6).low = 1 := h.2.1
    have hd : (s 6).delay.toNat = 3+(s 6).high := h.2.2.2
    omega
  have reset := balance_four_four_resets_suffix
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+6) (by omega) (by omega))
    h.1 (by simpa only [h.2.1] using Nat.le_refl 1) hbal g f e hb hg
  have hc : a 6 = 0 ∨ a 6 = 9 := by
    rcases reset.1 with z | n
    · exact Or.inl z.1
    · exact Or.inr n.1
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 5 (by decide) (by decide)
  have vals := upper_four_numbers (a 2) (a 3) (a 4) (a 5) (a 6)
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
    el ek ej ei hc
  rcases vals with ⟨h9,l15,arms⟩
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow := by
    intro r hr hrl
    have hx := congrArg State.overflow (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, 1 ≤ r → r < 10 → (t r).low = (a r+(s r).low)/10 := by
    intro r hr hrl
    have hx := congrArg State.low (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have hpem : (a 1+(s 1).low)%10+(s 1).delay.toNat = 15 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,l15]
      using he 1 (by decide) (by decide)
  have pnum := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 9 15
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1 pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb hpem (by decide) (by decide)
  have pinput : a 1 = 6+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [pnum.1] at hm
    have hpbal : (s 1).delay.toNat+(s 1).low = 9+(s 1).high := pb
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
  have pnext : (t 1).overflow = 1 ∧ (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
      (t 1).delay.toNat+(t 1).low = 6+(t 1).high :=
    ⟨(no 1 (by decide) (by decide)).trans pg,by rw [pnextlow]; exact ph,
      (ht 1 (by decide) (by decide)).2.2.1,pnextbal⟩
  have ppositive : 0 < (t 1).delay.toNat := by
    have hl := pnext.2.1
    omega
  have hnextlow : (t 6).low = 1 := by
    simpa only [h9,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 6 (by decide) (by decide)
  have hz := reset.2.1
  have hnext : (t 6).overflow = 1 ∧ (t 6).low = 1 ∧
      (t 6).high = 1 ∧ (t 6).delay.toNat = 0 := by
    have hh : (t 6).high ≤ 1 := hz.2.2.1
    have hb0 : (t 6).delay.toNat+(t 6).low = (t 6).high := hz.2.2.2
    exact ⟨hz.1,hnextlow,by omega,by omega⟩
  have gnext := reset.2.2.1
  have fnext := reset.2.2.2.1
  have enext := reset.2.2.2.2.1
  have f9 := reset.2.2.2.2.2.1
  have e0 := reset.2.2.2.2.2.2.1
  have d0 := reset.2.2.2.2.2.2.2
  refine ⟨pinput,l15,h9,hg,f9,e0,d0,pnext,?_⟩
  rcases arms with ⟨k11,j2,i4,bl0,bk0,bj0,bi0⟩ |
    ⟨k12,j4,i9,bl1,bk0,bj1,bi0⟩
  · apply Or.inl
    refine ⟨k11,j2,i4,?_⟩
    refine ⟨pnext.1,ppositive,
      ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl0⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj0⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi0⟩,
      hnext,gnext,fnext,enext⟩
    · simpa only [l15,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    · simpa only [k11,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j2,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i4,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)
  · apply Or.inr
    refine ⟨k12,j4,i9,?_⟩
    refine ⟨pnext.1,pnext.2.1,pnext.2.2.1,pnext.2.2.2,
      ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl1⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj1⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi0⟩,
      hnext,gnext,fnext,enext⟩
    · simpa only [l15,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    · simpa only [k12,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i9,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)

theorem upper_one_four_continuation
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (hp : UpperOne (fun r => s (r+1)))
    (hg : a 7 = 4)
    (hb : a 10 = 0 ∨ a 10 = 11)
    (hbn : b 10 = 0 ∨ b 10 = 11) :
    a 1 = 6+9*(s 1).high ∧ a 2 = 15 ∧ a 3 = 12 ∧ a 4 = 4 ∧
    a 5 = 9 ∧ a 6 = 9 ∧ a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    HighIReset t := by
  obtain ⟨pinput,l15,h9,g4,f9,e0,d0,_pnext,arms⟩ :=
    upper_one_four_reset_cases s t a ht he hp hg hb
  rcases arms with hlo | hhi
  · exact (low_I_reset_binary_impossible t u b htn hen hlo.2.2.2 hbn).elim
  · exact ⟨pinput,l15,hhi.1,hhi.2.1,hhi.2.2.1,h9,g4,f9,e0,d0,hhi.2.2.2⟩

#print axioms upper_one_four_reset_cases
#print axioms upper_one_four_continuation
end Direct196Overflow.AZeroLowHUpperFour
