import P196.Direct196Overflow.AZeroHighIResetFourContinuation
import P196.Direct196Overflow.AZeroActualDualTrap
import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
Two original columns prune the eta-zero FourFollower branch.
The existing high-trap theorem is reused at the physical boundary.
A specific zero-delay P profile remains; no family exclusion is claimed.
-/
namespace Direct196Overflow.AZeroFourFollowerZero
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroHighIResetFourContinuation
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroActualDualTrap
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

def ZeroDelayFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = 0 ∧
    (s 1).high = 1 ∧ (s 1).delay.toNat = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧
    (s 6).high = 0 ∧ (s 6).delay.toNat = 9) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)


private def LargeBalanceFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 8+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧
    (s 6).high = 0 ∧ (s 6).delay.toNat = 9) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem high_zero_emit (q b z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1) (_hq : (q+b)/10 = 1)
    (he : q%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨
    (10 ≤ q ∧ 2*q+b = z+20) := by
  have hc : q = 9 ∨ 10 ≤ q := by omega
  rcases hc with h9 | h10
  · have hb : b = 1 := by omega
    exact Or.inl ⟨h9,hb,by simpa [h9,hb] using he.symm⟩
  · have hd : q/10 = 1 := by omega
    have hm := Nat.mod_add_div q 10
    have hmb := Nat.mod_add_div (q+b) 10
    rw [hd] at hm
    rw [_hq] at hmb
    exact Or.inr ⟨h10,by omega⟩

private theorem high_one_emit (q b z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1) (_hq : (q+b)/10 = 1)
    (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 0) ∨
    (10 ≤ q ∧ 2*q+1+b = z+20) := by
  have hc : q = 9 ∨ 10 ≤ q := by omega
  rcases hc with h9 | h10
  · have hb : b = 1 := by omega
    exact Or.inl ⟨h9,hb,by simpa [h9,hb] using he.symm⟩
  · have hd : (q+1)/10 = 1 := by omega
    have hm := Nat.mod_add_div (q+1) 10
    have hmb := Nat.mod_add_div (q+b) 10
    rw [hd] at hm
    rw [_hq] at hmb
    exact Or.inr ⟨h10,by omega⟩


private theorem zero_upper_low_zero
    (q b z : Nat) (hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = z) : 2*q+b = z := by
  have hq0 : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem zero_upper_H_cases
    (h bh eta g : Nat) (_ah : h ≤ 18) (_bbH : bh ≤ 1) (_be : eta ≤ 1)
    (qh : (h+bh)/10 = eta) (eh : h%10+5+eta = g)
    (gc : g = 9 ∨ g = 14) :
    (eta = 0 ∧ h = 4 ∧ g = 9) ∨
    (eta = 0 ∧ h = 9 ∧ g = 14 ∧ bh = 0) ∨
    (eta = 1 ∧ h = 13 ∧ g = 9) ∨
    (eta = 1 ∧ h = 18 ∧ g = 14) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  rcases ec with e0 | e1
  · have hh : h < 10 := by omega
    rw [Nat.mod_eq_of_lt hh] at eh
    rcases gc with g9 | g14
    · exact Or.inl ⟨e0,by omega,g9⟩
    · exact Or.inr (Or.inl ⟨e0,by omega,g14,by omega⟩)
  · have hn9 : h ≠ 9 := by
      intro h9
      rw [h9,show 9 % 10 = 9 by decide] at eh
      rcases gc with g9 | g14 <;> omega
    have hdiv : h/10 = 1 := by omega
    have hm := Nat.mod_add_div h 10
    rw [hdiv] at hm
    rcases gc with g9 | g14
    · exact Or.inr (Or.inr (Or.inl ⟨e1,by omega,g9⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e1,by omega,g14⟩))

private theorem zero_upper_linear_four
    (l k j i bl bk bj bi : Nat)
    (_bbL : bl ≤ 1) (_bbK : bk ≤ 1) (_bbJ : bj ≤ 1) (_bbI : bi ≤ 1)
    (zl : (l = 9 ∧ bl = 1 ∧ k = 0) ∨
      (10 ≤ l ∧ 2*l+1+bl = k+20))
    (zj : (j = 9 ∧ bj = 1 ∧ i = 9) ∨
      (10 ≤ j ∧ 2*j+bj = i+20))
    (zi : (i = 9 ∧ bi = 1 ∧ (4 : Nat) = 9) ∨
      (10 ≤ i ∧ 2*i+bi = 4+20))
    (zk : 2*k+bk = j) : l = 13 ∧ bl = 1 := by
  have iv : i = 12 ∧ bi = 0 := by
    rcases zi with z9 | zlarge <;> omega
  have jv : j = 16 ∧ bj = 0 := by
    rcases zj with z9 | zlarge <;> omega
  have kv : k = 8 ∧ bk = 0 := by omega
  rcases zl with z9 | zlarge <;> omega

private theorem zero_upper_linear_nine
    (l k j i bl bk bj bi : Nat)
    (_bbL : bl ≤ 1) (_bbK : bk ≤ 1) (_bbJ : bj ≤ 1) (_bbI : bi ≤ 1)
    (zl : (l = 9 ∧ bl = 1 ∧ k = 0) ∨
      (10 ≤ l ∧ 2*l+1+bl = k+20))
    (zj : (j = 9 ∧ bj = 1 ∧ i = 9) ∨
      (10 ≤ j ∧ 2*j+bj = i+20))
    (zi : (i = 9 ∧ bi = 1 ∧ (9 : Nat) = 9) ∨
      (10 ≤ i ∧ 2*i+bi = 9+20))
    (zk : 2*k+bk = j) :
    (l = 13 ∧ bl = 1) ∨
    (l = 11 ∧ k = 4 ∧ j = 9 ∧ i = 9 ∧
      bl = 1 ∧ bk = 1 ∧ bj = 1 ∧ bi = 1) ∨
    (l = 13 ∧ k = 7 ∧ j = 14 ∧ i = 9 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 1 ∧ bi = 1) := by
  have iv : (i = 9 ∨ i = 14) ∧ bi = 1 := by
    rcases zi with z9 | zlarge <;> omega
  rcases iv.1 with i9 | i14
  · have jv : (j = 9 ∨ j = 14) ∧ bj = 1 := by
      rcases zj with z9 | zlarge <;> omega
    rcases jv.1 with j9 | j14
    · have kv : k = 4 ∧ bk = 1 := by omega
      have lv : l = 11 ∧ bl = 1 := by
        rcases zl with z9 | zlarge <;> omega
      exact Or.inr (Or.inl
        ⟨lv.1,kv.1,j9,i9,lv.2,kv.2,jv.2,iv.2⟩)
    · have kv : k = 7 ∧ bk = 0 := by omega
      have lv : l = 13 ∧ bl = 0 := by
        rcases zl with z9 | zlarge <;> omega
      exact Or.inr (Or.inr
        ⟨lv.1,kv.1,j14,i9,lv.2,kv.2,jv.2,iv.2⟩)
  · have jv : j = 17 ∧ bj = 0 := by
      rcases zj with z9 | zlarge <;> omega
    have kv : k = 8 ∧ bk = 1 := by omega
    have lv : l = 13 ∧ bl = 1 := by
      rcases zl with z9 | zlarge <;> omega
    exact Or.inl lv

private theorem zero_upper_linear_thirteen
    (l k j i bl bk bj bi : Nat)
    (_al : l ≤ 13) (_bbL : bl ≤ 1) (_bbK : bk ≤ 1)
    (_bbJ : bj ≤ 1) (_bbI : bi ≤ 1)
    (zl : (l = 9 ∧ bl = 1 ∧ k = 0) ∨
      (10 ≤ l ∧ 2*l+1+bl = k+20))
    (zj : (j = 9 ∧ bj = 1 ∧ i = 9) ∨
      (10 ≤ j ∧ 2*j+bj = i+20))
    (zi : (i = 9 ∧ bi = 1 ∧ (13 : Nat) = 9) ∨
      (10 ≤ i ∧ 2*i+bi = 13+20))
    (zk : 2*k+bk = j) : False := by
  have iv : i = 16 ∧ bi = 1 := by
    rcases zi with z9 | zlarge <;> omega
  have jv : j = 18 ∧ bj = 0 := by
    rcases zj with z9 | zlarge <;> omega
  have kv : k = 9 ∧ bk = 0 := by omega
  rcases zl with z9 | zlarge <;> omega

private theorem zero_upper_linear_eighteen
    (i bi : Nat) (_ai : i ≤ 18) (_bbI : bi ≤ 1)
    (zi : (i = 9 ∧ bi = 1 ∧ (18 : Nat) = 9) ∨
      (10 ≤ i ∧ 2*i+bi = 18+20)) : False := by
  rcases zi with z9 | zlarge <;> omega

private theorem zero_upper_numbers
    (l k j i h g bl bk bj bi bh eta : Nat)
    (al : l ≤ 13) (_ak : k ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (ah : h ≤ 18) (bbL : bl ≤ 1) (bbK : bk ≤ 1)
    (bbJ : bj ≤ 1) (bbI : bi ≤ 1) (bbH : bh ≤ 1) (be : eta ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (qh : (h+bh)/10 = eta)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+5+eta = g)
    (gc : g = 9 ∨ g = 14) :
    (l = 13 ∧ bl = 1) ∨
    (eta = 0 ∧ g = 14 ∧ l = 11 ∧ k = 4 ∧ j = 9 ∧ i = 9 ∧ h = 9 ∧
      bl = 1 ∧ bk = 1 ∧ bj = 1 ∧ bi = 1 ∧ bh = 0) ∨
    (eta = 0 ∧ g = 14 ∧ l = 13 ∧ k = 7 ∧ j = 14 ∧ i = 9 ∧ h = 9 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 1 ∧ bi = 1 ∧ bh = 0) := by
  have zl := high_one_emit l bl k (Nat.le_trans al (by decide)) bbL ql el
  have zj := high_zero_emit j bj i aj bbJ qj ej
  have zi := high_zero_emit i bi h ai bbI qi ei
  have zk := zero_upper_low_zero k bk j qk ek
  have hv := zero_upper_H_cases h bh eta g ah bbH be qh eh gc
  rcases hv with ⟨_e0,h4,_g9⟩ | ⟨e0,h9,g14,bh0⟩ |
    ⟨_e1,h13,_g9⟩ | ⟨_e1,h18,_g14⟩
  · exact Or.inl (zero_upper_linear_four l k j i bl bk bj bi
      bbL bbK bbJ bbI zl zj (by simpa only [h4] using zi) zk)
  · have v := zero_upper_linear_nine l k j i bl bk bj bi
      bbL bbK bbJ bbI zl zj (by simpa only [h9] using zi) zk
    rcases v with lv | ⟨l11,k4,j9,i9,bl1,bk1,bj1,bi1⟩ |
      ⟨l13,k7,j14,i9,bl0,bk0,bj1,bi1⟩
    · exact Or.inl lv
    · exact Or.inr (Or.inl
        ⟨e0,g14,l11,k4,j9,i9,h9,bl1,bk1,bj1,bi1,bh0⟩)
    · exact Or.inr (Or.inr
        ⟨e0,g14,l13,k7,j14,i9,h9,bl0,bk0,bj1,bi1,bh0⟩)
  · exact (zero_upper_linear_thirteen l k j i bl bk bj bi
      al bbL bbK bbJ bbI zl zj (by simpa only [h13] using zi) zk).elim
  · exact (zero_upper_linear_eighteen i bi ai bbI
      (by simpa only [h18] using zi)).elim


private theorem maximum_output_zero
    (p t : State) (q B : Nat)
    (ht : Transition p q t) (pg : p.overflow = 1)
    (_pl : p.low ≤ 1) (ph : p.high ≤ 1)
    (pb : p.delay.toNat+p.low = B+p.high)
    (he : emit p q t.high = B+10) :
    q = 9 ∧ t.overflow = 1 ∧ t.low = 0 ∧
    t.high = 1 ∧ t.delay.toNat = 0 := by
  have em : (q+p.low)%10+p.delay.toNat = B+10 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using he
  have hm := Nat.mod_lt (q+p.low) (by decide : 0 < 10)
  have vp : p.low = 0 ∧ p.high = 1 ∧
      p.delay.toNat = B+1 ∧ (q+p.low)%10 = 9 := by omega
  have qc := ht.1
  have qb := ht.2.2.1
  have qq := ht.2.2.2.1
  have q9 : q = 9 := by
    have hz := vp.2.2.2
    simp only [vp.1,Nat.add_zero] at hz
    omega
  have b1 : t.high = 1 := by
    rw [vp.2.1,q9] at qq
    omega
  have no := congrArg State.overflow ht.2.2.2.2
  have nl := congrArg State.low ht.2.2.2.2
  have nd := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  exact ⟨q9,by simpa only [nextState,pg] using no,
    by simpa [nextState,q9,vp.1] using nl,b1,
    by simpa [nextState,pg,q9,b1] using nd⟩


private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

def ZeroDelayColumn (a : Nat → Nat) : Prop :=
  a 1 = 9 ∧ a 2 = 13 ∧ a 3 = 7 ∧ a 4 = 14 ∧ a 5 = 9 ∧
  a 6 = 9 ∧ a 7 = 14 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0


private theorem zero_follower_first_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FourFollower s 0) (hb : a 10 = 0 ∨ a 10 = 11) :
    HighTrapped (t 1) (t 2) ∨ LargeBalanceFollower t ∨
    (ZeroDelayColumn a ∧ ZeroDelayFollower t) := by
  rcases hp with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hr hrl => (ht r hr hrl).1
  have bit : ∀ r, 1 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hr hrl => (ht r hr hrl).2.2.1
  have pb : (s 1).delay.toNat+(s 1).low = 3+(s 1).high := by
    simpa only [Nat.add_zero] using p.2.2.2
  have lh : (s 2).high = 1 := by simpa only [Nat.add_zero] using l.2.2
  have jh : (s 4).high = 1 := by simpa only [Nat.add_zero] using j.2.2
  have ih : (s 5).high = 1 := by simpa only [Nat.add_zero] using i.2.2
  have hd : (s 6).delay.toNat = 5+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have lcap : a 2 ≤ 13 := by
    have hm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
    have phi := p.2.2.1
    omega
  have eh : a 6%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have gmax : a 7 ≤ 15 := by
    have hm := Nat.mod_lt (a 6) (by decide : 0 < 10)
    have hh := h.2.2.1
    omega
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,
      f.2.2.2,Nat.add_zero] using he 8 (by decide) (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  have qf : (a 8+(t 8).high)/10 = 1 :=
    (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
  have qe : (a 9+(t 9).high)/10 = 0 :=
    (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2

  have ecase : a 9 = 0 ∨ a 9 = 5 := by
    have bel := bit 9 (by decide) (by decide)
    have le : a 9 < 10 := by omega
    have leb : a 9+(t 9).high < 10 := by omega
    have ee' := ee
    rw [Nat.mod_eq_of_lt le,Nat.mod_eq_of_lt leb] at ee'
    rcases hb with d0 | d11 <;> omega
  have fcase : a 8 = 9 ∨ a 8 = 14 := by
    have fc := cap 8 (by decide) (by decide)
    have fb := bit 8 (by decide) (by decide)
    have fq : (a 8+1)/10 = 1 := by omega
    have fm := Nat.mod_add_div (a 8+1) 10
    rw [fq,ef] at fm
    rcases ecase with e0 | e5 <;> omega
  have gn15 : a 7 ≠ 15 := by
    intro g15
    have bg := bit 7 (by decide) (by decide)
    have bm : (15+(t 7).high)%10 = 5+(t 7).high := by omega
    rw [g15,show 15 % 10 = 5 by decide,bm] at eg
    rcases fcase with f9 | f14 <;> omega
  obtain ⟨gc,f9,e0,bg1,bf1,be0⟩ := bounded_zero_one_tail
    (a 7) (a 8) (a 9) (a 10) (t 7).high (t 8).high (t 9).high
    (cap 8 (by decide) (by decide))
    (bit 7 (by decide) (by decide)) (bit 8 (by decide) (by decide))
    (bit 9 (by decide) (by decide)) (by omega)
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2)
    qf qe eg ef ee hb
  have d0 : a 10 = 0 := by simpa [e0,be0] using ee.symm
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  have ehn : a 6%10+5+(s 6).high = a 7 := by
    simpa only [hd,Nat.add_assoc] using eh
  have nums := zero_upper_numbers (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high (s 6).high
    lcap (cap 3 (by decide) (by decide)) (cap 4 (by decide) (by decide))
    (cap 5 (by decide) (by decide)) (cap 6 (by decide) (by decide))
    (bit 2 (by decide) (by decide)) (bit 3 (by decide) (by decide))
    (bit 4 (by decide) (by decide)) (bit 5 (by decide) (by decide))
    (bit 6 (by decide) (by decide)) h.2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans lh)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans jh)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans ih)
    (ht 6 (by decide) (by decide)).2.2.2.1 el ek ej ei ehn gc

  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow :=
    fun r hr hrl => next_growth _ _ _ (ht r hr hrl)
  have nl : ∀ r, 1 ≤ r → r < 10 → (t r).low = (a r+(s r).low)/10 :=
    fun r hr hrl => next_low _ _ _ (ht r hr hrl)
  have tails (h9 : a 6 = 9) (bh0 : (t 6).high = 0) (g14 : a 7 = 14) :
      ((t 6).overflow = 1 ∧ (t 6).low = 0 ∧
        (t 6).high = 0 ∧ (t 6).delay.toNat = 9) ∧
      ((t 7).overflow = 0 ∧ (t 7).low = 1 ∧ (t 7).high = 1) ∧
      ((t 8).overflow = 1 ∧ (t 8).low = 1 ∧
        (t 8).high = 1 ∧ (t 8).delay.toNat = 0) ∧
      ((t 9).overflow = 0 ∧ (t 9).low = 0 ∧ (t 9).high = 0) := by
    refine ⟨⟨(no 6 (by decide) (by decide)).trans h.1,?_,bh0,?_⟩,
      ⟨(no 7 (by decide) (by decide)).trans g.1,?_,bg1⟩,
      ⟨(no 8 (by decide) (by decide)).trans f.1,?_,bf1,?_⟩,
      ⟨(no 9 (by decide) (by decide)).trans e.1,?_,be0⟩⟩
    · simpa only [h9,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 6 (by decide) (by decide)
    · simpa [h9,bh0] using next_delay _ _ _
        (ht 6 (by decide) (by decide)) h.1
    · simpa only [g14,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 7 (by decide) (by decide)
    · simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 8 (by decide) (by decide)
    · simpa [f9,bf1] using next_delay _ _ _
        (ht 8 (by decide) (by decide)) f.1
    · simpa only [e0,e.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 9 (by decide) (by decide)
  rcases nums with ⟨l13,bl1⟩ | large | zero
  · obtain ⟨_pin,pg2,pl2,ph2,pd2⟩ := maximum_output_zero
      (s 1) (t 1) (a 1) 3 (ht 1 (by decide) (by decide))
      p.1 p.2.1 p.2.2.1 pb
      (by simpa only [l13,Nat.reduceAdd] using he 1 (by decide) (by decide))
    exact Or.inl ⟨pg2,pl2,ph2,pd2,bl1⟩

  · obtain ⟨_eta0,g14,l11,k4,j9,i9,h9,bl1,bk1,bj1,bi1,bh0⟩ := large
    have pnum := bounded_output_balance
      (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 3 11
      (cap 1 (by decide) (by decide)) (bit 1 (by decide) (by decide))
      p.2.1 (ht 1 (by decide) (by decide)).2.2.2.1 pb
      (by simpa only [l11] using ep) (by decide) (by decide)
    have plow : (t 1).low = (s 1).high :=
      (nl 1 (by decide) (by decide)).trans pnum.1
    have pbal : (t 1).delay.toNat+(t 1).low = 8+(t 1).high := by
      have hz := pnum.2
      have hn := nl 1 (by decide) (by decide)
      have hd1 := next_delay _ _ _ (ht 1 (by decide) (by decide)) p.1
      omega
    obtain ⟨th,tg,tf,te⟩ := tails h9 bh0 g14
    apply Or.inr
    apply Or.inl
    refine ⟨⟨(no 1 (by decide) (by decide)).trans p.1,?_,
      bit 1 (by decide) (by decide),pbal⟩,
      ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl1⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk1⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj1⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi1⟩,th,tg,tf,te⟩
    · have ph1 := p.2.2.1
      omega
    · simpa only [l11,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    · simpa only [k4,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j9,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i9,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)
  · obtain ⟨_eta0,g14,l13,k7,j14,i9,h9,bl0,bk0,bj1,bi1,bh0⟩ := zero
    obtain ⟨p9,pg2,pl2,ph2,pd2⟩ := maximum_output_zero
      (s 1) (t 1) (a 1) 3 (ht 1 (by decide) (by decide))
      p.1 p.2.1 p.2.2.1 pb
      (by simpa only [l13,Nat.reduceAdd] using he 1 (by decide) (by decide))
    obtain ⟨th,tg,tf,te⟩ := tails h9 bh0 g14
    apply Or.inr
    apply Or.inr
    refine ⟨⟨p9,l13,k7,j14,i9,h9,g14,f9,e0,d0⟩,
      ⟨pg2,pl2,ph2,pd2⟩,
      ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl0⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj1⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi1⟩,th,tg,tf,te⟩
    · simpa only [l13,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    · simpa only [k7,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j14,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i9,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)


private theorem large_upper_numbers
    (l k j i h bl bk bj bi : Nat)
    (al : l ≤ 18) (ak : k ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (bbL : bl ≤ 1) (bbK : bk ≤ 1) (bbJ : bj ≤ 1) (bbI : bi ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (hc : h = 5 ∨ h = 7) :
    l = 18 ∧ bl = 1 := by
  have zl := high_one_emit l bl k al bbL ql el
  have zk := high_zero_emit k bk j ak bbK qk ek
  have zj := high_zero_emit j bj i aj bbJ qj ej
  have zi := high_zero_emit i bi h ai bbI qi ei
  clear ql qk qj qi el ek ej ei
  have iv : i = 12 ∨ i = 13 := by
    rcases hc with h5 | h7 <;> rcases zi with z9 | zlarge <;> omega
  have jv : j = 16 := by
    rcases iv with i12 | i13 <;> rcases zj with z9 | zlarge <;> omega
  have kv : k = 18 := by
    rcases zk with z9 | zlarge <;> omega
  rcases zl with z9 | zlarge <;> omega

private theorem large_follower_enters_trap
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : LargeBalanceFollower s) (hb : a 10 = 0 ∨ a 10 = 11) :
    HighTrapped (t 1) (t 2) := by
  rcases hp with ⟨p,l,k,j,i,h,g,f,e⟩
  have gc := terminal_three_inputs_public
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide) (by decide)) (ht 8 (by decide) (by decide))
    (ht 9 (by decide) (by decide))
    (he 7 (by decide) (by decide)) (he 8 (by decide) (by decide))
    (he 9 (by decide) (by decide)) g f e hb
  have eh : a 6%10+9 = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,
      h.2.2.2,Nat.add_zero] using he 6 (by decide) (by decide)
  have hq : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
  have hh : a 6 < 10 := by omega
  rw [Nat.mod_eq_of_lt hh] at eh
  have hc : a 6 = 5 ∨ a 6 = 7 := by omega

  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  obtain ⟨l18,bl1⟩ := large_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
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
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2) el ek ej ei hc
  obtain ⟨_p9,pg,pl,ph,pd⟩ := maximum_output_zero
    (s 1) (t 1) (a 1) 8 (ht 1 (by decide) (by decide))
    p.1 p.2.1 p.2.2.1 p.2.2.2
    (by simpa only [l18,Nat.reduceAdd] using he 1 (by decide) (by decide))
  exact ⟨pg,pl,ph,pd,bl1⟩


theorem four_follower_zero_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : FourFollower s 0)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (t 1) (t 2) ∨ HighTrapped (u 1) (u 2) ∨
      (ZeroDelayColumn a ∧ ZeroDelayFollower t)
 := by
  intro s t u a b ht he htn hen hp hb hbn
  rcases zero_follower_first_cases s t a ht he hp hb with trapped | large | zero
  · exact Or.inl trapped
  · exact Or.inr (Or.inl (large_follower_enters_trap t u b htn hen large hbn))
  · exact Or.inr (Or.inr zero)


theorem physical_four_follower_zero_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidth : W 1 ≤ W 2) (_hroom : 2*(j+2) ≤ W 1)
    (_hp : FourFollower (fun r => actualState (W r) (q r) j) 0)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ZeroDelayColumn (fun r => q r j) ∧
    ZeroDelayFollower (fun r => actualState (W r) (q r) (j+1))
 := by
  intro W q j ha hcols hfit hwidth hroom hp hb hbn
  have z := four_follower_zero_two_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    (by
      intro r hr hrl
      exact actual_transition_full (W r) (q r) (ha r (by omega)) j
        (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
        (by have hh := hfit r hr (by omega); omega)).trans
        (hcols r hrl j
          (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (hfit r hr (by omega)))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (hfit r hr (by omega))).trans
          (hcols r hrl (j+1) (hfit (r+1) (by omega) (by omega))).symm)
    hp hb hbn
  have hmap : ∀ i, i < W 1 → nextColumns (q 1) (W 1) i = q 2 i := by
    intro i hi
    exact (hcols 1 (by decide) i
      (by change i < W 2; exact Nat.lt_of_lt_of_le hi hwidth)).symm
  rcases z with trapped | trapped | zero
  · exact ((physical_successor_avoids_high_trap
      (q 1) (q 2) (W 1) (W 2) (j+1)
      (ha 1 (by decide)) (ha 2 (by decide)) hwidth (by omega) hmap) trapped).elim
  · exact ((physical_successor_avoids_high_trap
      (q 1) (q 2) (W 1) (W 2) (j+2)
      (ha 1 (by decide)) (ha 2 (by decide)) hwidth hroom hmap) trapped).elim
  · exact zero

#print axioms four_follower_zero_two_columns
#print axioms physical_four_follower_zero_two_columns
end Direct196Overflow.AZeroFourFollowerZero
