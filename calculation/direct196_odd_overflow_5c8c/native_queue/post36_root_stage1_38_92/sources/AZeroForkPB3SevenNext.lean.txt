import P196.Direct196Overflow.AZeroForkPB4Four
import P196.Direct196Overflow.AZeroBalanceZeroNext
import P196.Direct196Overflow.AZeroBalanceSevenZeroTail
import P196.Direct196Overflow.AZeroFullLowTrap
import P196.Direct196Overflow.AZeroFullHighTrap

/-! Two SAME columns after PB3 first G7. Shared balance-seven suffix;
existing P/L traps eliminate two alternatives. No centre restriction. -/
namespace Direct196Overflow.AZeroForkPB3SevenNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkPB4Four
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroBalanceSevenZeroTail
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullLowTrap
open Direct196Overflow.AZeroFullHighTrap
set_option autoImplicit false
set_option Elab.async false

def ForkPB3SevenColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 2+9*(s 1).high ∧ a 2 = 5 ∧ a 3 = 10+(s 6).high ∧
  a 4 = 1+2*(s 6).high ∧ a 5 = 3+5*(s 6).high ∧
  a 6 = 7+9*(s 6).high ∧ a 7 = 7 ∧ a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11

def ForkPB3SevenMiddle (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 2+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = eta) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = eta) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high+eta = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 7+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).delay.toNat = 4+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 1)

def ForkPB3SevenNextColumn (a : Nat → Nat) : Prop :=
  a 1 = 9 ∧ a 2 = 12 ∧ a 3 = 4 ∧ a 4 = 10 ∧ a 5 = 0 ∧
  a 6 = 0 ∧ a 7 = 7 ∧ a 8 = 14 ∧ a 9 = 10 ∧ a 10 = 0

def ForkPB3SevenNextFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = 0 ∧ (s 1).high = 1 ∧
    (s 1).delay.toNat = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = (s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧ (s 8).high ≤ 1 ∧
    (s 8).delay.toNat = 4+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 1 ∧ (s 9).high = 0)

def ForkPB3SevenContinuation (s t u : Nat → State) (a b : Nat → Nat) : Prop :=
  (s 6).high = 1 ∧ (s 1).high = 0 ∧
  ForkPB3SevenColumn s a ∧ ForkPB3SevenMiddle t 1 ∧
  (t 6).high = 0 ∧ (t 1).low = 0 ∧
  ForkPB3SevenNextColumn b ∧ ForkPB3SevenNextFollower u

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
  change t.delay.toNat =
    (if s.overflow = 0 then (-1 : Int) else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx


private theorem n00 (q b z : Nat) (_hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = z) : 2*q+b = z := by
  have hq0 : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem n01 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : q%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨ 2*q+b = z+20 := by
  by_cases h9 : q = 9
  · have b1 : b = 1 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
    exact Or.inl ⟨h9,b1,z9⟩
  · have hd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hd] at hm0
    rw [hquot] at hm1
    exact Or.inr (by omega)

private theorem n10 (q b z : Nat) (_hb : b ≤ 1)
    (_hquot : (q+b)/10 = 0) (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
    exact Or.inl ⟨h9,b0,z9⟩
  · have hq0 : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
    exact Or.inr (by omega)

private theorem first_seven_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_ak : k ≤ 18) (_blb : bl ≤ 1) (_bkb : bk ≤ 1)
    (bjb : bj ≤ 1) (_bib : bi ≤ 1) (_eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 0) (qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 7+9*eta) :
    l = 5 ∧ k = 10+eta ∧ j = 1+2*eta ∧ i = 3+5*eta ∧
    bl = eta ∧ bk = 0 ∧ bj = eta ∧ bi+eta = 1 := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have inum := n00 i bi (7+9*eta) qi ei
  have ii : i = 3+5*eta ∧ bi+eta = 1 := by
    rcases ec with zero | one <;> omega
  have jnum := n10 j bj i bjb qj ej
  have jj : j = 1+2*eta ∧ bj = eta := by
    rcases jnum with exceptional | ordinary
    · rcases ec with zero | one <;> omega
    · rcases ec with zero | one <;> omega
  have kq : (k+1)/10 = 1 := by omega
  have km := Nat.mod_add_div (k+1) 10
  have kbm := Nat.mod_add_div (k+bk) 10
  rw [kq] at km
  rw [qk] at kbm
  have kk : k = 10+eta ∧ bk = 0 := by
    rcases ec with zero | one <;> omega
  have lnum := n00 l bl k ql el
  have ll : l = 5 ∧ bl = eta := by
    rcases ec with zero | one <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,ll.2,kk.2,jj.2,ii.2⟩

private theorem second_seven_numbers
    (l k j i bl bk bj bi eta z chi : Nat)
    (al : l ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (_eb : eta ≤ 1) (_ze : z ≤ eta) (_ce : chi+eta = 1)
    (ql : (l+bl)/10 = eta) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = eta) (qi : (i+bi)/10 = chi)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 9*z) :
    (eta = 0 ∧ z = 0 ∧ l = 1 ∧ k = 2 ∧ j = 5 ∧ i = 10 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 0 ∧ bi = 0) ∨
    (eta = 1 ∧ z = 0 ∧ l = 12 ∧ k = 4 ∧ j = 10 ∧ i = 0 ∧
      bl = 0 ∧ bk = 1 ∧ bj = 0 ∧ bi = 0) ∨
    (eta = 1 ∧ z = 1 ∧ l = 12 ∧ k = 5 ∧ j = 12 ∧ i = 4 ∧
      bl = 1 ∧ bk = 1 ∧ bj = 0 ∧ bi = 1) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have knum := n10 k bk j bkb qk ek
  rcases ec with etaZero | etaOne
  · have z0 : z = 0 := by omega
    have chi1 : chi = 1 := by omega
    have inum := n01 i bi (9*z) ai bib (by simpa only [chi1] using qi) ei
    have ii : i = 10 ∧ bi = 0 := by
      rcases inum with exceptional | ordinary <;> omega
    have jnum := n00 j bj i (by simpa only [etaZero] using qj) ej
    have jj : j = 5 ∧ bj = 0 := by omega
    have kk : k = 2 ∧ bk = 0 := by
      rcases knum with exceptional | ordinary <;> omega
    have lnum := n00 l bl k (by simpa only [etaZero] using ql) el
    exact Or.inl ⟨etaZero,z0,by omega,kk.1,jj.1,ii.1,
      by omega,kk.2,jj.2,ii.2⟩
  · have chi0 : chi = 0 := by omega
    have zc : z = 0 ∨ z = 1 := by omega
    have inum := n00 i bi (9*z) (by simpa only [chi0] using qi) ei
    have ii : i = 4*z ∧ bi = z := by
      rcases zc with zero | one <;> omega
    have jnum := n01 j bj i aj bjb (by simpa only [etaOne] using qj) ej
    have jj : j = 10+2*z ∧ bj = 0 := by
      rcases jnum with exceptional | ordinary
      · rcases zc with zero | one <;> omega
      · rcases zc with zero | one <;> omega
    have kk : k = 4+z ∧ bk = 1 := by
      rcases knum with exceptional | ordinary
      · rcases zc with zero | one <;> omega
      · rcases zc with zero | one <;> omega
    have lnum := n01 l bl k al blb (by simpa only [etaOne] using ql) el
    have ll : l = 12 ∧ bl = z := by
      rcases lnum with exceptional | ordinary
      · rcases zc with zero | one <;> omega
      · rcases zc with zero | one <;> omega
    rcases zc with zero | one
    · exact Or.inr (Or.inl ⟨etaOne,zero,ll.1,by omega,by omega,by omega,
        by omega,kk.2,jj.2,by omega⟩)
    · exact Or.inr (Or.inr ⟨etaOne,one,ll.1,by omega,by omega,by omega,
        by omega,kk.2,jj.2,by omega⟩)

private theorem balance_two_one
    (q b lo hi d : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hl : lo ≤ 1) (_hh : hi ≤ 1) (_quot : (q+b)/10 = hi)
    (_bal : d+lo = 2+hi) (he : (q+lo)%10+d = 1) :
    q = 9 ∧ lo = 1 ∧ hi = 0 ∧ d = 1 ∧ b = 0 := by
  have old : lo = 1 ∧ hi = 0 ∧ d = 1 := by omega
  rw [old.1,old.2.2] at he
  exact ⟨by omega,old.1,old.2.1,old.2.2,by omega⟩

private theorem balance_two_twelve
    (q b lo hi d : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hl : lo ≤ 1) (_hh : hi ≤ 1) (_quot : (q+b)/10 = hi)
    (_bal : d+lo = 2+hi) (he : (q+lo)%10+d = 12) :
    q = 9 ∧ lo = 0 ∧ hi = 1 ∧ d = 3 ∧ b = 1 := by
  have remBound := Nat.mod_lt (q+lo) (show 0 < 10 by decide)
  have old : lo = 0 ∧ hi = 1 ∧ d = 3 := by omega
  rw [old.1,old.2.2,Nat.add_zero] at he
  exact ⟨by omega,old.1,old.2.1,old.2.2,by omega⟩

private theorem first_seven_middle
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : ForkPB4FourFollower s) (hb : a 10 = 0 ∨ a 10 = 11)
    (hg7 : a 7 = 7) :
    ForkPB3SevenColumn s a ∧ ForkPB3SevenMiddle t (s 6).high ∧
    (t 1).low = (s 1).high := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have heta := h.2.2.1
  obtain ⟨hin,hn,arms⟩ := balance_zero_binary_tail_next_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+6) (by omega) (by omega))
    h.1 (by have hl := h.2.1; omega) h.2.2.2 g f e hb
  change a 6 = a 7+9*(s 6).high at hin
  have ah : a 6 = 7+9*(s 6).high := by simpa only [hg7] using hin
  change (t 6).overflow = 1 ∧ (t 6).low = (s 6).high ∧
    (t 6).low ≤ 1 ∧ (t 6).high ≤ 1 ∧
    (t 6).delay.toNat+(t 6).low = a 7+(t 6).high at hn
  obtain ⟨htg,htl,_htlo,hth,htb⟩ := hn
  have tail : a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11 ∧
      ((t 7).overflow = 0 ∧ (t 7).low = 0 ∧ (t 7).high = 0) ∧
      ((t 8).overflow = 1 ∧ (t 8).low = 1 ∧
        (t 8).delay.toNat = 4+(t 8).high) ∧
      ((t 9).overflow = 0 ∧ (t 9).low = 0 ∧ (t 9).high = 1) := by
    rcases arms with four | seven
    · have hg4 : a 7 = 4 := four.1
      omega
    · exact seven.2
  obtain ⟨f14,e5,d11,gn,fn,en⟩ := tail
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 7+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah]
      using he 5 (by decide) (by decide)
  obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := first_seven_numbers
    (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 3 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 heta
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 5 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,al]
      using he 1 (by decide) (by decide)
  have balance := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 3 5
    (ht 1 (by decide) (by decide)).1 (ht 1 (by decide) (by decide)).2.2.1
    p.2.1 (ht 1 (by decide) (by decide)).2.2.2.1
    p.2.2.2 ep (by omega) (by omega)
  have plow := (next_low (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have pbal : (t 1).delay.toNat+(t 1).low =
      2+(t 1).high := by
    have hx := balance.2
    omega
  have ap : a 1 = 2+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have pb := p.2.2.2
    omega
  have llo : (t 2).low = 0 := by
    have hx := next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    rw [l.2.1] at hx
    omega
  have klo : (t 3).low = 1 := by
    have hx := next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    rw [k.2.1] at hx
    omega
  have jlo : (t 4).low = 0 := by
    have hx := next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    rw [j.2.1] at hx
    omega
  have ilo : (t 5).low = 0 := by
    have hx := next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
    rw [i.2.1] at hx
    omega
  refine ⟨⟨ap,al,ak,aj,ai,ah,hg7,f14,e5,d11⟩,?_,plow⟩
  exact ⟨heta,
    ⟨(next_growth _ _ _ (ht 1 (by decide) (by decide))).trans p.1,
      by have ph := p.2.2.1; omega,
      (ht 1 (by decide) (by decide)).2.2.1,pbal⟩,
    ⟨(next_growth _ _ _ (ht 2 (by decide) (by decide))).trans l.1,llo,bl⟩,
    ⟨(next_growth _ _ _ (ht 3 (by decide) (by decide))).trans k.1,klo,bk⟩,
    ⟨(next_growth _ _ _ (ht 4 (by decide) (by decide))).trans j.1,jlo,bj⟩,
    ⟨(next_growth _ _ _ (ht 5 (by decide) (by decide))).trans i.1,ilo,bi⟩,
    ⟨htg,htl,hth,by simpa only [hg7] using htb⟩,gn,fn,en⟩

private theorem seven_middle_traps_or_next
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : ForkPB3SevenMiddle s eta) (hb : a 10 = 0 ∨ a 10 = 11) :
    LowTrapped (t 1) (t 2) ∨ HighTrapped (t 1) (t 2) ∨
    (eta = 1 ∧ (s 6).high = 0 ∧ (s 1).low = 0 ∧
      ForkPB3SevenNextColumn a ∧ ForkPB3SevenNextFollower t) := by
  rcases hs with ⟨etaBound,p,l,k,j,i,h,g,f,e⟩
  obtain ⟨ag,af,ae,ad,_oldF,ah,hn,gn,fn,en⟩ :=
    balance_seven_zero_tail_step
      (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
      (by intro r hr; exact ht (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he (r+6) (by omega) (by omega))
      ⟨h.1,by have hl := h.2.1; omega,h.2.2.1,h.2.2.2⟩ g f e hb
  change a 6 = 9*(s 6).high at ah
  change (t 6).overflow = 1 ∧ (t 6).low = (s 6).high ∧
    (t 6).high ≤ 1 ∧
    (t 6).delay.toNat+(t 6).low = (t 6).high at hn
  have zeta : (s 6).high ≤ eta := by
    have zlow := hn.2.1
    have nl := next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
    rw [h.2.1,ah] at nl
    have zh := h.2.2.1
    omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah]
      using he 5 (by decide) (by decide)
  have cases := second_seven_numbers
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high (t 4).high (t 5).high
    eta (s 6).high (s 5).high
    (ht 2 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 etaBound zeta i.2.2
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    (ht 5 (by decide) (by decide)).2.2.2.1 el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have pgrow : (t 1).overflow = 1 :=
    (next_growth (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))).trans p.1
  have highP : a 2 = 12 →
      a 1 = 9 ∧ (s 1).low = 0 ∧
      ((t 1).overflow = 1 ∧ (t 1).low = 0 ∧ (t 1).high = 1 ∧
        (t 1).delay.toNat = 0) := by
    intro al
    obtain ⟨ap,plo,_phi,_pd,bp⟩ := balance_two_twelve
      (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat
      (ht 1 (by decide) (by decide)).1 (ht 1 (by decide) (by decide)).2.2.1
      p.2.1 p.2.2.1 (ht 1 (by decide) (by decide)).2.2.2.1
      p.2.2.2 (ep.trans al)
    refine ⟨ap,plo,pgrow,?_,bp,?_⟩
    · simpa only [ap,plo,Nat.add_zero,Nat.reduceDiv] using
        next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
    · simpa only [ap,bp,Nat.reduceAdd,Nat.reduceMod] using
        next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  rcases cases with low | retained | high
  · obtain ⟨_eta,_z,al,_ak,_aj,_ai,bl,_bk,_bj,_bi⟩ := low
    obtain ⟨ap,plo,_phi,_pd,bp⟩ := balance_two_one
      (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat
      (ht 1 (by decide) (by decide)).1 (ht 1 (by decide) (by decide)).2.2.1
      p.2.1 p.2.2.1 (ht 1 (by decide) (by decide)).2.2.2.1
      p.2.2.2 (ep.trans al)
    apply Or.inl
    refine ⟨pgrow,?_,bp,?_,bl⟩
    · simpa only [ap,plo,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
    · simpa only [ap,bp,Nat.add_zero,Nat.reduceMod] using
        next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  · obtain ⟨etaOne,zZero,al,ak,aj,ai,bl,bk,bj,bi⟩ := retained
    obtain ⟨ap,plo,pnext⟩ := highP al
    apply Or.inr
    apply Or.inr
    refine ⟨etaOne,zZero,plo,⟨ap,al,ak,aj,ai,by omega,ag,af,ae,ad⟩,?_⟩
    refine ⟨pnext,
      ⟨(next_growth _ _ _ (ht 2 (by decide) (by decide))).trans l.1,?_,bl⟩,
      ⟨(next_growth _ _ _ (ht 3 (by decide) (by decide))).trans k.1,?_,bk⟩,
      ⟨(next_growth _ _ _ (ht 4 (by decide) (by decide))).trans j.1,?_,bj⟩,
      ⟨(next_growth _ _ _ (ht 5 (by decide) (by decide))).trans i.1,?_,bi⟩,
      ⟨hn.1,by simpa only [zZero] using hn.2.1,hn.2.2.1,hn.2.2.2⟩,
      gn,fn,en⟩
    · simpa only [al,l.2.1,Nat.add_zero,Nat.reduceDiv] using
        next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    · simpa only [ak,k.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    · simpa only [aj,j.2.1,Nat.add_zero,Nat.reduceDiv] using
        next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    · simpa only [ai,i.2.1,Nat.add_zero,Nat.reduceDiv] using
        next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  · obtain ⟨_eta,_z,al,_ak,_aj,_ai,bl,_bk,_bj,_bi⟩ := high
    obtain ⟨_ap,_plo,pnext⟩ := highP al
    exact Or.inr (Or.inl ⟨pnext.1,pnext.2.1,pnext.2.2.1,pnext.2.2.2,bl⟩)

theorem fork_pb3_seven_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkPB4FourFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg7 : a 7 = 7),
    LowTrapped (u 1) (u 2) ∨ HighTrapped (u 1) (u 2) ∨
    ForkPB3SevenContinuation s t u a b := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1 hg7
  obtain ⟨column,middle,plow⟩ := first_seven_middle s t a ht0 he0 hs hb0 hg7
  have result := seven_middle_traps_or_next t u b (s 6).high ht1 he1 middle hb1
  rcases result with low | high | retained
  · exact Or.inl low
  · exact Or.inr (Or.inl high)
  · obtain ⟨etaOne,zZero,plo,nextcol,nextprof⟩ := retained
    have originalPhi : (s 1).high = 0 := by omega
    have exactMiddle : ForkPB3SevenMiddle t 1 := by
      simpa only [etaOne] using middle
    exact Or.inr (Or.inr ⟨etaOne,originalPhi,column,exactMiddle,zZero,plo,
      nextcol,nextprof⟩)

theorem physical_fork_pb3_seven_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthPL : W 2 = W 1+1)
    (_hs : ForkPB4FourFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11) (_hg7 : q 7 j = 7),
    ForkPB3SevenContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => q r j) (fun r => q r (j+1)) := by
  intro W q j ha hcols hfit hwidthPL hs hb0 hb1 hg7
  have result := fork_pb3_seven_two_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl j
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+1)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1 hg7

  rcases result with low | high | retained
  · have avoid := physical_successor_avoids_low_trap_growing
      (q 1) (q 2) (W 1) (W 2) (j+2)
      (ha 1 (by decide)) (ha 2 (by decide)) hwidthPL
      (by have fit := hfit 1 (by decide) (by decide); omega)
      (by
        intro k hk
        exact (hcols 1 (by decide) k (by omega)).symm)
    exact (avoid low).elim
  · have avoid := physical_successor_avoids_high_trap_full
      (q 1) (q 2) (W 1) (W 2) (j+2)
      (ha 1 (by decide)) (ha 2 (by decide)) (by omega)
      (by
        intro k hk
        exact (hcols 1 (by decide) k (by omega)).symm)
    exact (avoid high).elim
  · exact retained

#print axioms Direct196Overflow.AZeroForkPB3SevenNext.fork_pb3_seven_two_columns
#print axioms Direct196Overflow.AZeroForkPB3SevenNext.physical_fork_pb3_seven_two_columns

end Direct196Overflow.AZeroForkPB3SevenNext
