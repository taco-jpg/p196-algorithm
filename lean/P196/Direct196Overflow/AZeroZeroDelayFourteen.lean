import P196.Direct196Overflow.AZeroFourFollowerZero
import P196.Direct196Overflow.AZeroBalanceFiveExit
import P196.Direct196Overflow.AZeroHighGBinaryTail
import P196.Direct196Overflow.AZeroLowCarryPropagation

/-!
A first G14 column retains a free next H high bit. Three binary columns
exclude only its H-high-zero arm; the H-high-one profile remains.
A concrete local witness records why unconditional exclusion is false.
-/
namespace Direct196Overflow.AZeroZeroDelayFourteen
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroFourFollowerZero
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroHighGBinaryTail
open Direct196Overflow.AZeroLowCarryPropagation
set_option autoImplicit false
set_option Elab.async false

private def FourteenFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+1 = 4+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧
    (s 6).high ≤ 1 ∧ (s 6).delay.toNat = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)



def FourteenSurvivor (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 5+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+1 = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem first_tail_numbers (f e d bg bf be : Nat)
    (bbg : bg ≤ 1) (bbf : bf ≤ 1) (bbe : be ≤ 1)
    (qf : (f+bf)/10 = 1)
    (eg : (14+1)%10+(14+bg)%10 = f)
    (ef : (f+1)%10 = e)
    (ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) :
    f = 9 ∧ e = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0 := by
  have bgcases : bg = 0 ∨ bg = 1 := by omega
  rcases bgcases with b0 | b1
  · have f9 : f = 9 := by simpa [b0] using eg.symm
    have e0 : e = 0 := by simpa [f9] using ef.symm
    have bf1 : bf = 1 := by omega
    have be0 : be = 0 := by
      rw [e0] at ee
      omega
    exact ⟨f9,e0,b0,bf1,be0⟩
  · have f10 : f = 10 := by simpa [b1] using eg.symm
    have e1 : e = 1 := by simpa [f10] using ef.symm
    rw [e1] at ee
    omega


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


private theorem fourteen_low_zero_emit (q b z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1)
    (hq : (q+b)/10 = 0) (he : q%10+(q+b)%10 = z) :
    2*q+b = z := by
  have small : q < 10 := by omega
  have sumSmall : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sumSmall] at he
  omega

private theorem fourteen_low_one_emit (q b z : Nat)
    (_hb : b ≤ 1) (hq : (q+b)/10 = 0)
    (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  have sumSmall : q+b < 10 := by omega
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    exact Or.inl ⟨h9,b0,by simpa only [h9,b0,Nat.add_zero,
      (show 9+1 = 10 by decide),(show 10%10 = 0 by decide),
      (show 9%10 = 9 by decide),Nat.zero_add] using he.symm⟩
  · have small : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sumSmall] at he
    exact Or.inr (by omega)

private theorem fourteen_first_H_input (q b : Nat) (_hb : b ≤ 1)
    (hq : (q+b)/10 = 0) (he : q%10+9 = 14) : q = 5 := by
  have small : q < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at he
  omega

private theorem fourteen_first_upper_linear
    (l k j i h bl bk bj bi : Nat)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (h5 : h = 5)
    (ir : (i = 9 ∧ bi = 1 ∧ h = 9) ∨
      (10 ≤ i ∧ 2*i+bi = h+20))
    (jr : (j = 9 ∧ bj = 1 ∧ i = 0) ∨
      (10 ≤ j ∧ 2*j+1+bj = i+20))
    (kr : 2*k+bk = j)
    (lr : (l = 9 ∧ bl = 0 ∧ k = 9) ∨ 2*l+1+bl = k) :
    l = 3 ∧ k = 7 ∧ j = 15 ∧ i = 12 ∧ h = 5 ∧
    bl = 0 ∧ bk = 1 ∧ bj = 1 ∧ bi = 1 := by
  have ii : i = 12 ∧ bi = 1 := by rcases ir with corner | linear <;> omega
  have jj : j = 15 ∧ bj = 1 := by rcases jr with corner | linear <;> omega
  have kk : k = 7 ∧ bk = 1 := by omega
  have ll : l = 3 ∧ bl = 0 := by rcases lr with corner | linear <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,h5,ll.2,kk.2,jj.2,ii.2⟩

private theorem fourteen_follower_root_step
    (s t : State) (q y eta : Nat)
    (ht : Transition s q t) (he : emit s q t.high = y)
    (hp : s.overflow = 1 ∧ s.low = 1 ∧ s.high ≤ 1 ∧
      s.delay.toNat+1 = 4+s.high)
    (heta : eta ≤ 1) (hy : y = 8+eta) :
    q = 4+eta+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low = 4+eta+t.high := by
  have ep : (q+1)%10+s.delay.toNat = y := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false,hp.2.1] using he
  have balance := bounded_output_balance q t.high 1 s.high
    s.delay.toNat 4 y ht.1 ht.2.2.1 (by decide)
    ht.2.2.2.1 hp.2.2.2 ep (by omega) (by omega)
  have low : t.low = s.high := by
    have nl := next_low s t q ht
    rw [hp.2.1,balance.1] at nl
    exact nl
  have total : t.delay.toNat+t.low+4 = y+t.high := by
    rw [next_delay s t q ht hp.1,low]
    simpa only [balance.1] using balance.2
  have decomposition := Nat.mod_add_div (q+1) 10
  rw [balance.1] at decomposition
  have oldBalance := hp.2.2.2
  have input : q = 4+eta+9*s.high := by omega
  exact ⟨input,low,by omega⟩


private theorem first_upper_numbers
    (l k j i h bl bk bj bi bh : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (qh : (h+bh)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+9 = 14) :
    l = 3 ∧ k = 7 ∧ j = 15 ∧ i = 12 ∧ h = 5 ∧
    bl = 0 ∧ bk = 1 ∧ bj = 1 ∧ bi = 1 := by
  have h5 := fourteen_first_H_input h bh bhb qh eh
  have ir := high_zero_emit i bi h ai bib qi ei
  have jr := high_one_emit j bj i aj bjb qj ej
  have kr := fourteen_low_zero_emit k bk j ak bkb qk ek
  have lr := fourteen_low_one_emit l bl k blb ql el
  exact fourteen_first_upper_linear l k j i h bl bk bj bi
    blb bkb bjb bib h5 ir jr kr lr


private theorem first_fourteen_successor
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : ZeroDelayFollower s) (hb : a 10 = 0 ∨ a 10 = 11)
    (ha14 : a 7 = 14) : FourteenFollower t := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have qf := (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
  have eg : (14+1)%10+(14+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,ha14] using he 7 (by decide) (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 8 (by decide) (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero] using he 9 (by decide) (by decide)
  obtain ⟨af9,ae0,bg0,bf1,be0⟩ := first_tail_numbers
    (a 8) (a 9) (a 10) (t 7).high (t 8).high (t 9).high
    (ht 7 (by decide) (by decide)).2.2.1
    (ht 8 (by decide) (by decide)).2.2.1
    (ht 9 (by decide) (by decide)).2.2.1 qf eg ef ee hb

  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he 5 (by decide) (by decide)
  have eh : a 6%10+9 = 14 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero,ha14]
      using he 6 (by decide) (by decide)
  obtain ⟨al3,ak7,aj15,ai12,ah5,bl0,bk1,bj1,bi1⟩ := first_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1
    (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    (ht 6 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    ((ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1)
    el ek ej ei eh

  have ep : a 1%10 = 3 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,
      Nat.add_zero,al3] using he 1 (by decide) (by decide)
  have qp := (ht 1 (by decide) (by decide)).2.2.2.1.trans p.2.2.1
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have bh := (ht 6 (by decide) (by decide)).2.2.1
  have ap13 : a 1 = 13 := by omega
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pl : (t 1).low = 1 := by
    simpa only [ap13,p.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    simpa only [al3,l.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 0 := by
    simpa only [ak7,k.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    simpa only [aj15,j.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 1 := by
    simpa only [ai12,i.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = 0 := by
    simpa only [ah5,h.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 1 := by
    simpa only [ha14,g.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [af9,f.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht 9 (by decide) (by decide))).trans e.1
  have el : (t 9).low = 0 := by
    simpa only [ae0,e.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
  have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
  rw [ap13] at pd
  rw [ah5] at hd
  have fzero : (t 8).delay.toNat = 0 := by simpa [af9,bf1] using fd
  exact ⟨⟨pg,pl,bp,by omega⟩,⟨lg,ll,bl0⟩,⟨kg,kl,bk1⟩,
    ⟨jg,jl,bj1⟩,⟨ig,il,bi1⟩,⟨hg,hl,bh,by omega⟩,
    ⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,⟨eg,el,be0⟩⟩


private theorem upper_delay_five_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 5)
    (hl : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hk : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1)
    (hj : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (hi : (s 5).high = 1) : False := by
  have gap := middle_input_gap (s 2) (s 3) (t 2) (t 3) (a 2) (a 3)
    (ht 2 (by decide) (by decide)) (ht 3 (by decide) (by decide))
    (he 2 (by decide) (by decide)) hl.1 hl.2.1 hl.2.2 hk.2.2
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false] using he 1 (by decide) (by decide)
  have small := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  have lmax : a 2 ≤ 14 := by omega
  have lc : a 2 = 9 ∨ a 2 = 14 := by omega
  have bl := (ht 2 (by decide) (by decide)).2.2.1
  have bk := (ht 3 (by decide) (by decide)).2.2.1
  have bj := (ht 4 (by decide) (by decide)).2.2.1
  have bi := (ht 5 (by decide) (by decide)).2.2.1
  have ql := (ht 2 (by decide) (by decide)).2.2.2.1.trans hl.2.2
  have qk := (ht 3 (by decide) (by decide)).2.2.2.1.trans hk.2.2
  have qi := (ht 5 (by decide) (by decide)).2.2.2.1.trans hi
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hl.1,if_true,hl.2.1,Nat.add_zero] using he 2 (by decide) (by decide)
  have k9 : a 3 = 9 := by
    rcases lc with l9 | l14
    · have bl1 : (t 2).high = 1 := by omega
      simpa [l9,bl1] using el.symm
    · rw [l14] at el
      omega
  have bk1 : (t 3).high = 1 := by omega
  have j0 : a 4 = 0 := by
    simpa [emit,hk.1,hk.2.1,k9,bk1] using (he 3 (by decide) (by decide)).symm
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,hj.1,if_true,hj.2] using he 4 (by decide) (by decide)
  rw [j0] at ej
  omega


private theorem second_nine_numbers
    (l k j i h bl bk bj bi bh eta : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (qh : (h+bh)/10 = eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (eh : h%10+(5+eta) = 9) :
    l = 8+eta ∧ k = 17+eta ∧ j = 15+2*eta ∧ i = 11+5*eta ∧
    h = 4+9*eta ∧ bl+eta = 1 ∧ bk = 1 ∧ bj = eta ∧ bi+eta = 1 := by
  have hh : h = 4+9*eta := by omega
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ic := high_one_emit i bi h ai bib qi ei
  have ii : i = 11+5*eta ∧ bi+eta = 1 := by
    rcases ec with e0 | e1 <;> rcases ic with z | z <;> omega
  have jc := high_one_emit j bj i aj bjb qj ej
  have jj : j = 15+2*eta ∧ bj = eta := by
    rcases ec with e0 | e1 <;> rcases jc with z | z <;> omega
  have kc := high_zero_emit k bk j ak bkb qk ek
  have kk : k = 17+eta ∧ bk = 1 := by
    rcases ec with e0 | e1 <;> rcases kc with z | z <;> omega
  have ll : l = 8+eta ∧ bl+eta = 1 := by omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,hh,ll.2,kk.2,jj.2,ii.2⟩


def FourteenNextColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 5+9*(s 1).high ∧ a 2 = 9 ∧ a 3 = 18 ∧ a 4 = 17 ∧
  a 5 = 16 ∧ a 6 = 13 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

private theorem fourteen_add_one_eq_one (n : Nat)
    (h : n+1 = 1) : n = 0 := by
  omega

private theorem fourteen_thirteen_delay (d b : Nat)
    (hb : b ≤ 1) (hd : d = (13+b)%10) :
    d+1 = 4+b := by
  omega

private theorem follower_two_columns
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hs : FourteenFollower s) (hb : a 10 = 0 ∨ a 10 = 11)
    (hbn : b 10 = 0 ∨ b 10 = 11) :
    (s 6).high = 1 ∧ FourteenNextColumn s a ∧ FourteenSurvivor t := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+7) (by omega) (by omega))
    g f e hb
  have eh : a 6%10+(5+(s 6).high) = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have qh := (ht 6 (by decide) (by decide)).2.2.2.1
  have bhi := (ht 6 (by decide) (by decide)).2.2.1
  rcases tail with four | six | nine
  · have g4 : a 7 = 4 := four.1
    omega

  · obtain ⟨g6,f14,e5,bg1,be1⟩ := six
    change a 7 = 6 at g6
    change a 8 = 14 at f14
    change a 9 = 5 at e5
    change (t 7).high = 1 at bg1
    change (t 9).high = 1 at be1
    have etaBound : (s 6).high ≤ 1 := h.2.2.1
    have inputH : a 6 = 1+9*(s 6).high := by omega
    have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
    have delayBound : (t 6).delay.toNat ≤ 2 := by
      have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
      rcases ec with e0 | e1 <;> omega
    have hg := (next_growth (s 6) (t 6) (a 6)
      (ht 6 (by decide) (by decide))).trans h.1
    have gg := (next_growth (s 7) (t 7) (a 7)
      (ht 7 (by decide) (by decide))).trans g.1
    have gl : (t 7).low = 0 := by
      simpa only [g6,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
    have fg := (next_growth (s 8) (t 8) (a 8)
      (ht 8 (by decide) (by decide))).trans f.1
    have fl : (t 8).low = 1 := by
      simpa only [f14,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
    have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
    have bfi := (ht 8 (by decide) (by decide)).2.2.1
    have fdelay : (t 8).delay.toNat = 4+(t 8).high := by
      rw [f14] at fd
      omega

    have eg := (next_growth (s 9) (t 9) (a 9)
      (ht 9 (by decide) (by decide))).trans e.1
    have el : (t 9).low = 0 := by
      simpa only [e5,e.2.1,Nat.add_zero,Nat.reduceDiv]
        using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
    exact (small_delay_binary_tail_impossible
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact htn (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using hen (r+6) (by omega) (by omega))
      hg delayBound ⟨gg,gl,bg1⟩ ⟨fg,fl,fdelay⟩ ⟨eg,el,be1⟩ hbn).elim
  · obtain ⟨g9,f9,e0,bg0,bf1,be0⟩ := nine
    change a 7 = 9 at g9
    change a 8 = 9 at f9
    change a 9 = 0 at e0
    change (t 7).high = 0 at bg0
    change (t 8).high = 1 at bf1
    change (t 9).high = 0 at be0
    have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
      simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
        using he 2 (by decide) (by decide)
    have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
      simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
        using he 3 (by decide) (by decide)
    have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
      simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
    have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
      simpa only [emit,i.1,if_true,i.2.1] using he 5 (by decide) (by decide)

    obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := second_nine_numbers
      (a 2) (a 3) (a 4) (a 5) (a 6)
      (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high (s 6).high
      (ht 3 (by decide) (by decide)).1
      (ht 4 (by decide) (by decide)).1
      (ht 5 (by decide) (by decide)).1
      (ht 2 (by decide) (by decide)).2.2.1
      (ht 3 (by decide) (by decide)).2.2.1
      (ht 4 (by decide) (by decide)).2.2.1
      (ht 5 (by decide) (by decide)).2.2.1
      (ht 6 (by decide) (by decide)).2.2.1
      h.2.2.1
      ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
      ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
      ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
      ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
      qh el ek ej ei (by simpa only [g9] using eh)
    clear el ek ej ei eh qh
    have bp := (ht 1 (by decide) (by decide)).2.2.1
    have etaBound : (s 6).high ≤ 1 := h.2.2.1
    obtain ⟨apFormula,plFormula,pnext⟩ := fourteen_follower_root_step
      (s 1) (t 1) (a 1) (a 2) (s 6).high
      (ht 1 (by decide) (by decide)) (he 1 (by decide) (by decide))
      p etaBound al
    have pg := (next_growth (s 1) (t 1) (a 1)
      (ht 1 (by decide) (by decide))).trans p.1
    have lg := (next_growth (s 2) (t 2) (a 2)
      (ht 2 (by decide) (by decide))).trans l.1
    have ll : (t 2).low = 0 := by
      have hn := next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
      rw [l.2.1] at hn
      omega
    have kg := (next_growth (s 3) (t 3) (a 3)
      (ht 3 (by decide) (by decide))).trans k.1
    have kl : (t 3).low = 1 := by
      have hn := next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
      rw [k.2.1] at hn
      omega
    have jg := (next_growth (s 4) (t 4) (a 4)
      (ht 4 (by decide) (by decide))).trans j.1
    have jl : (t 4).low = 1 := by
      have hn := next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
      rw [j.2.1] at hn
      omega
    have ig := (next_growth (s 5) (t 5) (a 5)
      (ht 5 (by decide) (by decide))).trans i.1
    have il : (t 5).low = 1 := by
      have hn := next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
      rw [i.2.1] at hn
      omega
    have etaCases : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
    rcases etaCases with etaZero | etaOne
    · exact (upper_delay_five_impossible t u b htn hen
        ⟨pg,by omega⟩ ⟨lg,ll,by omega⟩ ⟨kg,kl,bk⟩ ⟨jg,jl⟩ (by omega)).elim
    · have oldPHigh := p.2.2.1
      have ap : a 1 = 5+9*(s 1).high := by omega
      have pp : (t 1).low ≤ 1 := by omega
      have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
        simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
          using he 9 (by decide) (by decide)
      have d0 : a 10 = 0 := by simpa [e0,be0] using ee.symm

      have ah13 : a 6 = 13 := by omega
      have hg := (next_growth (s 6) (t 6) (a 6)
        (ht 6 (by decide) (by decide))).trans h.1
      have hl : (t 6).low = 1 := by
        simpa only [ah13,h.2.1,Nat.add_zero,Nat.reduceDiv]
          using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
      have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
      rw [ah13] at hd
      have gg := (next_growth (s 7) (t 7) (a 7)
        (ht 7 (by decide) (by decide))).trans g.1
      have gl : (t 7).low = 1 := by
        simpa only [g9,g.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
          using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
      have fg := (next_growth (s 8) (t 8) (a 8)
        (ht 8 (by decide) (by decide))).trans f.1
      have fl : (t 8).low = 1 := by
        simpa only [f9,f.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
          using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
      have eg := (next_growth (s 9) (t 9) (a 9)
        (ht 9 (by decide) (by decide))).trans e.1
      have el : (t 9).low = 0 := by
        simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
          using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
      have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
      have fzero : (t 8).delay.toNat = 0 := by simpa [f9,bf1] using fd
      have al9 : a 2 = 9 := by
        simpa only [etaOne,Nat.reduceAdd] using al
      have ak18 : a 3 = 18 := by
        simpa only [etaOne,Nat.reduceAdd] using ak
      have aj17 : a 4 = 17 := by
        simpa only [etaOne,Nat.reduceMul,Nat.reduceAdd] using aj
      have ai16 : a 5 = 16 := by
        simpa only [etaOne,Nat.reduceMul,Nat.reduceAdd] using ai
      have pbal : (t 1).delay.toNat+(t 1).low = 5+(t 1).high := by
        simpa only [etaOne,Nat.reduceAdd] using pnext
      have lhigh : (t 2).high = 0 :=
        fourteen_add_one_eq_one (t 2).high (by simpa only [etaOne] using bl)
      have jhigh : (t 4).high = 1 := bj.trans etaOne
      have ihigh : (t 5).high = 0 :=
        fourteen_add_one_eq_one (t 5).high (by simpa only [etaOne] using bi)
      have hbal : (t 6).delay.toNat+1 = 4+(t 6).high :=
        fourteen_thirteen_delay (t 6).delay.toNat (t 6).high bhi hd
      exact ⟨etaOne,⟨ap,al9,ak18,aj17,ai16,ah13,g9,f9,e0,d0⟩,
        ⟨⟨pg,pp,bp,pbal⟩,⟨lg,ll,lhigh⟩,⟨kg,kl,bk⟩,
          ⟨jg,jl,jhigh⟩,⟨ig,il,ihigh⟩,⟨hg,hl,bhi,hbal⟩,
          ⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,⟨eg,el,be0⟩⟩⟩


theorem zero_delay_fourteen_three_columns :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_ht2 : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_he2 : ∀ r, 1 ≤ r → r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_hs : ZeroDelayFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hb2 : c 10 = 0 ∨ c 10 = 11) (_hg14 : a 7 = 14),
    (t 6).high = 1 ∧ FourteenNextColumn t b ∧ FourteenSurvivor u := by
  intro s t u v a b c ht0 he0 ht1 he1 ht2 he2 hs hb0 hb1 hb2 hg14
  have hfirst := first_fourteen_successor s t a ht0 he0 hs hb0 hg14
  exact follower_two_columns t u v b c ht1 he1 ht2 he2 hfirst hb1 hb2


theorem physical_zero_delay_fourteen_three_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hs : ZeroDelayFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11)
    (_hg14 : q 7 j = 14),
    (actualState (W 6) (q 6) (j+1)).high = 1 ∧
    FourteenNextColumn (fun r => actualState (W r) (q r) (j+1))
      (fun r => q r (j+1)) ∧
    FourteenSurvivor (fun r => actualState (W r) (q r) (j+2)) := by
  intro W q j ha hcols hfit hs hb0 hb1 hb2 hg14
  apply zero_delay_fourteen_three_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => actualState (W r) (q r) (j+3))
    (fun r => q r j) (fun r => q r (j+1)) (fun r => q r (j+2))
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
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+2)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1 hb2 hg14


private def witnessS : Nat → State
  | 1 => ⟨1, 0, 1, 0, true⟩
  | 2 => ⟨0, 1, 0, -1, true⟩
  | 3 => ⟨0, 0, 0, -1, true⟩
  | 4 => ⟨0, 1, 1, -1, true⟩
  | 5 => ⟨0, 0, 1, -1, true⟩
  | 6 => ⟨1, 0, 0, 9, true⟩
  | 7 => ⟨0, 1, 1, -1, true⟩
  | 8 => ⟨1, 1, 1, 0, true⟩
  | 9 => ⟨0, 0, 0, -1, true⟩
  | _ => ⟨0, 0, 0, -1, true⟩

private def witnessT : Nat → State
  | 1 => ⟨1, 1, 0, 3, true⟩
  | 2 => ⟨0, 0, 0, -1, true⟩
  | 3 => ⟨0, 0, 1, -1, true⟩
  | 4 => ⟨0, 1, 1, -1, true⟩
  | 5 => ⟨0, 1, 1, -1, true⟩
  | 6 => ⟨1, 0, 1, 6, true⟩
  | 7 => ⟨0, 1, 0, -1, true⟩
  | 8 => ⟨1, 1, 1, 0, true⟩
  | 9 => ⟨0, 0, 0, -1, true⟩
  | _ => ⟨0, 0, 0, -1, true⟩

private def witnessU : Nat → State
  | 1 => ⟨1, 0, 0, 5, true⟩
  | 2 => ⟨0, 0, 0, -1, true⟩
  | 3 => ⟨0, 1, 1, -1, true⟩
  | 4 => ⟨0, 1, 1, -1, true⟩
  | 5 => ⟨0, 1, 0, -1, true⟩
  | 6 => ⟨1, 1, 0, 3, true⟩
  | 7 => ⟨0, 1, 0, -1, true⟩
  | 8 => ⟨1, 1, 1, 0, true⟩
  | 9 => ⟨0, 0, 0, -1, true⟩
  | _ => ⟨0, 0, 0, -1, true⟩

private def witnessV : Nat → State
  | 1 => ⟨1, 0, 0, 2, true⟩
  | 2 => ⟨0, 0, 0, -1, true⟩
  | 3 => ⟨0, 1, 0, -1, true⟩
  | 4 => ⟨0, 1, 1, -1, true⟩
  | 5 => ⟨0, 0, 1, -1, true⟩
  | 6 => ⟨1, 0, 0, 2, true⟩
  | 7 => ⟨0, 0, 1, -1, true⟩
  | 8 => ⟨1, 1, 0, 4, true⟩
  | 9 => ⟨0, 0, 1, -1, true⟩
  | _ => ⟨0, 0, 0, -1, true⟩

private def witnessA : Nat → Nat
  | 1 => 13
  | 2 => 3
  | 3 => 7
  | 4 => 15
  | 5 => 12
  | 6 => 5
  | 7 => 14
  | 8 => 9
  | 9 => 0
  | 10 => 0
  | _ => 0

private def witnessB : Nat → Nat
  | 1 => 5
  | 2 => 9
  | 3 => 18
  | 4 => 17
  | 5 => 16
  | 6 => 13
  | 7 => 9
  | 8 => 9
  | 9 => 0
  | 10 => 0
  | _ => 0

private def witnessC : Nat → Nat
  | 1 => 2
  | 2 => 7
  | 3 => 14
  | 4 => 9
  | 5 => 0
  | 6 => 2
  | 7 => 6
  | 8 => 14
  | 9 => 5
  | 10 => 11
  | _ => 0


/-- A local folded-column witness, not an actual-word or orbit construction. -/
theorem local_three_binary_columns_with_fourteen :
    ∃ (s t u v : Nat → State) (a b c : Nat → Nat),
    ZeroDelayFollower s ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (s r) (a r) (t r) ∧ emit (s r) (a r) (t r).high = a (r+1)) ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (t r) (b r) (u r) ∧ emit (t r) (b r) (u r).high = b (r+1)) ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (u r) (c r) (v r) ∧ emit (u r) (c r) (v r).high = c (r+1)) ∧
    a 7 = 14 ∧ a 10 = 0 ∧ b 10 = 0 ∧ c 10 = 11 := by
  refine ⟨witnessS,witnessT,witnessU,witnessV,witnessA,witnessB,witnessC,
    ?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · unfold ZeroDelayFollower
    decide
  · intro r hr hr'
    have hc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr hr'
    have hc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr hr'
    have hc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


#print axioms zero_delay_fourteen_three_columns
#print axioms physical_zero_delay_fourteen_three_columns
#print axioms local_three_binary_columns_with_fourteen
end Direct196Overflow.AZeroZeroDelayFourteen
