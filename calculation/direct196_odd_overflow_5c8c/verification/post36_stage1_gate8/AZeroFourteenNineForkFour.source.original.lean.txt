import P196.Direct196Overflow.AZeroFourteenNineForced

/-!
The first Ginput4 from the retained eta0 fork fixes one original
column and its complete successor profile. The H input is zero;
the successor H row has low0 and balance0. The existing binary
tail cases and bounded-output balance identity are reused.
No next-column binary condition, centre, or extra width is assumed.
-/
namespace Direct196Overflow.AZeroFourteenNineForkFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkZeroFourColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 2+9*(s 1).high ∧ a 2 = 7 ∧ a 3 = 14 ∧ a 4 = 9 ∧
  a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkZeroFourSurvivor (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 2+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = (s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem four_upper_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d = 4+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+d = 4) :
    eta = 0 ∧ l = 7 ∧ k = 14 ∧ j = 9 ∧ i = 0 ∧ h = 0 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 1 ∧ bi = 0 := by
  have etaZero : eta = 0 := by omega
  have hsmall : h < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at eh
  have hzero : h = 0 := by omega
  have ismall : i < 10 := by omega
  have ibsmall : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt ismall,Nat.mod_eq_of_lt ibsmall] at ei
  have ii : i = 0 ∧ bi = 0 := ⟨by omega,by omega⟩
  have jj : j = 9 ∧ bj = 1 := by
    have jc : j = 9 ∨ 10 ≤ j := by omega
    rcases jc with j9 | j10
    · exact ⟨j9,by omega⟩
    · have jq : (j+1)/10 = 1 := by omega
      have jm := Nat.mod_add_div (j+1) 10
      have jbm := Nat.mod_add_div (j+bj) 10
      rw [jq] at jm
      rw [qj] at jbm
      exfalso
      omega
  have kk : k = 14 ∧ bk = 0 := by
    have kc : k = 9 ∨ 10 ≤ k := by omega
    rcases kc with k9 | k10
    · have b1 : bk = 1 := by omega
      have jzero : j = 0 := by
        simpa only [k9,b1,Nat.reduceAdd,Nat.reduceMod] using ek.symm
      exfalso
      omega
    · have kq : (k+1)/10 = 1 := by omega
      have km := Nat.mod_add_div (k+1) 10
      have kbm := Nat.mod_add_div (k+bk) 10
      rw [kq] at km
      rw [qk] at kbm
      exact ⟨by omega,by omega⟩
  have lsmall : l < 10 := by omega
  have lbsmall : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt lsmall,Nat.mod_eq_of_lt lbsmall] at el
  have ll : l = 7 ∧ bl = 0 := ⟨by omega,by omega⟩
  exact ⟨etaZero,ll.1,kk.1,jj.1,ii.1,hzero,ll.2,kk.2,jj.2,ii.2⟩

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

theorem fork_zero_first_four :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : FourteenNineFork s 0)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg4 : a 7 = 4),
    (s 6).high = 0 ∧ ForkZeroFourColumn s a ∧ ForkZeroFourSurvivor t := by
  intro s t a ht he hs hb hg4
  rcases hs with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+7) (by omega) (by omega))
    g f e hb
  have fourtail : a 8 = 9 ∧ a 9 = 0 ∧
      (t 7).high = 0 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
    rcases tail with four | six | nine
    · exact four.2
    · have hsix : a 7 = 6 := six.1
      omega
    · have hnine : a 7 = 9 := nine.1
      omega
  rcases fourtail with ⟨f9,e0,bg0,bf1,be0⟩
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  have eh : a 6%10+(s 6).delay.toNat = 4 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg4]
      using he 6 (by decide) (by decide)
  have oldHbalance : (s 6).delay.toNat = 4+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  obtain ⟨etaZero,al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := four_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (s 6).high (s 6).delay.toNat
    (ht 3 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (ht 6 (by decide) (by decide)).2.2.2.1 oldHbalance el ek ej ei eh
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have qp := (ht 1 (by decide) (by decide)).2.2.2.1
  have balance := bounded_output_balance (a 1) (t 1).high (s 1).low
    (s 1).high (s 1).delay.toNat 5 (a 2)
    (ht 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low = 2+(t 1).high := by
    have hh := balance.2
    omega
  have pp : (t 1).low ≤ 1 := by
    have oldhi := p.2.2.1
    have hq := balance.1
    omega
  have ap : a 1 = 2+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have oldbalance := p.2.2.2
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    simpa only [al,l.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 1 := by
    simpa only [ak,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    simpa only [aj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 0 := by
    simpa only [ai,i.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = 0 := by
    simpa only [ah,h.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
  have bhi := (ht 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = (t 6).high := by
    rw [ah,Nat.zero_add] at hd
    have hsmall : (t 6).high < 10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at hd
    omega
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 0 := by
    simpa only [hg4,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
  have fd : (t 8).delay.toNat = 0 := by
    simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht 9 (by decide) (by decide))).trans e.1
  have elow : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
  have d0 : a 10 = 0 := by
    simpa only [emit,e.1,if_true,e.2.1,e0,be0,Nat.add_zero,Nat.reduceMod]
      using (he 9 (by decide) (by decide)).symm
  refine ⟨etaZero,⟨ap,al,ak,aj,ai,ah,hg4,f9,e0,d0⟩,?_⟩
  exact ⟨⟨pg,pp,bp,pnext⟩,⟨lg,ll,bl⟩,⟨kg,kl,bk⟩,⟨jg,jl,bj⟩,
    ⟨ig,il,bi⟩,⟨hg,hl,bhi,hnext⟩,⟨gg,gl,bg0⟩,
    ⟨fg,fl,bf1,fd⟩,⟨eg,elow,be0⟩⟩

theorem physical_fork_zero_first_four :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hs : FourteenNineFork (fun r => actualState (W r) (q r) j) 0)
    (_hb : q 10 j = 0 ∨ q 10 j = 11) (_hg4 : q 7 j = 4),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkZeroFourColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkZeroFourSurvivor (fun r => actualState (W r) (q r) (j+1)) := by
  intro W q j ha hcols hfit hs hb hg4
  apply fork_zero_first_four
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => q r j)
    (by
      intro r hr hrl
      exact actual_transition_full (W r) (q r) (ha r (by omega)) j
        (hfit r hr (by omega)))
    (by
      intro r hr hrl
      exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
        (hfit r hr (by omega))).trans
        (hcols r hrl j (hfit (r+1) (by omega) (by omega))).symm)
    hs hb hg4

#print axioms fork_zero_first_four
#print axioms physical_fork_zero_first_four
end Direct196Overflow.AZeroFourteenNineForkFour
