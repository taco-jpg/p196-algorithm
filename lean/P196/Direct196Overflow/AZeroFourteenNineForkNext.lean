import P196.Direct196Overflow.AZeroFourteenNineForkFour
import P196.Direct196Overflow.AZeroFullHighTrap
import P196.Direct196Overflow.AZeroHighGTrapEntry

/-!
The retained eta0 fork has only two physical exits under two SAME
binary columns. G4 reuses the separate ForkFour result; G6 enters
the existing H/G high trap. G9 has a new exact upper-column fork.
The new H carry is retained, not guessed or independently chosen.
-/
namespace Direct196Overflow.AZeroFourteenNineForkNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroFourteenNineForkFour
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullHighTrap
open Direct196Overflow.AZeroHighGBinaryTail
open Direct196Overflow.AZeroHighGTrapEntry
set_option autoImplicit false
set_option Elab.async false

def ForkZeroNineColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 2+(s 6).high+9*(s 1).high ∧ a 2 = 7+(s 6).high ∧
  a 3 = 14+2*(s 6).high ∧ a 4 = 10+3*(s 6).high ∧
  a 5 = 2+5*(s 6).high ∧ a 6 = 5+9*(s 6).high ∧
  a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkZeroNineSurvivor (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 2+eta+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1-eta) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1-eta) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1-eta) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def ForkZeroContinuation (s t : Nat → State) (a : Nat → Nat) : Prop :=
  ((s 6).high = 0 ∧ ForkZeroFourColumn s a ∧ ForkZeroFourSurvivor t) ∨
  (ForkZeroNineColumn s a ∧ ForkZeroNineSurvivor t (s 6).high)

private theorem fork_nine_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (_ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d = 4+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+d = 9) :
    l = 7+eta ∧ k = 14+2*eta ∧ j = 10+3*eta ∧ i = 2+5*eta ∧
    h = 5+9*eta ∧ bl = 0 ∧ bk = 1-eta ∧ bj = 1-eta ∧ bi = 1-eta := by
  have hh : h = 5+9*eta := by omega
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 2+5*eta ∧ bi = 1-eta := by
    rcases ec with e0 | e1 <;> omega
  have jc : j = 9 ∨ 10 ≤ j := by omega
  have jj : j = 10+3*eta ∧ bj = 1-eta := by
    rcases jc with j9 | j10
    · have b1 : bj = 1 := by omega
      rw [j9,b1] at ej
      omega
    · have jq : (j+1)/10 = 1 := by omega
      have jm := Nat.mod_add_div (j+1) 10
      have jbm := Nat.mod_add_div (j+bj) 10
      rw [jq] at jm
      rw [qj] at jbm
      rcases ec with e0 | e1 <;> omega
  have kc : k = 9 ∨ 10 ≤ k := by omega
  have kk : k = 14+2*eta ∧ bk = 1-eta := by
    rcases kc with k9 | k10
    · have b1 : bk = 1 := by omega
      rw [k9,b1] at ek
      omega
    · have kq : (k+1)/10 = 1 := by omega
      have km := Nat.mod_add_div (k+1) 10
      have kbm := Nat.mod_add_div (k+bk) 10
      rw [kq] at km
      rw [qk] at kbm
      rcases ec with e0 | e1 <;> omega
  have ll : l = 7+eta ∧ bl = 0 := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,hh,ll.2,kk.2,jj.2,ii.2⟩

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

private theorem six_enters_high_trap
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hs : FourteenNineFork s 0)
    (hb0 : a 10 = 0 ∨ a 10 = 11) (hb1 : b 10 = 0 ∨ b 10 = 11)
    (hg6 : a 7 = 6) : HighTrapped (u 6) (u 7) := by
  rcases hs with ⟨_eta,_p,_l,_k,_j,_i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  have six : a 8 = 14 ∧ a 9 = 5 ∧ (t 7).high = 1 ∧ (t 9).high = 1 := by
    rcases tail with four | six | nine
    · have hfour : a 7 = 4 := four.1
      omega
    · exact six.2
    · have hnine : a 7 = 9 := nine.1
      omega
  obtain ⟨f14,e5,bg1,be1⟩ := six
  have eh : a 6%10+(s 6).delay.toNat = 6 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg6]
      using he0 6 (by decide) (by decide)
  have qh := (ht0 6 (by decide) (by decide)).2.2.2.1
  have bh := (ht0 6 (by decide) (by decide)).2.2.1
  have etaBound := h.2.2.1
  have oldbalance := h.2.2.2
  have oldlow := h.2.1
  have ah : a 6 = 2+9*(s 6).high := by omega
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht0 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 0 := by
    simpa only [hg6,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht0 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht0 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f14,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide))
  have fd := next_delay (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide)) f.1
  have bf := (ht0 8 (by decide) (by decide)).2.2.1
  have fdelay : (t 8).delay.toNat = 4+(t 8).high := by
    rw [f14] at fd
    omega
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht0 9 (by decide) (by decide))).trans e.1
  have el : (t 9).low = 0 := by
    simpa only [e5,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht0 9 (by decide) (by decide))
  have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
  rcases ec with etaZero | etaOne
  · have a2 : a 6 = 2 := by omega
    have hl : (t 6).low = 0 := by
      simpa only [a2,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))
    have hdelay : (t 6).delay.toNat = 2+(t 6).high := by
      rw [a2] at hd
      omega
    exact delay_two_column_forces_high_trap
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      ⟨hg,hl,hdelay⟩ ⟨gg,gl,bg1⟩ ⟨fg,fl,fdelay⟩ ⟨eg,el,be1⟩ hb1
  · have a11 : a 6 = 11 := by omega
    have hsmall : (t 6).delay.toNat ≤ 2 := by
      rw [a11] at hd
      omega
    exact (small_delay_binary_tail_impossible
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      hg hsmall ⟨gg,gl,bg1⟩ ⟨fg,fl,fdelay⟩ ⟨eg,el,be1⟩ hb1).elim

private theorem fork_nine_output_range
    (eta : Nat) (heta : eta ≤ 1) :
    5 ≤ 7+eta ∧ 7+eta ≤ 5+9 := by
  omega

private theorem fork_nine_low_quotients
    (eta : Nat) (heta : eta ≤ 1) :
    (7+eta)/10 = 0 ∧
    (14+2*eta+1)/10 = 1 ∧
    (10+3*eta+1)/10 = 1 ∧
    (2+5*eta)/10 = 0 ∧
    (5+9*eta)/10 = eta := by
  have etaCases : eta = 0 ∨ eta = 1 := by omega
  rcases etaCases with rfl | rfl <;> decide

private theorem fork_nine_p_successor
    (q lo hi d nlo nhi nd eta : Nat)
    (hhi : hi ≤ 1)
    (hold : d+lo = 5+hi)
    (hemit : (q+lo)%10+d = 7+eta)
    (hlow : nlo = (q+lo)/10)
    (hcarry : (q+lo)/10 = hi)
    (hdelay : nd = (q+nhi)%10)
    (hbalance : (q+nhi)%10+(q+lo)/10+5 = 7+eta+nhi) :
    q = 2+eta+9*hi ∧ nlo ≤ 1 ∧ nd+nlo = 2+eta+nhi := by
  have decomposition := Nat.mod_add_div (q+lo) 10
  rw [hcarry] at decomposition
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem fork_nine_h_successor
    (eta b d : Nat) (heta : eta ≤ 1) (hb : b ≤ 1)
    (hd : d = (5+9*eta+b)%10) :
    d+eta = 5+b := by
  have etaCases : eta = 0 ∨ eta = 1 := by omega
  rcases etaCases with rfl | rfl <;> omega

theorem fork_zero_first_nine :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : FourteenNineFork s 0)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    ForkZeroNineColumn s a ∧ ForkZeroNineSurvivor t (s 6).high := by
  intro s t a ht he hs hb hg9
  rcases hs with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+7) (by omega) (by omega))
    g f e hb
  have ninetail : a 8 = 9 ∧ a 9 = 0 ∧
      (t 7).high = 0 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
    rcases tail with four | six | nine
    · have hfour : a 7 = 4 := four.1
      omega
    · have hsix : a 7 = 6 := six.1
      omega
    · exact nine.2
  rcases ninetail with ⟨f9,e0,bg0,bf1,be0⟩
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he 5 (by decide) (by decide)
  have eh : a 6%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg9]
      using he 6 (by decide) (by decide)
  have oldHbalance : (s 6).delay.toNat = 4+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := fork_nine_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (s 6).high (s 6).delay.toNat
    (ht 3 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    (ht 6 (by decide) (by decide)).2.2.1 h.2.2.1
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
  have outputBounds := fork_nine_output_range (s 6).high h.2.2.1
  have balance := bounded_output_balance (a 1) (t 1).high (s 1).low
    (s 1).high (s 1).delay.toNat 5 (a 2)
    (ht 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by simpa only [al] using outputBounds.1)
    (by simpa only [al] using outputBounds.2)
  have pl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pScalar := fork_nine_p_successor
    (a 1) (s 1).low (s 1).high (s 1).delay.toNat
    (t 1).low (t 1).high (t 1).delay.toNat (s 6).high
    p.2.2.1 p.2.2.2 (by simpa only [al] using ep)
    pl balance.1 pd (by simpa only [al] using balance.2)
  have pnext : (t 1).delay.toNat+(t 1).low = 2+(s 6).high+(t 1).high :=
    pScalar.2.2
  have pp : (t 1).low ≤ 1 := pScalar.2.1
  have ap : a 1 = 2+(s 6).high+9*(s 1).high := pScalar.1
  have lowQuotients := fork_nine_low_quotients (s 6).high h.2.2.1
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    simpa only [al,l.2.1,Nat.add_zero,lowQuotients.1]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 1 := by
    simpa only [ak,k.2.1,Nat.add_zero,lowQuotients.2.1]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    simpa only [aj,j.2.1,Nat.add_zero,lowQuotients.2.2.1]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 0 := by
    simpa only [ai,i.2.1,Nat.add_zero,lowQuotients.2.2.2.1]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high := by
    simpa only [ah,h.2.1,Nat.add_zero,lowQuotients.2.2.2.2]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
  have bhi := (ht 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 5+(t 6).high := by
    have hScalar := fork_nine_h_successor
      (s 6).high (t 6).high (t 6).delay.toNat h.2.2.1 bhi
      (by simpa only [ah] using hd)
    simpa only [hl] using hScalar
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 1 := by
    simpa only [hg9,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
  have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
  have fzero : (t 8).delay.toNat = 0 := by simpa [f9,bf1] using fd
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht 9 (by decide) (by decide))).trans e.1
  have elow : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
  have d0 : a 10 = 0 := by
    simpa [emit,e.1,e.2.1,e0,be0] using (he 9 (by decide) (by decide)).symm
  refine ⟨⟨ap,al,ak,aj,ai,ah,hg9,f9,e0,d0⟩,?_⟩
  exact ⟨h.2.2.1,⟨pg,pp,bp,pnext⟩,⟨lg,ll,bl⟩,⟨kg,kl,bk⟩,⟨jg,jl,bj⟩,
    ⟨ig,il,bi⟩,⟨hg,hl,bhi,hnext⟩,⟨gg,gl,bg0⟩,
    ⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩

theorem fork_zero_two_columns_cover :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenNineFork s 0)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (u 6) (u 7) ∨ ForkZeroContinuation s t a := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  have hcases : a 7 = 4 ∨ a 7 = 6 ∨ a 7 = 9 := by
    rcases hs with ⟨_eta,_p,_l,_k,_j,_i,_h,g,f,e⟩
    have z := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
      (fun r => a (r+7))
      (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he0 (r+7) (by omega) (by omega))
      g f e hb0
    rcases z with four | six | nine
    · exact Or.inl four.1
    · exact Or.inr (Or.inl six.1)
    · exact Or.inr (Or.inr nine.1)
  rcases hcases with four | six | nine
  · exact Or.inr (Or.inl (fork_zero_first_four s t a ht0 he0 hs hb0 four))
  · exact Or.inl (six_enters_high_trap s t u a b ht0 he0 ht1 he1 hs hb0 hb1 six)
  · exact Or.inr (Or.inr (fork_zero_first_nine s t a ht0 he0 hs hb0 nine))

theorem physical_fork_zero_two_columns_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenNineFork (fun r => actualState (W r) (q r) j) 0)
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ForkZeroContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) := by
  intro W q j ha hcols hfit hwidthHG hs hb0 hb1
  have z := fork_zero_two_columns_cover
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
    hs hb0 hb1
  have mapHG : ∀ i, i < W 6 → nextColumns (q 6) (W 6) i = q 7 i := by
    intro i hi
    exact (hcols 6 (by decide) i
      (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidthHG)).symm
  rcases z with trappedHG | kept
  · exact ((physical_successor_avoids_high_trap_full
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG mapHG) trappedHG).elim
  · exact kept

#print axioms fork_zero_first_nine
#print axioms fork_zero_two_columns_cover
#print axioms physical_fork_zero_two_columns_cover
end Direct196Overflow.AZeroFourteenNineForkNext
