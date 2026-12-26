import P196.Direct196Overflow.AZeroZeroDelayFourteen
import P196.Direct196Overflow.AZeroBalanceZeroNext
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
Two original columns resolve the low-I branch of the G4 continuation
of FourteenSurvivor into the existing physical high trap. The I9
branch and its exact successor remain explicit.
-/
namespace Direct196Overflow.AZeroFourteenFourNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroActualDualTrap
set_option autoImplicit false
set_option Elab.async false

def FourteenFourColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 3+9*(s 1).high ∧ a 2 = 8 ∧ a 3 = 16 ∧ a 4 = 14 ∧
  a 5 = 9 ∧ a 6 = 9 ∧ a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def FourteenFourSurvivor (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 3+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).high = 1 ∧ (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private def LowFourFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 2+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).high = 1 ∧ (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem high_one_numbers (q b z : Nat)
    (cap : q ≤ 18) (bit : b ≤ 1) (hq : (q+b)/10 = 1)
    (he : (q+1)%10+(q+b)%10 = z) (hz : 0 < z) :
    10 ≤ q ∧ 2*q+1+b = z+20 := by
  have hc : q = 9 ∨ 10 ≤ q := by omega
  rcases hc with q9 | q10
  · have b1 : b = 1 := by omega
    rw [q9,b1] at he
    omega
  · have hlow : (q+1)/10 = 1 := by omega
    have hm := Nat.mod_add_div (q+1) 10
    have hb := Nat.mod_add_div (q+b) 10
    rw [hlow] at hm
    rw [hq] at hb
    exact ⟨q10,by omega⟩

private theorem first_four_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (ah : h ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d+1 = 4+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (eh : (h+1)%10+d = 4) :
    eta = 1 ∧ h = 9 ∧ bh = 1 ∧
    ((l = 7 ∧ k = 15 ∧ j = 11 ∧ i = 4 ∧
      bl = 1 ∧ bk = 0 ∧ bj = 1 ∧ bi = 0) ∨
     (l = 8 ∧ k = 16 ∧ j = 14 ∧ i = 9 ∧
      bl = 0 ∧ bk = 1 ∧ bj = 0 ∧ bi = 0)) := by
  have ip : i = 9 ∨ i ≤ 8 := by omega
  have hp : 0 < h := by
    rcases ip with i9 | i8
    · have b0 : bi = 0 := by omega
      rw [i9,b0] at ei
      omega
    · omega
  have etaOne : eta = 1 := by omega
  have h9 : h = 9 := by omega
  have bh1 : bh = 1 := by omega
  have ic : i = 4 ∨ i = 9 := by omega
  have jnums := high_one_numbers j bj i aj bjb qj ej (by omega)
  have knums := high_one_numbers k bk j ak bkb qk ek (by omega)
  refine ⟨etaOne,h9,bh1,?_⟩
  rcases ic with i4 | i9
  · left
    have jj : j = 11 ∧ bj = 1 := by omega
    have kk : k = 15 ∧ bk = 0 := by omega
    exact ⟨by omega,kk.1,jj.1,i4,by omega,kk.2,jj.2,by omega⟩
  · right
    have jj : j = 14 ∧ bj = 0 := by omega
    have kk : k = 16 ∧ bk = 1 := by omega
    exact ⟨by omega,kk.1,jj.1,i9,by omega,kk.2,jj.2,by omega⟩

private theorem low_four_upper_numbers
    (l k j i h bl bk bj bi : Nat)
    (al : l ≤ 18) (aj : j ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (hh : h = 13 ∨ h = 16) :
    (l = 12 ∧ bl = 1) ∨ (l = 13 ∧ bl = 0) := by
  have ip : (i = 6 ∧ bi = 1) ∨ (i = 8 ∧ bi = 0) := by
    rcases hh with h13 | h16 <;> omega
  have jnums := high_one_numbers j bj i aj bjb qj ej (by rcases ip with z | z <;> omega)
  have jk : (j = 12 ∧ k = 5) ∨ (j = 13 ∧ k = 6) := by
    rcases ip with z | z
    · have jj : j = 12 := by omega
      have kk : k = 5 := by omega
      exact Or.inl ⟨jj,kk⟩
    · have jj : j = 13 := by omega
      have kk : k = 6 := by omega
      exact Or.inr ⟨jj,kk⟩
  have lc : l = 9 ∨ 10 ≤ l := by omega
  rcases lc with l9 | l10
  · have b1 : bl = 1 := by omega
    rw [l9,b1] at el
    rcases jk with z | z <;> omega
  · have lq : l/10 = 1 := by omega
    have lm := Nat.mod_add_div l 10
    have lbm := Nat.mod_add_div (l+bl) 10
    rw [lq] at lm
    rw [ql] at lbm
    rcases jk with z | z
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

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

private theorem low_four_follower_enters_trap
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : LowFourFollower s) (hb : a 10 = 0 ∨ a 10 = 11) :
    HighTrapped (t 1) (t 2) := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have z := balance_zero_binary_tail_next_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+6) (by omega) (by omega))
    h.1 (by rw [h.2.1]; decide)
    (by simp only [h.2.1,h.2.2.1,h.2.2.2,Nat.zero_add])
    g f e hb
  have hin : a 6 = a 7+9*(s 6).high := z.1
  have hh : a 6 = 13 ∨ a 6 = 16 := by
    rcases z.2.2 with four | seven
    · have g4 : a 7 = 4 := four.1
      left
      rw [g4,h.2.2.1] at hin
      exact hin
    · have g7 : a 7 = 7 := seven.1
      right
      rw [g7,h.2.2.1] at hin
      exact hin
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
  have lower := low_four_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei hh
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have modmax := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  have pb := p.2.2.2
  have phb := p.2.2.1
  have dmax : (s 1).delay.toNat ≤ 3 := by omega
  have l12 : a 2 = 12 ∧ (t 2).high = 1 := by
    rcases lower with z | z
    · exact z
    · omega
  have pdelay : (s 1).delay.toNat = 3 := by omega
  have plo : (s 1).low = 0 := by omega
  have phi : (s 1).high = 1 := by omega
  have qp := (ht 1 (by decide) (by decide)).2.2.2.1.trans phi
  have apb := (ht 1 (by decide) (by decide)).1
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have ap9 : a 1 = 9 := by rw [plo] at ep; omega
  have bp1 : (t 1).high = 1 := by omega
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pl : (t 1).low = 0 := by
    simpa only [ap9,plo,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pd : (t 1).delay.toNat = 0 := by
    simpa only [ap9,bp1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  exact ⟨pg,pl,bp1,pd,l12.2⟩

private theorem first_four_successor
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : FourteenSurvivor s) (hb : a 10 = 0 ∨ a 10 = 11)
    (hg4 : a 7 = 4) :
    (s 6).high = 1 ∧
    (LowFourFollower t ∨ (FourteenFourColumn s a ∧ FourteenFourSurvivor t)) := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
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
    · omega
    · omega
  rcases fourtail with ⟨f9,e0,bg0,bf1,be0⟩
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 5 (by decide) (by decide)
  have eh : (a 6+1)%10+(s 6).delay.toNat = 4 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,hg4]
      using he 6 (by decide) (by decide)
  obtain ⟨etaOne,ah9,bh1,upper⟩ := first_four_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (s 6).high (s 6).delay.toNat
    (ht 3 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    (ht 6 (by decide) (by decide)).2.2.1 h.2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (ht 6 (by decide) (by decide)).2.2.2.1 h.2.2.2 el ek ej ei eh
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have qp := (ht 1 (by decide) (by decide)).2.2.2.1
  have balance := bounded_output_balance (a 1) (t 1).high (s 1).low
    (s 1).high (s 1).delay.toNat 5 (a 2)
    (ht 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by rcases upper with z | z <;> omega)
    (by rcases upper with z | z <;> omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low+5 = a 2+(t 1).high := by
    have hh := balance.2
    omega
  have pp : (t 1).low ≤ 1 := by
    have oldhi := p.2.2.1
    have hq := balance.1
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht 2 (by decide) (by decide))).trans l.1
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht 3 (by decide) (by decide))).trans k.1
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht 4 (by decide) (by decide))).trans j.1
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht 5 (by decide) (by decide))).trans i.1
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht 7 (by decide) (by decide))).trans g.1
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht 8 (by decide) (by decide))).trans f.1
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht 9 (by decide) (by decide))).trans e.1
  have hl : (t 6).low = 1 := by
    simpa only [ah9,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have hd : (t 6).delay.toNat = 0 := by
    simpa only [ah9,bh1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
  have gl : (t 7).low = 0 := by
    simpa only [hg4,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
  have fl : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
  have fd : (t 8).delay.toNat = 0 := by
    simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
  have elow : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
  have d0 : a 10 = 0 := by
    simpa [emit,e.1,e.2.1,e0,be0] using (he 9 (by decide) (by decide)).symm
  refine ⟨etaOne,?_⟩
  rcases upper with low | high
  · obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := low
    have ll : (t 2).low = 0 := by
      simpa only [al,l.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    have kl : (t 3).low = 1 := by
      simpa only [ak,k.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    have jl : (t 4).low = 1 := by
      simpa only [aj,j.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    have il : (t 5).low = 0 := by
      simpa only [ai,i.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
    exact Or.inl ⟨⟨pg,pp,bp,by omega⟩,⟨lg,ll,bl⟩,⟨kg,kl,bk⟩,
      ⟨jg,jl,bj⟩,⟨ig,il,bi⟩,⟨hg,hl,bh1,hd⟩,⟨gg,gl,bg0⟩,
      ⟨fg,fl,bf1,fd⟩,⟨eg,elow,be0⟩⟩
  · obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := high
    have ll : (t 2).low = 0 := by
      simpa only [al,l.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    have kl : (t 3).low = 1 := by
      simpa only [ak,k.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    have jl : (t 4).low = 1 := by
      simpa only [aj,j.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    have il : (t 5).low = 1 := by
      simpa only [ai,i.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
    have ap : a 1 = 3+9*(s 1).high := by
      have hm := Nat.mod_add_div (a 1+(s 1).low) 10
      rw [balance.1] at hm
      have oldbalance := p.2.2.2
      omega
    exact Or.inr ⟨⟨ap,al,ak,aj,ai,ah9,hg4,f9,e0,d0⟩,
      ⟨⟨pg,pp,bp,by omega⟩,⟨lg,ll,bl⟩,⟨kg,kl,bk⟩,⟨jg,jl,bj⟩,
        ⟨ig,il,bi⟩,⟨hg,hl,bh1,hd⟩,⟨gg,gl,bg0⟩,
        ⟨fg,fl,bf1,fd⟩,⟨eg,elow,be0⟩⟩⟩

theorem fourteen_survivor_four_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenSurvivor s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg4 : a 7 = 4),
    (s 6).high = 1 ∧
    (HighTrapped (u 1) (u 2) ∨ (FourteenFourColumn s a ∧ FourteenFourSurvivor t)) := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1 hg4
  obtain ⟨etaOne,z⟩ := first_four_successor s t a ht0 he0 hs hb0 hg4
  refine ⟨etaOne,?_⟩
  rcases z with low | high
  · exact Or.inl (low_four_follower_enters_trap t u b ht1 he1 low hb1)
  · exact Or.inr high

theorem physical_fourteen_survivor_four_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidth : W 1 ≤ W 2) (_hroom : 2*(j+2) ≤ W 1)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11) (_hg4 : q 7 j = 4),
    (actualState (W 6) (q 6) j).high = 1 ∧
    FourteenFourColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    FourteenFourSurvivor (fun r => actualState (W r) (q r) (j+1)) := by
  intro W q j ha hcols hfit hwidth hroom hs hb0 hb1 hg4
  have z := fourteen_survivor_four_two_columns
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
    hs hb0 hb1 hg4
  have hmap : ∀ i, i < W 1 → nextColumns (q 1) (W 1) i = q 2 i := by
    intro i hi
    exact (hcols 1 (by decide) i
      (by change i < W 2; exact Nat.lt_of_lt_of_le hi hwidth)).symm
  obtain ⟨etaOne,hcase⟩ := z
  rcases hcase with trapped | high
  · exact ((physical_successor_avoids_high_trap
      (q 1) (q 2) (W 1) (W 2) (j+2)
      (ha 1 (by decide)) (ha 2 (by decide)) hwidth hroom hmap) trapped).elim
  · exact ⟨etaOne,high⟩

#print axioms fourteen_survivor_four_two_columns
#print axioms physical_fourteen_survivor_four_two_columns
end Direct196Overflow.AZeroFourteenFourNext
