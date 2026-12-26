import P196.Direct196Overflow.AZeroForkBareNext
import P196.Direct196Overflow.AZeroForkNineLowNext
import P196.Direct196Overflow.AZeroNineBalance

/-! Conditional G9 continuation of the PB8 bare-high follower.
The second SAME ordinary column excludes eta0; no second binary premise. -/
namespace Direct196Overflow.AZeroForkBareHighNine
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkBareNext
open Direct196Overflow.AZeroBalanceFiveExit
set_option autoImplicit false
set_option Elab.async false

def ForkBareHighNineColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 1+9*(s 1).high ∧ a 2 = 9 ∧ a 3 = 18 ∧ a 4 = 18 ∧
  a 5 = 17 ∧ a 6 = 14 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkBareHighNineFollower (s : Nat → State) (phi : Nat) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = phi ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 1+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem bare_high_nine_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (_aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (qh : (h+bh)/10 = eta) (hd : d+1 = 4+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : (h+1)%10+d = 9) :
    l = 8+eta ∧ k = 17+eta ∧ j = 15+3*eta ∧ i = 12+5*eta ∧
    h = 5+9*eta ∧ bl = 1-eta ∧ bk = eta ∧
    bj = 1-eta ∧ bi = 1-eta := by
  have hh : h = 5+9*eta := by omega
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 12+5*eta ∧ bi = 1-eta := by
    by_cases i9 : i = 9
    · have bi1 : bi = 1 := by omega
      rw [i9,bi1] at ei
      rcases ec with e0 | e1 <;> omega
    · have iq : i/10 = 1 := by omega
      have im := Nat.mod_add_div i 10
      have ibm := Nat.mod_add_div (i+bi) 10
      rw [iq] at im
      rw [qi] at ibm
      rcases ec with e0 | e1 <;> omega
  have jj : j = 15+3*eta ∧ bj = 1-eta := by
    have jq : (j+1)/10 = 1 := by omega
    have jm := Nat.mod_add_div (j+1) 10
    have jbm := Nat.mod_add_div (j+bj) 10
    rw [jq] at jm
    rw [qj] at jbm
    rcases ec with e0 | e1 <;> omega
  have kk : k = 17+eta ∧ bk = eta := by
    have kq : (k+1)/10 = 1 := by omega
    have km := Nat.mod_add_div (k+1) 10
    have kbm := Nat.mod_add_div (k+bk) 10
    rw [kq] at km
    rw [qk] at kbm
    rcases ec with e0 | e1 <;> omega
  have ll : l = 8+eta ∧ bl = 1-eta := by
    have ls : l < 10 := by omega
    have lbs : l+bl < 10 := by omega
    rw [Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt lbs] at el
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

private theorem bare_high_output_bounds
    (y eta : Nat) (_heta : eta ≤ 1) (_hy : y = 8+eta) :
    8 ≤ y ∧ y ≤ 8+9 ∧ (eta = 0 ∨ eta = 1) := by
  refine ⟨by omega,by omega,?_⟩
  omega

private theorem bare_high_p_numbers
    (x lo hi d y eta b nd nl : Nat)
    (_balance : d+lo = 8+hi)
    (_emission : (x+lo)%10+d = y)
    (_value : y = 8+eta)
    (quotient : (x+lo)/10 = hi)
    (_nextLow : nl = (x+lo)/10)
    (_nextDelay : nd = (x+b)%10)
    (_nextBalance : (x+b)%10+(x+lo)/10+8 = y+b)
    (_nextBit : b ≤ 1) :
    x = eta+9*hi ∧ nd+nl = eta+b ∧ (eta = 0 → nd ≤ 2) := by
  have split := Nat.mod_add_div (x+lo) 10
  rw [quotient] at split
  have input : x = eta+9*hi := by omega
  have balanced : nd+nl = eta+b := by omega
  refine ⟨input,balanced,?_⟩
  intro zero
  omega

private theorem bare_high_successor_lows
    (eta : Nat) (_heta : eta ≤ 1) :
    (8+eta)/10 = 0 ∧ (17+eta+1)/10 = 1 ∧
    (15+3*eta+1)/10 = 1 ∧ (12+5*eta)/10 = 1 ∧
    (5+9*eta+1)/10 = eta := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one
  · subst eta
    decide
  · subst eta
    decide

private theorem bare_high_h_successor_balance
    (eta b : Nat) (_heta : eta ≤ 1) (_hb : b ≤ 1) :
    (5+9*eta+b)%10+eta = 5+b := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one <;> omega

theorem fork_bare_high_first_nine_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighFollower s) (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hg9 : a 7 = 9),
    (s 6).high = 1 ∧ ForkBareHighNineColumn s a ∧
    ForkBareHighNineFollower t (s 1).high := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hg9
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have etaBound := h.2.2.1
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  have ninetail : a 8 = 9 ∧ a 9 = 0 ∧
      (t 7).high = 0 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
    rcases tail with four | six | nine
    · have g4 : a 7 = 4 := four.1
      omega
    · have g6 : a 7 = 6 := six.1
      omega
    · exact nine.2
  rcases ninetail with ⟨f9,e0,bg0,bf1,be0⟩
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he0 5 (by decide) (by decide)
  have eh : (a 6+1)%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg9]
      using he0 6 (by decide) (by decide)
  have oldHbalance : (s 6).delay.toNat+1 = 4+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := bare_high_nine_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (s 6).high (s 6).delay.toNat
    (ht0 3 (by decide) (by decide)).1 (ht0 4 (by decide) (by decide)).1
    (ht0 5 (by decide) (by decide)).1
    (ht0 2 (by decide) (by decide)).2.2.1
    (ht0 3 (by decide) (by decide)).2.2.1
    (ht0 4 (by decide) (by decide)).2.2.1
    (ht0 5 (by decide) (by decide)).2.2.1
    (ht0 6 (by decide) (by decide)).2.2.1 h.2.2.1
    ((ht0 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht0 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht0 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht0 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (ht0 6 (by decide) (by decide)).2.2.2.1 oldHbalance el ek ej ei eh
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he0 1 (by decide) (by decide)
  have bp := (ht0 1 (by decide) (by decide)).2.2.1
  have qp := (ht0 1 (by decide) (by decide)).2.2.2.1
  have outputBounds := bare_high_output_bounds (a 2) (s 6).high etaBound al
  have balance := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 8 (a 2)
    (ht0 1 (by decide) (by decide)).1 bp
    (by simpa only [p.2.1] using (Nat.le_refl 1))
    qp p.2.2.2 ep outputBounds.1 outputBounds.2.1
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have plExact : (t 1).low = (s 1).high := pl.trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  obtain ⟨ap,pnext,pzeroBound⟩ := bare_high_p_numbers
    (a 1) (s 1).low (s 1).high (s 1).delay.toNat (a 2) (s 6).high
    (t 1).high (t 1).delay.toNat (t 1).low
    p.2.2.2 ep al balance.1 pl pd balance.2 bp
  obtain ⟨lq,kq,jq,iq,hq⟩ := bare_high_successor_lows (s 6).high etaBound
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht0 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    have hn := next_low (s 2) (t 2) (a 2) (ht0 2 (by decide) (by decide))
    rw [al,l.2.1,Nat.add_zero] at hn
    exact hn.trans lq
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht0 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 1 := by
    have hn := next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
    rw [ak,k.2.1] at hn
    exact hn.trans kq
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht0 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    have hn := next_low (s 4) (t 4) (a 4) (ht0 4 (by decide) (by decide))
    rw [aj,j.2.1] at hn
    exact hn.trans jq
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht0 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 1 := by
    have hn := next_low (s 5) (t 5) (a 5) (ht0 5 (by decide) (by decide))
    rw [ai,i.2.1,Nat.add_zero] at hn
    exact hn.trans iq
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high := by
    have hn := next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))
    rw [ah,h.2.1] at hn
    exact hn.trans hq
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have bhi := (ht0 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 5+(t 6).high := by
    rw [hl,hd,ah]
    exact bare_high_h_successor_balance (s 6).high (t 6).high etaBound bhi
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht0 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 1 := by
    simpa only [hg9,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht0 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht0 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide))
  have fd := next_delay (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide)) f.1
  have fzero : (t 8).delay.toNat = 0 := by simpa [f9,bf1] using fd
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht0 9 (by decide) (by decide))).trans e.1
  have elow : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht0 9 (by decide) (by decide))
  have d0 : a 10 = 0 := by
    simpa [emit,e.1,e.2.1,e0,be0] using (he0 9 (by decide) (by decide)).symm
  have etaOne : (s 6).high = 1 := by
    by_cases hz : (s 6).high = 0
    · have bound : (t 1).delay.toNat ≤ 2 := pzeroBound hz
      have lhigh : (t 2).high = 1 := by simpa only [hz] using bl
      have khigh : (t 3).high = 0 := bk.trans hz
      have jhigh : (t 4).high = 1 := by simpa only [hz] using bj
      have ihigh : (t 5).high = 1 := by simpa only [hz] using bi
      exact (Direct196Overflow.AZeroForkNineLowNext.small_upper_ports_impossible_public
        (t 1) (t 2) (t 3) (t 4) (t 5) (u 1) (u 2) (u 3) (u 4) (u 5)
        (b 1) (b 2) (b 3) (b 4) (b 5)
        (ht1 2 (by decide) (by decide)) (ht1 3 (by decide) (by decide))
        (ht1 4 (by decide) (by decide)) (ht1 5 (by decide) (by decide))
        (he1 1 (by decide) (by decide)) (he1 2 (by decide) (by decide))
        (he1 3 (by decide) (by decide)) (he1 4 (by decide) (by decide))
        pg bound lg ll lhigh kg kl khigh jg jl jhigh ihigh).elim
    · rcases outputBounds.2.2 with zero | one
      · exact False.elim (hz zero)
      · exact one
  refine ⟨etaOne,?_,?_⟩
  · exact ⟨by simpa only [etaOne] using ap,
      by simpa only [etaOne] using al,
      by simpa only [etaOne] using ak,
      by simpa only [etaOne] using aj,
      by simpa only [etaOne] using ai,
      by simpa only [etaOne] using ah,hg9,f9,e0,d0⟩
  · exact ⟨⟨pg,plExact,bp,by simpa only [etaOne] using pnext⟩,
      ⟨lg,ll,by simpa only [etaOne] using bl⟩,
      ⟨kg,kl,bk.trans etaOne⟩,
      ⟨jg,jl,by simpa only [etaOne] using bj⟩,
      ⟨ig,il,by simpa only [etaOne] using bi⟩,
      ⟨hg,hl.trans etaOne,bhi,hnext⟩,⟨gg,gl,bg0⟩,
      ⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩

theorem physical_fork_bare_high_first_nine_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkBareHighFollower (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 1 ∧
    ForkBareHighNineColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkBareHighNineFollower (fun r => actualState (W r) (q r) (j+1))
      (actualState (W 1) (q 1) j).high := by
  intro W q j ha hcols hfit hs hb hg9
  apply fork_bare_high_first_nine_two_columns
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
    hs hb hg9

#print axioms Direct196Overflow.AZeroForkBareHighNine.fork_bare_high_first_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNine.physical_fork_bare_high_first_nine_two_columns
end Direct196Overflow.AZeroForkBareHighNine
