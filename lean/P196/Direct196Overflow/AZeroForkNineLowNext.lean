import P196.Direct196Overflow.AZeroForkNineHighNext

/-! Two original binary columns force the low-L PB6 follower's next
G9 and zero H carry. The second SAME column removes the eta1 candidate. -/
namespace Direct196Overflow.AZeroForkNineLowNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkNineHighNext
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkNineLowColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 1+9*(s 1).high ∧ a 2 = 7 ∧ a 3 = 15 ∧ a 4 = 10 ∧
  a 5 = 2 ∧ a 6 = 4 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkNineOneFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 1+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem small_upper_ports_impossible
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j') (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1) (pd : p.delay.toNat ≤ 2)
    (lg : l.overflow = 0) (ll : l.low = 0) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 1) (kh : k.high = 0)
    (jg : j.overflow = 0) (jl : j.low = 1) (jh : j.high = 1)
    (ih : i.high = 1) : False := by
  have lb := hl.2.2.1
  have kb := hk.2.2.1
  have jb := hj.2.2.1
  have ib := hi.2.2.1
  have lq := hl.2.2.2.1.trans lh
  have kq := hk.2.2.2.1.trans kh
  have jq := hj.2.2.2.1.trans jh
  have iq := hi.2.2.2.1.trans ih
  have pe : b = (a+p.low)%10+p.delay.toNat := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using hpl.symm
  have pm := Nat.mod_lt (a+p.low) (by decide : 0 < 10)
  have b11 : b ≤ 11 := by omega
  have le : c = b%10+(b+l'.high)%10 := by
    simpa only [emit,lg,if_true,ll,Nat.add_zero] using hlk.symm
  have ke : d = (c+1)%10+(c+k'.high)%10 := by
    simpa only [emit,kg,if_true,kl] using hkj.symm
  by_cases b9 : b = 9
  · have lb1 : l'.high = 1 := by omega
    rw [b9,lb1] at le
    have c9 : c = 9 := by omega
    have kb0 : k'.high = 0 := by omega
    rw [c9,kb0] at ke
    have d9 : d = 9 := by omega
    have jb1 : j'.high = 1 := by omega
    have e0 : e = 0 := by
      simpa only [emit,jg,if_true,jl,d9,jb1,Nat.reduceAdd,Nat.reduceMod]
        using hji.symm
    omega
  · have bc : b = 10 ∨ b = 11 := by omega
    have c3 : c ≤ 3 := by rcases bc with b10 | b11 <;> omega
    have cs : c+1 < 10 := by omega
    have cbs : c+k'.high < 10 := by omega
    rw [Nat.mod_eq_of_lt cs,Nat.mod_eq_of_lt cbs] at ke
    omega

private theorem low_nine_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d = 5+eta)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+d = 9) :
    l = 7 ∧ k = 15+eta ∧ j = 10+2*eta ∧ i = 2+4*eta ∧
    h = 4+9*eta ∧ bl = eta ∧ bk = 0 ∧ bj = 1 ∧ bi = eta := by
  have hh : h = 4+9*eta := by omega
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 2+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jc : j = 9 ∨ 10 ≤ j := by omega
  have jj : j = 10+2*eta ∧ bj = 1 := by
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
  have kk : k = 15+eta ∧ bk = 0 := by
    rcases kc with k9 | k10
    · have b1 : bk = 1 := by omega
      rw [k9,b1] at ek
      omega
    · have kq : k/10 = 1 := by omega
      have km := Nat.mod_add_div k 10
      have kbm := Nat.mod_add_div (k+bk) 10
      rw [kq] at km
      rw [qk] at kbm
      rcases ec with e0 | e1 <;> omega
  have ll : l = 7 ∧ bl = eta := by
    by_cases l9 : l = 9
    · have bl0 : bl = 0 := by omega
      rw [l9,bl0] at el
      omega
    · have ls : l+1 < 10 := by omega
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

private theorem low_one_delay_bound (d lo hi : Nat)
    (hbalance : d+lo = 1+hi) (hhi : hi ≤ 1) : d ≤ 2 := by
  omega

theorem fork_nine_low_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkNineLowFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    (s 6).high = 0 ∧ ForkNineLowColumn s a ∧ ForkNineOneFollower t := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have hLow : (s 6).low ≤ 1 := by
    rw [h.2.1]
    decide
  have forced := balance_five_two_columns_trap_or_nine
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => u (r+6))
    (fun r => a (r+6)) (fun r => b (r+6))
    (by intro r hr; exact ht0 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+6) (by omega) (by omega))
    (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he1 (r+6) (by omega) (by omega))
    h.1 hLow h.2.2.2 g f e hb0 hb1
  have hg9 : a 7 = 9 := by
    rcases forced with trapped | nine
    · have oldlow := h.2.1
      have lowone : (s 6).low = 1 := trapped.1
      omega
    · exact nine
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
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he0 5 (by decide) (by decide)
  have eh : a 6%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg9]
      using he0 6 (by decide) (by decide)
  have oldHbalance : (s 6).delay.toNat = 5+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := low_nine_numbers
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
  have balance := bounded_output_balance (a 1) (t 1).high (s 1).low
    (s 1).high (s 1).delay.toNat 6 (a 2)
    (ht0 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low = 1+(t 1).high := by
    have hh := balance.2
    omega
  have pp : (t 1).low ≤ 1 := by
    have hi := p.2.2.1
    have hl := balance.1
    omega
  have ap : a 1 = 1+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht0 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    have hn := next_low (s 2) (t 2) (a 2) (ht0 2 (by decide) (by decide))
    rw [l.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht0 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 1 := by
    have hn := next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
    rw [k.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht0 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    have hn := next_low (s 4) (t 4) (a 4) (ht0 4 (by decide) (by decide))
    rw [j.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht0 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 0 := by
    have hn := next_low (s 5) (t 5) (a 5) (ht0 5 (by decide) (by decide))
    rw [i.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high := by
    have hn := next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))
    rw [h.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have bhi := (ht0 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 4+(t 6).high := by
    have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by
      have etaBound := h.2.2.1
      omega
    rcases ec with etaZero | etaOne <;> omega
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
  have etaZero : (s 6).high = 0 := by
    have eb := h.2.2.1
    by_cases hz : (s 6).high = 0
    · exact hz
    · have hone : (s 6).high = 1 := by omega
      have bound : (t 1).delay.toNat ≤ 2 :=
        low_one_delay_bound (t 1).delay.toNat (t 1).low (t 1).high pnext bp
      have lhigh : (t 2).high = 1 := bl.trans hone
      have ihigh : (t 5).high = 1 := bi.trans hone
      exact (small_upper_ports_impossible
        (t 1) (t 2) (t 3) (t 4) (t 5) (u 1) (u 2) (u 3) (u 4) (u 5)
        (b 1) (b 2) (b 3) (b 4) (b 5)
        (ht1 2 (by decide) (by decide)) (ht1 3 (by decide) (by decide))
        (ht1 4 (by decide) (by decide)) (ht1 5 (by decide) (by decide))
        (he1 1 (by decide) (by decide)) (he1 2 (by decide) (by decide))
        (he1 3 (by decide) (by decide)) (he1 4 (by decide) (by decide))
        pg bound lg ll lhigh kg kl bk jg jl bj ihigh).elim
  refine ⟨etaZero,?_,?_⟩
  · exact ⟨ap,al,
      by simpa only [etaZero,Nat.add_zero] using ak,
      by simpa only [etaZero,Nat.mul_zero,Nat.add_zero] using aj,
      by simpa only [etaZero,Nat.mul_zero,Nat.add_zero] using ai,
      by simpa only [etaZero,Nat.mul_zero,Nat.add_zero] using ah,
      hg9,f9,e0,d0⟩
  · exact ⟨⟨pg,pp,bp,pnext⟩,⟨lg,ll,bl.trans etaZero⟩,⟨kg,kl,bk⟩,
      ⟨jg,jl,bj⟩,⟨ig,il,bi.trans etaZero⟩,⟨hg,hl.trans etaZero,bhi,hnext⟩,
      ⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩

theorem physical_fork_nine_low_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkNineLowFollower (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkNineLowColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkNineOneFollower (fun r => actualState (W r) (q r) (j+1)) := by
  intro W q j ha hcols hfit hs hb hb1
  apply fork_nine_low_two_columns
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
    hs hb hb1

/-- Reuse the existing small-delay upper-port obstruction without a new proof. -/
theorem small_upper_ports_impossible_public
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j') (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1) (pd : p.delay.toNat ≤ 2)
    (lg : l.overflow = 0) (ll : l.low = 0) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 1) (kh : k.high = 0)
    (jg : j.overflow = 0) (jl : j.low = 1) (jh : j.high = 1)
    (ih : i.high = 1) : False :=
  small_upper_ports_impossible p l k j i p' l' k' j' i' a b c d e hl hk hj hi hpl hlk hkj hji pg pd lg ll lh kg kl kh jg jl jh ih

#print axioms Direct196Overflow.AZeroForkNineLowNext.small_upper_ports_impossible_public
#print axioms Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns
#print axioms Direct196Overflow.AZeroForkNineLowNext.physical_fork_nine_low_two_columns
end Direct196Overflow.AZeroForkNineLowNext
