import P196.Direct196Overflow.AZeroForkBareHighNine
import P196.Direct196Overflow.AZeroLowCarryPropagation
import P196.Direct196Overflow.AZeroFullLowTrap

/-! The PB1 follower after the bare-high G9 exit.
The same second ordinary column excludes the eta-zero upper profile.
Two binary columns leave only a physical low trap or the exact PB4 follower. -/
namespace Direct196Overflow.AZeroForkBareHighNineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkBareHighNine
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroLowCarryPropagation
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroFullLowTrap
set_option autoImplicit false
set_option Elab.async false

def ForkBareHighNineNextColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 4+9*(s 1).high ∧ a 2 = 5 ∧ a 3 = 10 ∧ a 4 = 2 ∧
  a 5 = 6 ∧ a 6 = 13 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkBareHighNineNextFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 4+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

theorem small_delay_upper_high_I_impossible
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (hp : Transition p a p') (hl : Transition l b l')
    (hk : Transition k c k') (hj : Transition j d j')
    (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1) (pd : p.delay.toNat ≤ 4)
    (lg : l.overflow = 0) (ll : l.low = 0) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 1) (kh : k.high = 1)
    (jg : j.overflow = 0) (jl : j.low ≤ 1) (ih : i.high = 1) : False := by
  have nines := small_delay_forces_nines p l k p' l' k' a b c
    hp hl hk hpl hlk pg pd lg ll lh kh
  have c9 := nines.2.1
  have kb := hk.2.2.1
  have kq := hk.2.2.2.1.trans kh
  have kb1 : k'.high = 1 := by omega
  have d0 : d = 0 := by
    simpa only [emit,kg,if_true,kl,c9,kb1,
      Nat.reduceAdd,Nat.reduceMod] using hkj.symm
  have jb := hj.2.2.1
  have jsmall : j'.high < 10 := by omega
  have jlowSmall : j.low < 10 := by omega
  have ej : e = j.low+j'.high := by
    simpa only [emit,jg,if_true,d0,Nat.zero_add,
      Nat.mod_eq_of_lt jlowSmall,Nat.mod_eq_of_lt jsmall] using hji.symm
  have ib := hi.2.2.1
  have iq := hi.2.2.2.1.trans ih
  omega

private theorem small_delay_zero_J_impossible
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (hp : Transition p a p') (hl : Transition l b l')
    (hk : Transition k c k') (hj : Transition j d j')
    (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1) (pd : p.delay.toNat ≤ 4)
    (lg : l.overflow = 0) (ll : l.low = 0) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 1) (kh : k.high = 1)
    (jg : j.overflow = 0) (jl : j.low = 0) (ih : i.high = 1) : False := by
  exact small_delay_upper_high_I_impossible
    p l k j i p' l' k' j' i' a b c d e
    hp hl hk hj hi hpl hlk hkj hji pg pd lg ll lh kg kl kh jg
    (by omega) ih

private theorem next_nine_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (blb : bl ≤ 1) (bkb : bk ≤ 1)
    (bjb : bj ≤ 1) (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 0) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d+1 = 5+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (eh : (h+1)%10+d = 9) :
    l = 4+eta ∧ k = 9+eta ∧ j = 2*eta ∧ i = 1+5*eta ∧
    h = 4+9*eta ∧ bl = 1-eta ∧ bk = 1 ∧ bj = eta ∧ bi = 1-eta := by
  have hh : h = 4+9*eta := by omega
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 1+5*eta ∧ bi = 1-eta := by
    by_cases i9 : i = 9
    · have bi0 : bi = 0 := by omega
      rw [i9,bi0] at ei
      rcases ec with e0 | e1 <;> omega
    · have is : i+1 < 10 := by omega
      have ibs : i+bi < 10 := by omega
      rw [Nat.mod_eq_of_lt is,Nat.mod_eq_of_lt ibs] at ei
      rcases ec with e0 | e1 <;> omega
  have jj : j = 2*eta ∧ bj = eta := by
    by_cases j9 : j = 9
    · have bj0 : bj = 0 := by omega
      rw [j9,bj0] at ej
      rcases ec with e0 | e1 <;> omega
    · have js : j+1 < 10 := by omega
      have jbs : j+bj < 10 := by omega
      rw [Nat.mod_eq_of_lt js,Nat.mod_eq_of_lt jbs] at ej
      rcases ec with e0 | e1 <;> omega
  have kk : k = 9+eta ∧ bk = 1 := by
    have kq : (k+1)/10 = 1 := by omega
    have km := Nat.mod_add_div (k+1) 10
    have kbm := Nat.mod_add_div (k+bk) 10
    rw [kq] at km
    rw [qk] at kbm
    rcases ec with e0 | e1 <;> omega
  have ll : l = 4+eta ∧ bl = 1-eta := by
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

theorem fork_bare_high_nine_first_nine_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat) (phi : Nat)
    (_hphi : phi ≤ 1)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighNineFollower s phi)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    (s 6).high = 1 ∧ ForkBareHighNineNextColumn s a ∧
    ForkBareHighNineNextFollower t ∧ (t 1).low = (s 1).high := by
  intro s t u a b phi hphi ht0 he0 ht1 he1 hs hb0 hg9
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
    · omega
    · omega
    · exact nine.2
  rcases ninetail with ⟨f9,e0,bg0,bf1,be0⟩
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he0 5 (by decide) (by decide)
  have eh : (a 6+1)%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hg9]
      using he0 6 (by decide) (by decide)
  have oldHbalance : (s 6).delay.toNat+1 = 5+(s 6).high := by
    simpa only [h.2.1,Nat.add_zero] using h.2.2.2
  obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := next_nine_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (t 6).high
    (s 6).high (s 6).delay.toNat
    (ht0 3 (by decide) (by decide)).1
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
  have balance := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 1 (a 2)
    (ht0 1 (by decide) (by decide)).1 bp
    (by have plo := p.2.1; omega) qp p.2.2.2 ep (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have plExact : (t 1).low = (s 1).high := pl.trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low =
      3+(s 6).high+(t 1).high := by
    have hh := balance.2
    omega
  have ap : a 1 = 3+(s 6).high+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    have plo := p.2.1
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
  have jl : (t 4).low = 0 := by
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
  have etaOne : (s 6).high = 1 := by
    by_cases hz : (s 6).high = 0
    · have bound : (t 1).delay.toNat ≤ 4 := by omega
      have lhigh : (t 2).high = 1 := by omega
      have ihigh : (t 5).high = 1 := by omega
      exact (small_delay_zero_J_impossible
        (t 1) (t 2) (t 3) (t 4) (t 5) (u 1) (u 2) (u 3) (u 4) (u 5)
        (b 1) (b 2) (b 3) (b 4) (b 5)
        (ht1 1 (by decide) (by decide)) (ht1 2 (by decide) (by decide))
        (ht1 3 (by decide) (by decide)) (ht1 4 (by decide) (by decide))
        (ht1 5 (by decide) (by decide))
        (he1 1 (by decide) (by decide)) (he1 2 (by decide) (by decide))
        (he1 3 (by decide) (by decide)) (he1 4 (by decide) (by decide))
        pg bound lg ll lhigh kg kl bk jg jl ihigh).elim
    · omega
  refine ⟨etaOne,?_,?_,plExact⟩
  · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      hg9,f9,e0,d0⟩
  · exact ⟨⟨pg,by have ph := p.2.2.1; omega,bp,by omega⟩,
      ⟨lg,ll,by omega⟩,⟨kg,kl,bk⟩,⟨jg,jl,by omega⟩,⟨ig,il,by omega⟩,
      ⟨hg,by omega,bhi,hnext⟩,⟨gg,gl,bg0⟩,
      ⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩

theorem fork_bare_high_nine_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat) (phi : Nat)
    (_hphi : phi ≤ 1)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighNineFollower s phi)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    LowTrapped (t 6) (t 7) ∨
    ((s 6).high = 1 ∧ ForkBareHighNineNextColumn s a ∧
    ForkBareHighNineNextFollower t ∧ (t 1).low = (s 1).high) := by
  intro s t u a b phi hphi ht0 he0 ht1 he1 hs hb0 hb1
  have original := hs
  rcases hs with ⟨_p,_l,_k,_j,_i,h,g,f,e⟩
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
    h.1 (by have hl := h.2.1; omega) h.2.2.2 g f e hb0 hb1
  rcases forced with trapped | nine
  · rcases trapped with ⟨_hl,_hh,_a,trap⟩
    exact Or.inl trap
  · exact Or.inr (fork_bare_high_nine_first_nine_two_columns
      s t u a b phi hphi ht0 he0 ht1 he1 original hb0 nine)

theorem physical_fork_bare_high_nine_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j phi : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 7 = W 6+1)
    (_hs : ForkBareHighNineFollower (fun r => actualState (W r) (q r) j) phi)
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 6) (q 6) j).high = 1 ∧
    ForkBareHighNineNextColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkBareHighNineNextFollower
      (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high := by
  intro W q j phi ha hcols hfit hwidthHG hs hb0 hb1
  have hphi : phi ≤ 1 := by
    have lowbit : (actualState (W 1) (q 1) j).low ≤ 1 := by
      simpa only [actualState] using
        carry_bounded (q 1) (W 1) (ha 1 (by decide)).2.2.1 j
          (by have ff := hfit 1 (by decide) (by decide); omega)
    rw [hs.1.2.1] at lowbit
    exact lowbit
  have z := fork_bare_high_nine_two_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    phi hphi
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
    exact (hcols 6 (by decide) i (by
      change i < W 7
      omega)).symm
  rcases z with trapped | kept
  · exact ((physical_successor_avoids_low_trap_growing
      (q 6) (q 7) (W 6) (W 7) (j+1)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG
      (by have ff := hfit 6 (by decide) (by decide); omega)
      mapHG) trapped).elim
  · exact kept

#print axioms Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_first_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.physical_fork_bare_high_nine_two_columns

#print axioms Direct196Overflow.AZeroForkBareHighNineNext.small_delay_upper_high_I_impossible

end Direct196Overflow.AZeroForkBareHighNineNext
