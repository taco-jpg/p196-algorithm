import P196.Direct196Overflow.AZeroForkNineLowNext

/-! The PB1 follower's G9 exit. The next SAME binary column removes
the high-H alternative. The earlier proposed shorter-control witness was
incorrect and is preserved only in the immutable failed checkpoint. -/
namespace Direct196Overflow.AZeroForkOneNineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkNineLowNext
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkOneNineColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 1+(s 6).high+9*(s 1).high ∧ a 2 = 2+(s 6).high ∧
  a 3 = 4+2*(s 6).high ∧ a 4 = 10+3*(s 6).high ∧
  a 5 = 2+5*(s 6).high ∧ a 6 = 5+9*(s 6).high ∧
  a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkOneNineFollower (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 1+eta+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1-eta) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1-eta) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1-eta) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)


private theorem one_nine_numbers
    (l k j i h bl bk bj bi bh eta d : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (_ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (bhb : bh ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (qh : (h+bh)/10 = eta) (hd : d = 4+eta)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (eh : h%10+d = 9) :
    l = 2+eta ∧ k = 4+2*eta ∧ j = 10+3*eta ∧ i = 2+5*eta ∧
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
  have kk : k = 4+2*eta ∧ bk = 1-eta := by
    by_cases k9 : k = 9
    · have b0 : bk = 0 := by omega
      rw [k9,b0] at ek
      omega
    · have ks : k+1 < 10 := by omega
      have kbs : k+bk < 10 := by omega
      rw [Nat.mod_eq_of_lt ks,Nat.mod_eq_of_lt kbs] at ek
      rcases ec with e0 | e1 <;> omega
  have ll : l = 2+eta ∧ bl = 0 := by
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


private theorem h_next_balance
    (eta b d l : Nat)
    (he : eta=0 ∨ eta=1) (hb : b≤1)
    (hd : d=(5+9*eta+b)%10) (hl : l=eta) :
    d+l=5+b := by
  rcases he with rfl | rfl <;> omega


theorem fork_one_first_nine :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : ForkNineOneFollower s)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    ForkOneNineColumn s a ∧ ForkOneNineFollower t (s 6).high := by
  intro s t a ht he hs hb hg9
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have etaBound := h.2.2.1
  have etaCases : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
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
    · have forced : a 7 = 4 := four.1
      exact False.elim ((by decide : (9 : Nat) ≠ 4) (hg9.symm.trans forced))
    · have forced : a 7 = 6 := six.1
      exact False.elim ((by decide : (9 : Nat) ≠ 6) (hg9.symm.trans forced))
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
  obtain ⟨al,ak,aj,ai,ah,bl,bk,bj,bi⟩ := one_nine_numbers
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
  have balance := bounded_output_balance (a 1) (t 1).high (s 1).low
    (s 1).high (s 1).delay.toNat 1 (a 2)
    (ht 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low = 1+(s 6).high+(t 1).high := by
    have hh := balance.2
    omega
  have pp : (t 1).low ≤ 1 := by
    rw [pl,balance.1]
    exact p.2.2.1
  have ap : a 1 = 1+(s 6).high+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    have hn := next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    rcases etaCases with etaZero | etaOne
    · simpa [l.2.1,al,etaZero] using hn
    · simpa [l.2.1,al,etaOne] using hn
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 0 := by
    have hn := next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    rcases etaCases with etaZero | etaOne
    · simpa [k.2.1,ak,etaZero] using hn
    · simpa [k.2.1,ak,etaOne] using hn
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    have hn := next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    rcases etaCases with etaZero | etaOne
    · simpa [j.2.1,aj,etaZero] using hn
    · simpa [j.2.1,aj,etaOne] using hn
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 0 := by
    have hn := next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
    rcases etaCases with etaZero | etaOne
    · simpa [i.2.1,ai,etaZero] using hn
    · simpa [i.2.1,ai,etaOne] using hn
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high := by
    have hn := next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
    rcases etaCases with etaZero | etaOne
    · simpa [h.2.1,ah,etaZero] using hn
    · simpa [h.2.1,ah,etaOne] using hn
  have hd := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
  have bhi := (ht 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 5+(t 6).high :=
    h_next_balance (s 6).high (t 6).high (t 6).delay.toNat (t 6).low
      etaCases bhi (by simpa only [ah] using hd) hl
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


private theorem upper_small_output_forces_zero
    (l k j i h bl bk bj bi : Nat)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 0) (qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (hh : h = 1 ∨ h = 4 ∨ h = 9 ∨ h = 10 ∨ h = 13) : l = 0 := by
  have ls : l < 10 := by omega
  have lbs : l+bl < 10 := by omega
  have ks : k < 10 := by omega
  have kbs : k+bk < 10 := by omega
  have ism : i < 10 := by omega
  have ibs : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt lbs] at el
  rw [Nat.mod_eq_of_lt ks,Nat.mod_eq_of_lt kbs] at ek
  rw [Nat.mod_eq_of_lt ism,Nat.mod_eq_of_lt ibs] at ei
  by_cases j9 : j = 9
  · have bj0 : bj = 0 := by omega
    rw [j9,bj0] at ej
    rcases hh with h1 | h4 | h9 | h10 | h13 <;> omega
  · have js : j+1 < 10 := by omega
    have jbs : j+bj < 10 := by omega
    rw [Nat.mod_eq_of_lt js,Nat.mod_eq_of_lt jbs] at ej
    rcases hh with h1 | h4 | h9 | h10 | h13 <;> omega

private theorem high_follower_one_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : ForkOneNineFollower s 1)
    (hb0 : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hs with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  have gs : a 7 = 4 ∨ a 7 = 6 ∨ a 7 = 9 := by
    rcases tail with four | six | nine
    · exact Or.inl four.1
    · exact Or.inr (Or.inl six.1)
    · exact Or.inr (Or.inr nine.1)
  have eh : (a 6+1)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1]
      using he0 6 (by decide) (by decide)
  have hq := (ht0 6 (by decide) (by decide)).2.2.2.1
  have hbit := (ht0 6 (by decide) (by decide)).2.2.1
  have hold := h.2.2.1
  have hbal := h.2.2.2
  have hlo := h.2.1
  have hc : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
  have hinputs : a 6 = 1 ∨ a 6 = 4 ∨ a 6 = 9 ∨ a 6 = 10 ∨ a 6 = 13 := by
    rcases gs with g4 | g6 | g9 <;> rcases hc with h0 | h1 <;> omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1]
      using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he0 5 (by decide) (by decide)
  have lzero := upper_small_output_forces_zero
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht0 2 (by decide) (by decide)).2.2.1
    (ht0 3 (by decide) (by decide)).2.2.1
    (ht0 4 (by decide) (by decide)).2.2.1
    (ht0 5 (by decide) (by decide)).2.2.1
    ((ht0 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht0 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht0 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht0 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei hinputs
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he0 1 (by decide) (by decide)
  have pb := p.2.2.2
  have pl := p.2.1
  omega

theorem fork_one_first_nine_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkNineOneFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg9 : a 7 = 9),
    (s 6).high = 0 ∧ ForkOneNineColumn s a ∧ ForkOneNineFollower t 0 := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1 hg9
  obtain ⟨column,follower⟩ := fork_one_first_nine s t a ht0 he0 hs hb0 hg9
  have bound := follower.1
  have etaZero : (s 6).high = 0 := by
    by_cases hz : (s 6).high = 0
    · exact hz
    · have ho : (s 6).high = 1 := by omega
      have one : ForkOneNineFollower t 1 := by simpa only [ho] using follower
      exact (high_follower_one_binary_impossible t u b ht1 he1 one hb1).elim
  exact ⟨etaZero,column,by simpa only [etaZero] using follower⟩

theorem physical_fork_one_first_nine_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkNineOneFollower (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkOneNineColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkOneNineFollower (fun r => actualState (W r) (q r) (j+1)) 0 := by
  intro W q j ha hcols hfit hs hb hg9
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 2 → ∀ r, 1 ≤ r → r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr hr10
    have fit := hfit r hr (by omega)
    simpa only [s,a,Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+c) (by omega)
  have he : ∀ c, c < 2 → ∀ r, 1 ≤ r → r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr hr10
    have fit := hfit r hr (by omega)
    have fitn := hfit (r+1) (by omega) (by omega)
    simpa only [s,a,Nat.add_assoc] using
      (actual_emit_full (W r) (q r) (ha r (by omega)) (j+c) (by omega)).trans
        (hcols r hr10 (j+c) (by omega)).symm
  have result := fork_one_first_nine_two_columns
    (s 0) (s 1) (s 2) (a 0) (a 1)
    (ht 0 (by decide)) (he 0 (by decide))
    (ht 1 (by decide)) (he 1 (by decide))
    hs (hb 0 (by decide)) (hb 1 (by decide)) hg9
  simpa only [s,a,Nat.add_zero,Nat.reduceAdd] using result

#print axioms Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine
#print axioms Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine_two_columns
#print axioms Direct196Overflow.AZeroForkOneNineNext.physical_fork_one_first_nine_two_columns
end Direct196Overflow.AZeroForkOneNineNext
