import P196.Direct196Overflow.AZeroForkPB4Four
import P196.Direct196Overflow.AZeroBalanceZeroNext
import P196.Direct196Overflow.AZeroLowGThirdNine

/-! Two SAME ordinary columns after the PB3 first-four follower.
The low-H alternative contradicts its correlated upper rows, including
the legal G9 corner. The surviving branch has two exact input columns. -/
namespace Direct196Overflow.AZeroForkPB3FourNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkPB4Four
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkPB3FourColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 2+9*(s 1).high ∧ a 2 = 5 ∧ a 3 = 10 ∧ a 4 = 2 ∧
  a 5 = 6 ∧ a 6 = 13 ∧ a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

private def FourMiddle (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 1+eta+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high+eta = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = eta) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def ForkPB3FourMiddle (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 2+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def ForkPB3FourNextColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 6+(s 6).high+9*(s 1).high ∧ a 2 = 8+(s 6).high ∧
  a 3 = 17+(s 6).high ∧ a 4 = 16+2*(s 6).high ∧
  a 5 = 12+5*(s 6).high ∧ a 6 = 5+9*(s 6).high ∧
  a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkPB3FourNextFollower (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 6+eta+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high+eta = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = eta) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high+eta = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def ForkPB3FourContinuation (s t u : Nat → State) (a b : Nat → Nat) : Prop :=
  (s 6).high = 1 ∧ ForkPB3FourColumn s a ∧ ForkPB3FourMiddle t ∧
  (t 1).low = (s 1).high ∧ ForkPB3FourNextColumn t b ∧
  ForkPB3FourNextFollower u (t 6).high ∧ (u 1).low = (t 1).high

private theorem first_four_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_ak : k ≤ 18)
    (_blb : bl ≤ 1) (_bkb : bk ≤ 1) (_bjb : bj ≤ 1) (_bib : bi ≤ 1)
    (_eb : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 4+9*eta) :
    l = 4+eta ∧ k = 9+eta ∧ j = 2*eta ∧ i = 2+4*eta ∧
    bl+eta = 1 ∧ bk = 1 ∧ bj = 1 ∧ bi = eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 2+4*eta ∧ bi = eta := by
    have ilt : i < 10 := by omega
    have iblt : i+bi < 10 := by omega
    rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt iblt] at ei
    rcases ec with e0 | e1 <;> omega
  have jn9 : j ≠ 9 := by
    intro hj9
    have bj0 : bj = 0 := by omega
    simp only [hj9,bj0,Nat.reduceAdd,Nat.reduceMod] at ej
    omega
  have jlt : j+1 < 10 := by omega
  have jblt : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jlt,Nat.mod_eq_of_lt jblt] at ej
  have jj : j = 2*eta ∧ bj = 1 := by
    rcases ec with e0 | e1 <;> omega
  have kq : (k+1)/10 = 1 := by omega
  have km := Nat.mod_add_div (k+1) 10
  have kbm := Nat.mod_add_div (k+bk) 10
  rw [kq] at km
  rw [_qk] at kbm
  have kk : k = 9+eta ∧ bk = 1 := by
    rcases ec with e0 | e1 <;> omega
  have llt : l < 10 := by omega
  have lblt : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt llt,Nat.mod_eq_of_lt lblt] at el
  have ll : l = 4+eta ∧ bl+eta = 1 := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,ll.2,kk.2,jj.2,ii.2⟩

private theorem low_middle_H_inputs
    (q b eta d g : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_heta : eta ≤ 1)
    (_hdiv : (q+b)/10 = eta) (_hd : d = 4+eta)
    (_he : q%10+d = g) (_hg : g = 9 ∨ g = 14) :
    q = 5 ∨ q = 9 ∨ q = 14 := by
  by_cases h9 : q = 9
  · exact Or.inr (Or.inl h9)
  · have hqdiv : q/10 = eta := by omega
    have hm := Nat.mod_add_div q 10
    rw [hqdiv] at hm
    rcases _hg with g9 | g14 <;> omega

private theorem low_middle_upper_large
    (l k j i h bl bk bj bi : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18)
    (_blb : bl ≤ 1) (_bkb : bk ≤ 1) (_bjb : bj ≤ 1) (_bib : bi ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (_hh : h = 5 ∨ h = 9 ∨ h = 14) : 17 ≤ l := by
  have ilt : i < 10 := by omega
  have iblt : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt iblt] at ei
  have iv : i = 2 ∨ i = 4 ∨ i = 7 := by
    rcases _hh with h5 | h9 | h14 <;> omega
  have jn9 : j ≠ 9 := by
    intro hj9
    have bj1 : bj = 1 := by omega
    simp only [hj9,bj1,Nat.reduceAdd,Nat.reduceMod] at ej
    omega
  have jq : j/10 = 1 := by omega
  have jm := Nat.mod_add_div j 10
  have jbm := Nat.mod_add_div (j+bj) 10
  rw [jq] at jm
  rw [_qj] at jbm
  have jv : j = 11 ∨ j = 12 ∨ j = 13 := by
    rcases iv with h2 | h4 | h7 <;> omega
  have kq : (k+1)/10 = 1 := by omega
  have km := Nat.mod_add_div (k+1) 10
  have kbm := Nat.mod_add_div (k+bk) 10
  rw [kq] at km
  rw [_qk] at kbm
  have kv : 15 ≤ k ∧ k ≤ 16 := by omega
  have ln9 : l ≠ 9 := by
    intro hl9
    have bl1 : bl = 1 := by omega
    simp only [hl9,bl1,Nat.reduceAdd,Nat.reduceMod] at el
    omega
  have lq : l/10 = 1 := by omega
  have lm := Nat.mod_add_div l 10
  have lbm := Nat.mod_add_div (l+bl) 10
  rw [lq] at lm
  rw [_ql] at lbm
  omega

private theorem second_four_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_blb : bl ≤ 1) (_bkb : bk ≤ 1) (_bjb : bj ≤ 1) (_bib : bi ≤ 1)
    (_eb : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 1)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 5+9*eta) :
    l = 8+eta ∧ k = 17+eta ∧ j = 16+2*eta ∧ i = 12+5*eta ∧
    bl+eta = 1 ∧ bk = 1 ∧ bj = eta ∧ bi+eta = 1 := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have in9 : i ≠ 9 := by
    intro hi9
    have bi1 : bi = 1 := by omega
    simp only [hi9,bi1,Nat.reduceAdd,Nat.reduceMod] at ei
    omega
  have iq : i/10 = 1 := by omega
  have im := Nat.mod_add_div i 10
  have ibm := Nat.mod_add_div (i+bi) 10
  rw [iq] at im
  rw [_qi] at ibm
  have ii : i = 12+5*eta ∧ bi+eta = 1 := by
    rcases ec with e0 | e1 <;> omega
  have jn9 : j ≠ 9 := by
    intro hj9
    have bj1 : bj = 1 := by omega
    simp only [hj9,bj1,Nat.reduceAdd,Nat.reduceMod] at ej
    omega
  have jq : j/10 = 1 := by omega
  have jm := Nat.mod_add_div j 10
  have jbm := Nat.mod_add_div (j+bj) 10
  rw [jq] at jm
  rw [_qj] at jbm
  have jj : j = 16+2*eta ∧ bj = eta := by
    rcases ec with e0 | e1 <;> omega
  have kq : (k+1)/10 = 1 := by omega
  have km := Nat.mod_add_div (k+1) 10
  have kbm := Nat.mod_add_div (k+bk) 10
  rw [kq] at km
  rw [_qk] at kbm
  have kk : k = 17+eta ∧ bk = 1 := by
    rcases ec with e0 | e1 <;> omega
  have llt : l < 10 := by omega
  have lblt : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt llt,Nat.mod_eq_of_lt lblt] at el
  have ll : l = 8+eta ∧ bl+eta = 1 := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,ll.2,kk.2,jj.2,ii.2⟩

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

private theorem first_four_middle
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : ForkPB4FourFollower s) (hb : a 10 = 0 ∨ a 10 = 11)
    (hg4 : a 7 = 4) :
    a 1 = 1+(s 6).high+9*(s 1).high ∧ a 2 = 4+(s 6).high ∧
    a 3 = 9+(s 6).high ∧ a 4 = 2*(s 6).high ∧
    a 5 = 2+4*(s 6).high ∧ a 6 = 4+9*(s 6).high ∧
    a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    FourMiddle t (s 6).high ∧ (t 1).low = (s 1).high := by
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
  have ah : a 6 = 4+9*(s 6).high := by simpa only [hg4] using hin
  change (t 6).overflow = 1 ∧ (t 6).low = (s 6).high ∧
    (t 6).low ≤ 1 ∧ (t 6).high ≤ 1 ∧
    (t 6).delay.toNat+(t 6).low = a 7+(t 6).high at hn
  obtain ⟨htg,htl,_htlo,hth,htb⟩ := hn
  have tail : a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
      ((t 7).overflow = 0 ∧ (t 7).low = 0 ∧ (t 7).high = 1) ∧
      ((t 8).overflow = 1 ∧ (t 8).low = 1 ∧
        (t 8).high = 1 ∧ (t 8).delay.toNat = 0) ∧
      ((t 9).overflow = 0 ∧ (t 9).low = 0 ∧ (t 9).high = 0) := by
    rcases arms with four | seven
    · exact four.2
    · have hg7 : a 7 = 7 := seven.1
      omega
  obtain ⟨f9,e0,d0,gn,fn,en⟩ := tail
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 4+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah]
      using he 5 (by decide) (by decide)
  obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := first_four_numbers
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
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 4+(s 6).high := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,al]
      using he 1 (by decide) (by decide)
  have balance := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 3 (4+(s 6).high)
    (ht 1 (by decide) (by decide)).1 (ht 1 (by decide) (by decide)).2.2.1
    p.2.1 (ht 1 (by decide) (by decide)).2.2.2.1
    p.2.2.2 ep (by omega) (by omega)
  have plow := (next_low (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have pbal : (t 1).delay.toNat+(t 1).low =
      1+(s 6).high+(t 1).high := by
    have hx := balance.2
    omega
  have ap : a 1 = 1+(s 6).high+9*(s 1).high := by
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
  refine ⟨ap,al,ak,aj,ai,ah,hg4,f9,e0,d0,?_,plow⟩
  exact ⟨heta,
    ⟨(next_growth _ _ _ (ht 1 (by decide) (by decide))).trans p.1,
      by have ph := p.2.2.1; omega,
      (ht 1 (by decide) (by decide)).2.2.1,pbal⟩,
    ⟨(next_growth _ _ _ (ht 2 (by decide) (by decide))).trans l.1,llo,bl⟩,
    ⟨(next_growth _ _ _ (ht 3 (by decide) (by decide))).trans k.1,klo,bk⟩,
    ⟨(next_growth _ _ _ (ht 4 (by decide) (by decide))).trans j.1,jlo,bj⟩,
    ⟨(next_growth _ _ _ (ht 5 (by decide) (by decide))).trans i.1,ilo,bi⟩,
    ⟨htg,htl,hth,by simpa only [hg4] using htb⟩,gn,fn,en⟩

private theorem middle_tail
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : FourMiddle s eta) (hb : a 10 = 0 ∨ a 10 = 11) :
    (a 7 = 9 ∨ a 7 = 14) ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    (t 7).high = 1 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
  rcases hs with ⟨_eta,_p,_l,_k,_j,_i,h,g,f,e⟩
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false]
      using he 6 (by decide) (by decide)
  have gmax : a 7 ≤ 14 := by
    have hm := Nat.mod_lt (a 6+(s 6).low) (by decide : 0 < 10)
    have hh := h.2.2.1
    have hb6 := h.2.2.2
    omega
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 8 (by decide) (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  obtain ⟨gc,f9,e0,bg1,bf1,be0⟩ := bounded_zero_one_tail
    (a 7) (a 8) (a 9) (a 10) (t 7).high (t 8).high (t 9).high
    (ht 8 (by decide) (by decide)).1
    (ht 7 (by decide) (by decide)).2.2.1
    (ht 8 (by decide) (by decide)).2.2.1
    (ht 9 (by decide) (by decide)).2.2.1 gmax
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2)
    ((ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1)
    ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2)
    eg ef ee hb
  exact ⟨gc,f9,e0,by simpa [e0,be0] using ee.symm,bg1,bf1,be0⟩

private theorem low_middle_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : FourMiddle s 0) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  have gc := (middle_tail s t a 0 ht he hs hb).1
  rcases hs with ⟨_eta,p,l,k,j,i,h,_g,_f,_e⟩
  have eh : a 6%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have ah := low_middle_H_inputs (a 6) (t 6).high (s 6).high
    (s 6).delay.toNat (a 7)
    (ht 6 (by decide) (by decide)).1 (ht 6 (by decide) (by decide)).2.2.1
    h.2.2.1 (ht 6 (by decide) (by decide)).2.2.2.1
    (by simpa only [h.2.1,Nat.add_zero] using h.2.2.2) eh gc
  have ll := low_middle_upper_large
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).1 (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    (by have hx := (ht 2 (by decide) (by decide)).2.2.2.1
        have hl := l.2.2
        omega)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (by simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
          using he 2 (by decide) (by decide))
    (by simpa only [emit,k.1,if_true,k.2.1]
          using he 3 (by decide) (by decide))
    (by simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
          using he 4 (by decide) (by decide))
    (by simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
          using he 5 (by decide) (by decide)) ah
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have pm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  have pb := p.2.2.2
  have ph := p.2.2.1
  omega

private theorem high_middle_next
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : FourMiddle s 1) (hb : a 10 = 0 ∨ a 10 = 11) :
    ForkPB3FourNextColumn s a ∧ ForkPB3FourNextFollower t (s 6).high ∧
    (t 1).low = (s 1).high := by
  obtain ⟨gc,f9,e0,d0,bg1,bf1,be0⟩ := middle_tail s t a 1 ht he hs hb
  rcases hs with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have heta := h.2.2.1
  have eh : (a 6+1)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1]
      using he 6 (by decide) (by decide)
  have g9 : a 7 = 9 := by
    have hm := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
    have hb6 := h.2.2.2
    have hl6 := h.2.1
    rcases gc with nine | fourteen
    · exact nine
    · omega
  have hn := bounded_output_balance
    (a 6) (t 6).high 1 (s 6).high (s 6).delay.toNat 4 9
    (ht 6 (by decide) (by decide)).1 (ht 6 (by decide) (by decide)).2.2.1
    (by decide) (ht 6 (by decide) (by decide)).2.2.2.1
    (by simpa only [h.2.1] using h.2.2.2)
    (by simpa only [g9] using eh) (by decide) (by decide)
  have ah : a 6 = 5+9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+1) 10
    rw [hn.1] at hm
    have hb6 := h.2.2.2
    have hl6 := h.2.1
    omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1]
      using he 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 5+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah]
      using he 5 (by decide) (by decide)
  obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := second_four_numbers
    (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 3 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
    (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 heta
    (by have hx := (ht 2 (by decide) (by decide)).2.2.2.1
        have hl := l.2.2
        omega)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 8+(s 6).high := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,al]
      using he 1 (by decide) (by decide)
  have pn := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 2 (8+(s 6).high)
    (ht 1 (by decide) (by decide)).1 (ht 1 (by decide) (by decide)).2.2.1
    p.2.1 (ht 1 (by decide) (by decide)).2.2.2.1
    (by simpa only [Nat.reduceAdd] using p.2.2.2) ep (by omega) (by omega)
  have plow := (next_low (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans pn.1
  have pd := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have pb : (t 1).delay.toNat+(t 1).low =
      6+(s 6).high+(t 1).high := by
    have hx := pn.2
    omega
  have ap : a 1 = 6+(s 6).high+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [pn.1] at hm
    have bp := p.2.2.2
    omega
  have hlq : (t 6).low = (a 6+1)/10 := by
    simpa only [h.2.1] using
      next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have hlow : (t 6).low = (s 6).high := hlq.trans hn.1
  have hd := next_delay (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide)) h.1
  have hbal : (t 6).delay.toNat+(t 6).low = 5+(t 6).high := by
    have hx := hn.2
    omega
  have llo : (t 2).low = 0 := by
    have hx := next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
    rw [l.2.1] at hx
    omega
  have klo : (t 3).low = 1 := by
    have hx := next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
    rw [k.2.1] at hx
    omega
  have jlo : (t 4).low = 1 := by
    have hx := next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
    rw [j.2.1] at hx
    omega
  have ilo : (t 5).low = 1 := by
    have hx := next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
    rw [i.2.1] at hx
    omega
  have glo : (t 7).low = 0 := by
    simpa only [g9,g.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 7) (t 7) (a 7) (ht 7 (by decide) (by decide))
  have flo : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
  have fd : (t 8).delay.toNat = 0 := by
    simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod] using
      next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
  have elo : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 9) (t 9) (a 9) (ht 9 (by decide) (by decide))
  refine ⟨⟨ap,al,ak,aj,ai,ah,g9,f9,e0,d0⟩,?_,plow⟩
  exact ⟨heta,
    ⟨(next_growth _ _ _ (ht 1 (by decide) (by decide))).trans p.1,
      by have ph := p.2.2.1; omega,
      (ht 1 (by decide) (by decide)).2.2.1,pb⟩,
    ⟨(next_growth _ _ _ (ht 2 (by decide) (by decide))).trans l.1,llo,bl⟩,
    ⟨(next_growth _ _ _ (ht 3 (by decide) (by decide))).trans k.1,klo,bk⟩,
    ⟨(next_growth _ _ _ (ht 4 (by decide) (by decide))).trans j.1,jlo,bj⟩,
    ⟨(next_growth _ _ _ (ht 5 (by decide) (by decide))).trans i.1,ilo,bi⟩,
    ⟨(next_growth _ _ _ (ht 6 (by decide) (by decide))).trans h.1,hlow,
      (ht 6 (by decide) (by decide)).2.2.1,hbal⟩,
    ⟨(next_growth _ _ _ (ht 7 (by decide) (by decide))).trans g.1,glo,bg1⟩,
    ⟨(next_growth _ _ _ (ht 8 (by decide) (by decide))).trans f.1,flo,bf1,fd⟩,
    ⟨(next_growth _ _ _ (ht 9 (by decide) (by decide))).trans e.1,elo,be0⟩⟩

theorem fork_pb3_four_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkPB4FourFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg4 : a 7 = 4),
    ForkPB3FourContinuation s t u a b := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1 hg4
  obtain ⟨ap,al,ak,aj,ai,ah,ag,af,ae,ad,mid,plow⟩ :=
    first_four_middle s t a ht0 he0 hs hb0 hg4
  have etaBound : (s 6).high ≤ 1 := mid.1
  have etaOne : (s 6).high = 1 := by
    by_cases hz : (s 6).high = 0
    · have mz : FourMiddle t 0 := by simpa only [hz] using mid
      exact (low_middle_binary_impossible t u b ht1 he1 mz hb1).elim
    · omega
  have middle : FourMiddle t 1 := by simpa only [etaOne] using mid
  obtain ⟨nextcol,nextprof,nextlow⟩ :=
    high_middle_next t u b ht1 he1 middle hb1
  have publicMiddle : ForkPB3FourMiddle t := by
    rcases middle with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
    exact ⟨⟨p.1,p.2.1,p.2.2.1,by simpa only [Nat.reduceAdd] using p.2.2.2⟩,
      ⟨l.1,l.2.1,by have hl := l.2.2; omega⟩,k,j,i,h,g,f,e⟩
  exact ⟨etaOne,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,ag,af,ae,ad⟩,
    publicMiddle,plow,nextcol,nextprof,nextlow⟩

theorem physical_fork_pb3_four_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkPB4FourFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hg4 : q 7 j = 4),
    ForkPB3FourContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => q r j) (fun r => q r (j+1)) := by
  intro W q j ha hcols hfit hs hb0 hb1 hg4
  exact fork_pb3_four_two_columns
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

#print axioms Direct196Overflow.AZeroForkPB3FourNext.fork_pb3_four_two_columns
#print axioms Direct196Overflow.AZeroForkPB3FourNext.physical_fork_pb3_four_two_columns

end Direct196Overflow.AZeroForkPB3FourNext
