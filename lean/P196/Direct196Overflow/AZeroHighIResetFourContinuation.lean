import P196.Direct196Overflow.AZeroHighIResetNext
import P196.Direct196Overflow.AZeroLowGThirdNine

/-!
The direct G4 reset has a forced next G9 column. Its upper
successor is correlated by the SAME current H.high bit.
Both values of that bit and all original row maps are retained.
-/
namespace Direct196Overflow.AZeroHighIResetFourContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroLowHUpperFour
open Direct196Overflow.AZeroHighIResetNext
open Direct196Overflow.AZeroLowGThirdNine
set_option autoImplicit false
set_option Elab.async false

private def FourSuccessor (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).delay.toNat+1 = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)


def FourFollower (s : Nat → State) (eta : Nat) : Prop :=
  eta ≤ 1 ∧
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 3+eta+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high+eta = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = eta) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high+eta = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high+eta = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)


private theorem four_upper_numbers
    (l k j i h bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_heta : eta ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (_hh : h = 5+9*eta) :
    l = 9+eta ∧ k = eta ∧ j = 3*eta ∧ i = 2+5*eta ∧
    bl+eta = 1 ∧ bk = eta ∧ bj+eta = 1 ∧ bi+eta = 1 := by
  have il : i < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt ilb] at ei
  have hv : eta = 0 ∨ eta = 1 := by omega
  have iv : i = 2+5*eta ∧ bi+eta = 1 := by
    rcases hv with h0 | h1 <;> omega
  have jn9 : j ≠ 9 := by
    intro hj9
    have bj0 : bj = 0 := by omega
    simp only [hj9,bj0,Nat.reduceAdd,Nat.reduceMod] at ej
    omega
  have jl1 : j+1 < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl1,Nat.mod_eq_of_lt jlb] at ej
  have jv : j = 3*eta ∧ bj+eta = 1 := by
    rcases hv with h0 | h1 <;> omega
  have kl : k < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl,Nat.mod_eq_of_lt klb] at ek
  have kv : k = eta ∧ bk = eta := by
    rcases hv with h0 | h1 <;> omega
  have ld : (l+1)/10 = 1 := by omega
  have lr1 := Nat.mod_add_div (l+1) 10
  have lr2 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lr1
  rw [_ql] at lr2
  have lv : l = 9+eta ∧ bl+eta = 1 := by
    rcases hv with h0 | h1 <;> omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩



private theorem four_balance_cancel_six (d l eta b : Nat)
    (_h : d+l+6 = 9+eta+b) : d+l = 3+eta+b := by omega

private theorem four_balance_cancel_four (d l b : Nat)
    (_h : d+l+4 = 9+b) : d+l = 5+b := by omega

private theorem four_successor_low_quotients (eta : Nat) (_heta : eta ≤ 1) :
    (9+eta+1)/10 = 1 ∧ (eta+0)/10 = 0 ∧
    (3*eta+1)/10 = 0 ∧ (2+5*eta+0)/10 = 0 := by omega


private theorem four_successor_numbers
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FourSuccessor s) (hb : a 10 = 0 ∨ a 10 = 11) :
    (s 1).high ≤ 1 ∧ (s 6).high ≤ 1 ∧
    a 1 = 3+(s 6).high+9*(s 1).high ∧
    a 2 = 9+(s 6).high ∧ a 3 = (s 6).high ∧
    a 4 = 3*(s 6).high ∧ a 5 = 2+5*(s 6).high ∧
    a 6 = 5+9*(s 6).high ∧ a 7 = 9 ∧ a 8 = 9 ∧
    a 9 = 0 ∧ a 10 = 0 ∧
    (t 2).high+(s 6).high = 1 ∧ (t 3).high = (s 6).high ∧
    (t 4).high+(s 6).high = 1 ∧ (t 5).high+(s 6).high = 1 ∧
    (t 7).high = 1 ∧ (t 8).high = 1 ∧ (t 9).high = 0 ∧
    ((a 1+(s 1).low)/10 = (s 1).high ∧
      (a 1+(t 1).high)%10+(a 1+(s 1).low)/10+6 =
        9+(s 6).high+(t 1).high) ∧
    ((a 6+1)/10 = (s 6).high ∧
      (a 6+(t 6).high)%10+(a 6+1)/10+4 = 9+(t 6).high) := by
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hr hrl => (ht r hr hrl).1
  have bit : ∀ r, 1 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hr hrl => (ht r hr hrl).2.2.1
  have heta : (s 6).high ≤ 1 := by
    have hc := cap 6 (by decide) (by decide)
    have hb6 := bit 6 (by decide) (by decide)
    have hq := (ht 6 (by decide) (by decide)).2.2.2.1
    omega
  have eh : (a 6+1)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1]
      using he 6 (by decide) (by decide)
  have gmax : a 7 ≤ 13 := by
    have hm := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
    have hb6 := h.2.2
    omega
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,
      f.2.2.2,Nat.add_zero] using he 8 (by decide) (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  obtain ⟨gc,f9,e0,bg1,bf1,be0⟩ := bounded_zero_one_tail
    (a 7) (a 8) (a 9) (a 10) (t 7).high (t 8).high (t 9).high
    (cap 8 (by decide) (by decide))
    (bit 7 (by decide) (by decide)) (bit 8 (by decide) (by decide))
    (bit 9 (by decide) (by decide)) (by omega)
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2)
    ((ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1)
    ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2)
    eg ef ee hb
  have g9 : a 7 = 9 := by omega
  have d0 : a 10 = 0 := by simpa [e0,be0] using ee.symm
  have hnum := bounded_output_balance
    (a 6) (t 6).high 1 (s 6).high (s 6).delay.toNat 4 9
    (cap 6 (by decide) (by decide)) (bit 6 (by decide) (by decide))
    (by decide) (ht 6 (by decide) (by decide)).2.2.2.1
    h.2.2 (by simpa only [g9] using eh) (by decide) (by decide)
  have hinput : a 6 = 5+9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+1) 10
    rw [hnum.1] at hm
    have bh := h.2.2
    omega

  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  obtain ⟨lv,kv,jv,iv,bl,bk,bj,bi⟩ := four_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (cap 2 (by decide) (by decide)) (cap 3 (by decide) (by decide))
    (cap 4 (by decide) (by decide)) (cap 5 (by decide) (by decide))
    (bit 2 (by decide) (by decide)) (bit 3 (by decide) (by decide))
    (bit 4 (by decide) (by decide)) (bit 5 (by decide) (by decide)) heta
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei hinput
  have pem : (a 1+(s 1).low)%10+(s 1).delay.toNat = 9+(s 6).high := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,lv]
      using he 1 (by decide) (by decide)
  have pnum := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat
    6 (9+(s 6).high)
    (cap 1 (by decide) (by decide)) (bit 1 (by decide) (by decide)) pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb pem (by omega) (by omega)
  have pinput : a 1 = 3+(s 6).high+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [pnum.1] at hm
    omega
  exact ⟨ph,heta,pinput,lv,kv,jv,iv,hinput,g9,f9,e0,d0,
    bl,bk,bj,bi,bg1,bf1,be0,pnum,hnum⟩


private theorem four_successor_ports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (hp : FourSuccessor s) (heta : (s 6).high ≤ 1)
    (lv : a 2 = 9+(s 6).high) (kv : a 3 = (s 6).high)
    (jv : a 4 = 3*(s 6).high) (iv : a 5 = 2+5*(s 6).high)
    (g9 : a 7 = 9) (f9 : a 8 = 9) (e0 : a 9 = 0)
    (bl : (t 2).high+(s 6).high = 1) (bk : (t 3).high = (s 6).high)
    (bj : (t 4).high+(s 6).high = 1) (bi : (t 5).high+(s 6).high = 1)
    (bg1 : (t 7).high = 1) (bf1 : (t 8).high = 1) (be0 : (t 9).high = 0)
    (pnum : (a 1+(s 1).low)/10 = (s 1).high ∧
      (a 1+(t 1).high)%10+(a 1+(s 1).low)/10+6 =
        9+(s 6).high+(t 1).high)
    (hnum : (a 6+1)/10 = (s 6).high ∧
      (a 6+(t 6).high)%10+(a 6+1)/10+4 = 9+(t 6).high) :
    FourFollower t (s 6).high := by
  rcases hp with ⟨pg,_pl,ph,_pb,l,k,j,i,h,g,f,e⟩
  have bit : ∀ r, 1 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hr hrl => (ht r hr hrl).2.2.1
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow := by
    intro r hr hrl
    have hx := congrArg State.overflow (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, 1 ≤ r → r < 10 → (t r).low = (a r+(s r).low)/10 := by
    intro r hr hrl
    have hx := congrArg State.low (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nd : ∀ r, 1 ≤ r → r < 10 → (s r).overflow = 1 →
      (t r).delay.toNat = (a r+(t r).high)%10 := by
    intro r hr hrl ho
    have hx := congrArg (fun v : State => v.delay.toNat) (ht r hr hrl).2.2.2.2
    simpa [nextState,ho] using hx

  have plow : (t 1).low = (s 1).high :=
    (nl 1 (by decide) (by decide)).trans pnum.1
  have ptransport : (t 1).delay.toNat+(t 1).low+6 =
      9+(s 6).high+(t 1).high := by
    rw [nd 1 (by decide) (by decide) pg,nl 1 (by decide) (by decide)]
    exact pnum.2
  have pbal : (t 1).delay.toNat+(t 1).low =
      3+(s 6).high+(t 1).high :=
    four_balance_cancel_six _ _ _ _ ptransport
  have hlowq : (t 6).low = (a 6+1)/10 := by
    simpa only [h.2.1] using nl 6 (by decide) (by decide)
  have hlow : (t 6).low = (s 6).high := hlowq.trans hnum.1
  have htransport : (t 6).delay.toNat+(t 6).low+4 = 9+(t 6).high := by
    rw [nd 6 (by decide) (by decide) h.1,hlowq]
    exact hnum.2
  have hbal : (t 6).delay.toNat+(t 6).low = 5+(t 6).high :=
    four_balance_cancel_four _ _ _ htransport
  obtain ⟨lq,kq,jq,iq⟩ := four_successor_low_quotients (s 6).high heta
  have llo : (t 2).low = 1 := by
    have hx := nl 2 (by decide) (by decide)
    rw [l.2.1,lv] at hx
    exact hx.trans lq
  have klo : (t 3).low = 0 := by
    have hx := nl 3 (by decide) (by decide)
    rw [k.2.1,kv] at hx
    exact hx.trans kq
  have jlo : (t 4).low = 0 := by
    have hx := nl 4 (by decide) (by decide)
    rw [j.2.1,jv] at hx
    exact hx.trans jq
  have ilo : (t 5).low = 0 := by
    have hx := nl 5 (by decide) (by decide)
    rw [i.2.1,iv] at hx
    exact hx.trans iq
  have glo : (t 7).low = 0 := by
    simpa only [g9,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 7 (by decide) (by decide)
  have flo : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 8 (by decide) (by decide)
  have fd : (t 8).delay.toNat = 0 := by
    simpa [f9,bf1] using nd 8 (by decide) (by decide) f.1
  have elo : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 9 (by decide) (by decide)
  exact ⟨heta,
    ⟨(no 1 (by decide) (by decide)).trans pg,by rw [plow]; exact ph,
      bit 1 (by decide) (by decide),pbal⟩,
    ⟨(no 2 (by decide) (by decide)).trans l.1,llo,bl⟩,
    ⟨(no 3 (by decide) (by decide)).trans k.1,klo,bk⟩,
    ⟨(no 4 (by decide) (by decide)).trans j.1,jlo,bj⟩,
    ⟨(no 5 (by decide) (by decide)).trans i.1,ilo,bi⟩,
    ⟨(no 6 (by decide) (by decide)).trans h.1,hlow,
      bit 6 (by decide) (by decide),hbal⟩,
    ⟨(no 7 (by decide) (by decide)).trans g.1,glo,bg1⟩,
    ⟨(no 8 (by decide) (by decide)).trans f.1,flo,bf1,fd⟩,
    ⟨(no 9 (by decide) (by decide)).trans e.1,elo,be0⟩⟩

private theorem four_successor_next
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FourSuccessor s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 1 = 3+(s 6).high+9*(s 1).high ∧
    a 2 = 9+(s 6).high ∧ a 3 = (s 6).high ∧
    a 4 = 3*(s 6).high ∧ a 5 = 2+5*(s 6).high ∧
    a 6 = 5+9*(s 6).high ∧ a 7 = 9 ∧ a 8 = 9 ∧
    a 9 = 0 ∧ a 10 = 0 ∧ FourFollower t (s 6).high := by
  obtain ⟨_ph,heta,pinput,lv,kv,jv,iv,hinput,g9,f9,e0,d0,
    bl,bk,bj,bi,bg1,bf1,be0,pnum,hnum⟩ :=
      four_successor_numbers s t a ht he hp hb
  refine ⟨pinput,lv,kv,jv,iv,hinput,g9,f9,e0,d0,?_⟩
  exact four_successor_ports s t a ht hp heta lv kv jv iv g9 f9 e0
    bl bk bj bi bg1 bf1 be0 pnum hnum


theorem high_I_reset_four_two_column_continuation :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : HighIReset s) (_hg : a 7 = 4)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    b 1 = 3+(t 6).high+9*(t 1).high ∧
    b 2 = 9+(t 6).high ∧ b 3 = (t 6).high ∧
    b 4 = 3*(t 6).high ∧ b 5 = 2+5*(t 6).high ∧
    b 6 = 5+9*(t 6).high ∧ b 7 = 9 ∧ b 8 = 9 ∧
    b 9 = 0 ∧ b 10 = 0 ∧ FourFollower u (t 6).high
 := by
  intro s t u a b ht he htn hen hp hg hb hbn
  have sh : (s 6).high = 1 := by
    rcases hp with ⟨_,_,_,_,_,_,_,_,h,_,_,_⟩
    exact h.2.2.1
  obtain ⟨_pi,_li,_ki,_ji,pt,lt,kt,z,arms⟩ :=
    high_I_reset_binary_next_cases s t a ht he hp hb
  rcases arms with ⟨_i6,_h13,_g4,j4,i4⟩ | ⟨_i7,_h16,g7,_j7,_i7p⟩
  · obtain ⟨ptg,_ptlo,ptl,pth,ptb⟩ := pt
    obtain ⟨_hin,hnext,zcases⟩ := z
    obtain ⟨htg,htlo,_htl,_hth,htb⟩ := hnext
    have hl1 : (t 6).low = 1 := htlo.trans sh
    have hbal : (t 6).delay.toNat+1 = 4+(t 6).high := by
      have hx : (t 6).delay.toNat+(t 6).low = a 7+(t 6).high := htb
      simpa only [hl1,hg] using hx
    rcases zcases with four | seven
    · obtain ⟨_g,_f,_e,_d,gn,fn,en⟩ := four
      have next : FourSuccessor t :=
        ⟨ptg,ptl,pth,ptb,lt,kt,j4,i4,⟨htg,hl1,hbal⟩,gn,fn,en⟩
      exact four_successor_next t u b htn hen next hbn
    · have g7 : a 7 = 7 := seven.1
      omega
  · omega


theorem physical_high_I_reset_four_two_column_continuation :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hg : q 7 j = 4)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    q 1 (j+1) = 3+(actualState (W 6) (q 6) (j+1)).high+
      9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 9+(actualState (W 6) (q 6) (j+1)).high ∧
    q 3 (j+1) = (actualState (W 6) (q 6) (j+1)).high ∧
    q 4 (j+1) = 3*(actualState (W 6) (q 6) (j+1)).high ∧
    q 5 (j+1) = 2+5*(actualState (W 6) (q 6) (j+1)).high ∧
    q 6 (j+1) = 5+9*(actualState (W 6) (q 6) (j+1)).high ∧
    q 7 (j+1) = 9 ∧ q 8 (j+1) = 9 ∧
    q 9 (j+1) = 0 ∧ q 10 (j+1) = 0 ∧
    FourFollower (fun r => actualState (W r) (q r) (j+2))
      (actualState (W 6) (q 6) (j+1)).high
 := by
  intro W q j ha hcols hfit hp hg hb hbn
  apply high_I_reset_four_two_column_continuation
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1)) ?_ ?_ ?_ ?_ hp hg hb hbn
  · intro r hr hrl
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j
      (by have hh := hfit r hr (by omega); omega)
  · intro r hr hrl
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
      (by have hh := hfit r hr (by omega); omega)).trans
        (hcols r hrl j
          (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm
  · intro r hr hrl
    simpa only [Nat.add_assoc,Nat.reduceAdd]
      using actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
        (hfit r hr (by omega))
  · intro r hr hrl
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
        (hfit r hr (by omega))).trans
        (hcols r hrl (j+1) (hfit (r+1) (by omega) (by omega))).symm

#print axioms high_I_reset_four_two_column_continuation
#print axioms physical_high_I_reset_four_two_column_continuation
end Direct196Overflow.AZeroHighIResetFourContinuation
