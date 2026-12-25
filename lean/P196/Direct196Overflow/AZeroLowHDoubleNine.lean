import P196.Direct196Overflow.AZeroLowHUpperNine

/-!
Two original G9 columns transport the complete fifth upper profile.
The intermediate tuple is shared. The result has two upper balance9
arms; only one arm is the separately reviewed UpperNine profile.
-/
namespace Direct196Overflow.AZeroLowHDoubleNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

def FifthPorts (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 4+(s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = 1 ∧ (s 5).high ≤ 1 ∧
    (s 5).delay.toNat = 3+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

private def FirstNine (eta : Nat) (s : Nat → State) : Prop :=
  eta ≤ 1 ∧
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 2+(s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = eta) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = eta) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = eta ∧ (s 5).high ≤ 1 ∧
    (s 5).delay.toNat+(s 5).low = 5+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

/-- The second balance9 arm is retained, not excluded. -/
def UpperOne (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 9+(s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = 1 ∧ (s 5).high ≤ 1 ∧
    (s 5).delay.toNat = 3+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

private theorem next_low (s t : State) (a : Nat) (ht : Transition s a t) :
    t.low = (a+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (a : Nat) (ht : Transition s a t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (a : Nat)
    (ht : Transition s a t) (hg : s.overflow = 1) :
    t.delay.toNat = (a+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem next_nongrowth (s t : State) (a l h : Nat)
    (ht : Transition s a t) (hg : s.overflow = 0)
    (hl : (a+s.low)/10 = l) (hh : t.high = h) :
    t.overflow = 0 ∧ t.low = l ∧ t.high = h :=
  ⟨(next_overflow s t a ht).trans hg,
    (next_low s t a ht).trans hl,hh⟩

private theorem growing_balance (s t : State) (a B y : Nat)
    (ht : Transition s a t) (he : emit s a t.high = y)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hb : s.delay.toNat+s.low = B+s.high) (hBy : B ≤ y) (hyB : y ≤ B+9) :
    t.low = s.high ∧ t.delay.toNat+t.low+B = y+t.high := by
  have hem : (a+s.low)%10+s.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have x := bounded_output_balance a t.high s.low s.high s.delay.toNat B y
    ht.1 ht.2.2.1 hl ht.2.2.2.1 hb hem hBy hyB
  refine ⟨(next_low s t a ht).trans x.1,?_⟩
  rw [next_delay s t a ht hg,next_low s t a ht]
  exact x.2

private theorem first_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 5+9*eta) :
    l = 6 ∧ k = 13+eta ∧ j = 6+2*eta ∧ i = 12+4*eta ∧
      bl = eta ∧ bk = 0 ∧ bj = 0 ∧ bi = eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have idiv : (i+1)/10 = 1 := by omega
  have ir1 := Nat.mod_add_div (i+1) 10
  have ir2 := Nat.mod_add_div (i+bi) 10
  rw [idiv] at ir1
  rw [_qi] at ir2
  have il : 2*i+bi = 24+9*eta := by omega
  have iv : i = 12+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jlt : j+bj < 10 := by omega
  have jl0 : j < 10 := by omega
  rw [Nat.mod_eq_of_lt jl0,Nat.mod_eq_of_lt jlt] at ej
  have jv : j = 6+2*eta ∧ bj = 0 := by
    rcases ec with e0 | e1 <;> omega
  have kn9 : k ≠ 9 := by
    intro k9
    have b1 : bk = 1 := by omega
    simp only [k9,b1,Nat.reduceAdd,Nat.reduceMod] at ek
    rcases ec with e0 | e1 <;> omega
  have kd : k/10 = 1 := by omega
  have kr1 := Nat.mod_add_div k 10
  have kr2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at kr1
  rw [_qk] at kr2
  have kv : k = 13+eta ∧ bk = 0 := by
    rcases ec with e0 | e1 <;> omega
  have ln9 : l ≠ 9 := by
    intro l9
    have b0 : bl = 0 := by omega
    simp only [l9,b0,Nat.reduceAdd,Nat.reduceMod] at el
    rcases ec with e0 | e1 <;> omega
  have ll1 : l+1 < 10 := by omega
  have llb : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt ll1,Nat.mod_eq_of_lt llb] at el
  have lv : l = 6 ∧ bl = eta := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩

private theorem zero_first_impossible
    (l k j i bl bk bj bi theta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_theta : theta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 4+9*theta)
    (_lpos : 1 ≤ l) : False := by
  have ec : theta = 0 ∨ theta = 1 := by omega
  have in9 : i ≠ 9 := by
    intro i9
    have b0 : bi = 0 := by omega
    simp only [i9,b0,Nat.reduceAdd,Nat.reduceMod] at ei
    rcases ec with e0 | e1 <;> omega
  have il1 : i+1 < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il1,Nat.mod_eq_of_lt ilb] at ei
  have iv : i = 1+5*theta := by
    rcases ec with e0 | e1 <;> omega
  have jl0 : j < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl0,Nat.mod_eq_of_lt jlb] at ej
  have jv : j = 3*theta := by
    rcases ec with e0 | e1 <;> omega
  have kn9 : k ≠ 9 := by
    intro k9
    have b0 : bk = 0 := by omega
    simp only [k9,b0,Nat.reduceAdd,Nat.reduceMod] at ek
    rcases ec with e0 | e1 <;> omega
  have kl1 : k+1 < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl1,Nat.mod_eq_of_lt klb] at ek
  have ll0 : l < 10 := by omega
  have llb : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt ll0,Nat.mod_eq_of_lt llb] at el
  rcases ec with e0 | e1 <;> omega

private theorem one_first_numbers
    (l k j i bl bk bj bi theta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_theta : theta ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 1)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 4+9*theta) :
    l = 11 ∧ k = 2+theta ∧ j = 5+3*theta ∧ i = 11+5*theta ∧
      bl = theta ∧ bk = theta ∧ bj+theta = 1 ∧ bi+theta = 1 := by
  have ec : theta = 0 ∨ theta = 1 := by omega
  have id : (i+1)/10 = 1 := by omega
  have ir1 := Nat.mod_add_div (i+1) 10
  have ir2 := Nat.mod_add_div (i+bi) 10
  rw [id] at ir1
  rw [_qi] at ir2
  have iv : i = 11+5*theta ∧ bi+theta = 1 := by
    rcases ec with e0 | e1 <;> omega
  have jl0 : j < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl0,Nat.mod_eq_of_lt jlb] at ej
  have jv : j = 5+3*theta ∧ bj+theta = 1 := by
    rcases ec with e0 | e1 <;> omega
  have kn9 : k ≠ 9 := by
    intro k9
    have b0 : bk = 0 := by omega
    simp only [k9,b0,Nat.reduceAdd,Nat.reduceMod] at ek
    rcases ec with e0 | e1 <;> omega
  have kl1 : k+1 < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl1,Nat.mod_eq_of_lt klb] at ek
  have kv : k = 2+theta ∧ bk = theta := by
    rcases ec with e0 | e1 <;> omega
  have ln9 : l ≠ 9 := by
    intro l9
    have b1 : bl = 1 := by omega
    simp only [l9,b1,Nat.reduceAdd,Nat.reduceMod] at el
    rcases ec with e0 | e1 <;> omega
  have ld : l/10 = 1 := by omega
  have lr1 := Nat.mod_add_div l 10
  have lr2 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lr1
  rw [_ql] at lr2
  have lv : l = 11 ∧ bl = theta := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩

private theorem first_nine
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FifthPorts s) (hg : a 6 = 9) (hb : a 9 = 0 ∨ a 9 = 11) :
    FirstNine (s 5).high t := by
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have heta := h.2.2.1
  have hlow := h.2.1
  have hdelay := h.2.2.2
  have hbal : (s 5).delay.toNat+(s 5).low = 4+(s 5).high := by omega
  have hs := growth_nine_complements_balance (s 5) (t 5) (a 5) 4
    (ht 5 (by decide)) ((he 5 (by decide)).trans hg)
    h.1 (by simpa only [hlow] using (Nat.le_refl 1)) (by decide) (by decide) hbal
  have vh : a 5 = 5+9*(s 5).high := by have hx := hs.1; omega
  have ehb : (t 5).delay.toNat+(t 5).low = 5+(t 5).high := by
    have hx := hs.2.2
    omega
  have el : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 1 (by decide)
  have ek : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 3 (by decide)
  have ei : (a 4+1)%10+(a 4+(t 4).high)%10 = 5+9*(s 5).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 4 (by decide)
  obtain ⟨v1,v2,v3,v4,b1,b2,b3,b4⟩ := first_numbers
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (t 4).high (s 5).high
    (ht 1 (by decide)).1 (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 heta
    ((ht 1 (by decide)).2.2.2.1.trans l.2.2)
    ((ht 2 (by decide)).2.2.2.1.trans k.2.2)
    ((ht 3 (by decide)).2.2.2.1.trans j.2.2)
    ((ht 4 (by decide)).2.2.2.1.trans i.2.2) el ek ej ei
  obtain ⟨npl,npb⟩ := growing_balance (s 0) (t 0) (a 0) 4 6
    (ht 0 (by decide)) ((he 0 (by decide)).trans v1)
    pg pl pb (by decide) (by decide)
  have npbal : (t 0).delay.toNat+(t 0).low = 2+(t 0).high := by omega
  have nl := next_nongrowth (s 1) (t 1) (a 1) 0 (s 5).high
    (ht 1 (by decide)) l.1
    (by simp only [v1,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b1
  have nk := next_nongrowth (s 2) (t 2) (a 2) 1 0
    (ht 2 (by decide)) k.1
    (by rw [v2,k.2.1,Nat.add_zero]; omega) b2
  have nj := next_nongrowth (s 3) (t 3) (a 3) 0 0
    (ht 3 (by decide)) j.1
    (by rw [v3,j.2.1,Nat.add_zero]; omega) b3
  have ni := next_nongrowth (s 4) (t 4) (a 4) 1 (s 5).high
    (ht 4 (by decide)) i.1
    (by rw [v4,i.2.1]; omega) b4
  obtain ⟨_vf,_ve,_vd,ng,nf,ne⟩ := nine_tail_preserves_ports
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          he (r+6) (by omega)) g f e hg hb
  exact ⟨heta,(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans pg,
    by omega,(ht 0 (by decide)).2.2.1,npbal,nl,nk,nj,ni,
    ⟨(next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide))).trans h.1,
      hs.2.1,(ht 5 (by decide)).2.2.1,ehb⟩,ng,nf,ne⟩

private theorem first_zero_cannot_emit_nine
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FirstNine 0 s) (hg : a 6 = 9) : False := by
  rcases hp with ⟨_eta,pg,pl,_ph,pb,l,k,j,i,h,_g,_f,_e⟩
  have hs := growth_nine_complements_balance (s 5) (t 5) (a 5) 5
    (ht 5 (by decide)) ((he 5 (by decide)).trans hg)
    h.1 (by have hx := h.2.1; omega) (by decide) (by decide) h.2.2.2
  have vh : a 5 = 4+9*(s 5).high := by have hx := hs.1; omega
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have pos : 1 ≤ a 1 := by omega
  have el : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero] using he 1 (by decide)
  have ek : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 3 (by decide)
  have ei : (a 4+1)%10+(a 4+(t 4).high)%10 = 4+9*(s 5).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 4 (by decide)
  exact zero_first_impossible
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (t 4).high (s 5).high
    (ht 1 (by decide)).1 (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 h.2.2.1
    ((ht 1 (by decide)).2.2.2.1.trans l.2.2)
    ((ht 2 (by decide)).2.2.2.1.trans k.2.2)
    ((ht 3 (by decide)).2.2.2.1.trans j.2.2)
    ((ht 4 (by decide)).2.2.2.1.trans i.2.2) el ek ej ei pos

private theorem first_one_next_upper
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FirstNine 1 s) (hg : a 6 = 9) (hb : a 9 = 0 ∨ a 9 = 11) :
    UpperNine t ∨ UpperOne t := by
  rcases hp with ⟨_eta,pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have theta := h.2.2.1
  have hs := growth_nine_complements_balance (s 5) (t 5) (a 5) 5
    (ht 5 (by decide)) ((he 5 (by decide)).trans hg)
    h.1 (by simpa only [h.2.1] using (Nat.le_refl 1)) (by decide) (by decide) h.2.2.2
  have vh : a 5 = 4+9*(s 5).high := by have hx := hs.1; omega
  have nhl := hs.2.1
  have nhb : (t 5).delay.toNat+(t 5).low = 4+(t 5).high := by
    have hx := hs.2.2
    omega
  have el : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero] using he 1 (by decide)
  have ek : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 3 (by decide)
  have ei : (a 4+1)%10+(a 4+(t 4).high)%10 = 4+9*(s 5).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 4 (by decide)
  obtain ⟨v1,v2,v3,v4,b1,b2,b3,b4⟩ := one_first_numbers
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (t 4).high (s 5).high
    (ht 1 (by decide)).1 (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 theta
    ((ht 1 (by decide)).2.2.2.1.trans l.2.2)
    ((ht 2 (by decide)).2.2.2.1.trans k.2.2)
    ((ht 3 (by decide)).2.2.2.1.trans j.2.2)
    ((ht 4 (by decide)).2.2.2.1.trans i.2.2) el ek ej ei
  obtain ⟨npl,npb⟩ := growing_balance (s 0) (t 0) (a 0) 2 11
    (ht 0 (by decide)) ((he 0 (by decide)).trans v1)
    pg pl pb (by decide) (by decide)
  have npbal : (t 0).delay.toNat+(t 0).low = 9+(t 0).high := by omega
  have npg := (next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans pg
  have nplo : (t 0).low ≤ 1 := by omega
  have nphi := (ht 0 (by decide)).2.2.1
  have nlg := (next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide))).trans l.1
  have nkg := (next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide))).trans k.1
  have njg := (next_overflow (s 3) (t 3) (a 3) (ht 3 (by decide))).trans j.1
  have nig := (next_overflow (s 4) (t 4) (a 4) (ht 4 (by decide))).trans i.1
  have nhg := (next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide))).trans h.1
  have nll : (t 1).low = 1 := by
    simpa only [v1,l.2.1,Nat.add_zero,Nat.reduceDiv] using
      next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
  have nkl : (t 2).low = 0 := by
    have hx := next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
    rw [v2,k.2.1] at hx
    omega
  have njl : (t 3).low = 0 := by
    have hx := next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
    rw [v3,j.2.1,Nat.add_zero] at hx
    omega
  have nil : (t 4).low = 1 := by
    have hx := next_low (s 4) (t 4) (a 4) (ht 4 (by decide))
    rw [v4,i.2.1] at hx
    omega
  obtain ⟨_vf,_ve,_vd,ng,nf,ne⟩ := nine_tail_preserves_ports
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          he (r+6) (by omega)) g f e hg hb
  have tc : (s 5).high = 0 ∨ (s 5).high = 1 := by omega
  rcases tc with t0 | t1
  · apply Or.inl
    exact ⟨npg,nplo,nphi,npbal,
      ⟨nlg,nll,by omega⟩,⟨nkg,nkl,by omega⟩,
      ⟨njg,njl,by omega⟩,⟨nig,nil,by omega⟩,
      ⟨nhg,by omega,by omega⟩,ng,nf,ne⟩
  · apply Or.inr
    exact ⟨npg,nplo,nphi,npbal,
      ⟨nlg,nll,by omega⟩,⟨nkg,nkl,by omega⟩,
      ⟨njg,njl,by omega⟩,⟨nig,nil,by omega⟩,
      ⟨nhg,by omega,(ht 5 (by decide)).2.2.1,by omega⟩,ng,nf,ne⟩

/-- Two consecutive original G9 columns retain the exact upper alternatives.
The UpperOne arm is deliberately left open. -/
theorem fifth_two_nines_upper_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 2 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 2 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : FifthPorts (s 0))
    (hg : ∀ c, c < 2 → a c 6 = 9)
    (hb : ∀ c, c < 2 → a c 9 = 0 ∨ a c 9 = 11) :
    (s 0 5).high = 1 ∧ (UpperNine (s 2) ∨ UpperOne (s 2)) := by
  have first := first_nine (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hp
    (hg 0 (by decide)) (hb 0 (by decide))
  have heta := first.1
  have hone : (s 0 5).high = 1 := by
    by_cases hzero : (s 0 5).high = 0
    · have fzero : FirstNine 0 (s 1) := by simpa only [hzero] using first
      exact False.elim (first_zero_cannot_emit_nine (s 1) (s 2) (a 1)
        (ht 1 (by decide)) (he 1 (by decide)) fzero (hg 1 (by decide)))
    · omega
  have fone : FirstNine 1 (s 1) := by simpa only [hone] using first
  exact ⟨hone,first_one_next_upper (s 1) (s 2) (a 1)
    (ht 1 (by decide)) (he 1 (by decide)) fone
    (hg 1 (by decide)) (hb 1 (by decide))⟩

#print axioms fifth_two_nines_upper_cases
end Direct196Overflow.AZeroLowHDoubleNine
