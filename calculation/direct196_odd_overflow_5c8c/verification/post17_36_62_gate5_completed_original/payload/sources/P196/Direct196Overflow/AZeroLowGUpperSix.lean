import P196.Direct196Overflow.AZeroLowGThirdNineRoot
import P196.Direct196Overflow.AZeroAbsorbingHigh
import P196.Direct196Overflow.AZeroLowCarryPropagation

/-!
Three original columns of the same coupled NineSurvivor, restricted to
its H-high0 arm. The first gives synchronized R/P balance6. The second
enters the existing H/G high trap or has one of three correlated upper
inputs. The third supplied column excludes the L9 and L15 alternatives.
The remaining L14/P8 profile is retained, not excluded.
-/
namespace Direct196Overflow.AZeroLowGUpperSix
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

private def SixProfile (s : Nat → State) : Prop :=
  SynchronizedUpper 6 s ∧ (s 6).high ≤ 1 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 0 0 ∧
  Port (s 6) 1 0 (s 6).high (4+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

private def NineAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 3 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  (s 4).high = 1

private def FifteenAfter (s : Nat → State) : Prop :=
  (s 6).high ≤ 1 ∧ Port (s 1) 1 0 0 9 ∧
  Port (s 2) 0 1 0 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 0 1 0 ∧ Port (s 5) 0 0 1 0 ∧
  Port (s 6) 1 1 (s 6).high (4+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

/-- The L14/P8 arm keeps both original growing rows and the complete
remaining upper and suffix profile at the same cut. -/
def SixSurvivor (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 2+(s 0).high ∧
  (s 1).high ≤ 1 ∧ (s 6).high ≤ 1 ∧
  Port (s 1) 1 0 (s 1).high (8+(s 1).high) ∧
  Port (s 2) 0 1 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 0 1 0 ∧ Port (s 5) 0 0 0 0 ∧
  Port (s 6) 1 0 (s 6).high (5+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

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

private theorem next_nongrowth_port
    (s t : State) (a l h : Nat) (ht : Transition s a t)
    (hg : s.overflow = 0) (hl : (a+s.low)/10 = l) (hh : t.high = h) :
    Port t 0 l h 0 := by
  have hd : t.delay.toNat = 0 := by
    have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
    simpa [nextState,hg] using hx
  exact ⟨(next_overflow s t a ht).trans hg,
    (next_low s t a ht).trans hl,hh,hd⟩

private theorem next_growing_port
    (s t : State) (a l h d : Nat) (ht : Transition s a t)
    (hg : s.overflow = 1) (hl : (a+s.low)/10 = l)
    (hh : t.high = h) (hd : (a+t.high)%10 = d) :
    Port t 1 l h d :=
  ⟨(next_overflow s t a ht).trans hg,
    (next_low s t a ht).trans hl,hh,(next_delay s t a ht hg).trans hd⟩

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

private theorem six_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 5+9*eta) :
    k = 9+eta ∧ j = 2*eta ∧ i = 2+4*eta ∧
    bk = 1 ∧ bj = 1 ∧ bi = eta ∧
      ((eta = 0 ∧ (l = 9 ∨ l = 14) ∧ bl = 1) ∨
       (eta = 1 ∧ l = 15 ∧ bl = 0)) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have in9 : i ≠ 9 := by
    intro i9
    have b0 : bi = 0 := by omega
    simp only [i9,b0,Nat.reduceAdd,Nat.reduceMod] at ei
    rcases ec with e0 | e1 <;> omega
  have il1 : i+1 < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il1,Nat.mod_eq_of_lt ilb] at ei
  have iv : i = 2+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jn9 : j ≠ 9 := by
    intro j9
    have b0 : bj = 0 := by omega
    simp only [j9,b0,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases ec with e0 | e1 <;> omega
  have jl1 : j+1 < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl1,Nat.mod_eq_of_lt jlb] at ej
  have jv : j = 2*eta ∧ bj = 1 := by
    rcases ec with e0 | e1 <;> omega
  have kd : (k+1)/10 = 1 := by omega
  have kr1 := Nat.mod_add_div (k+1) 10
  have kr2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at kr1
  rw [_qk] at kr2
  have kv : k = 9+eta ∧ bk = 1 := by
    rcases ec with e0 | e1 <;> omega
  refine ⟨kv.1,jv.1,iv.1,kv.2,jv.2,iv.2,?_⟩
  by_cases l9 : l = 9
  · have b1 : bl = 1 := by omega
    simp only [l9,b1,Nat.reduceAdd,Nat.reduceMod] at el
    exact Or.inl ⟨by omega,Or.inl l9,b1⟩
  · have ld : l/10 = 1 := by omega
    have lr1 := Nat.mod_add_div l 10
    have lr2 := Nat.mod_add_div (l+bl) 10
    rw [ld] at lr1
    rw [_ql] at lr2
    rcases ec with e0 | e1
    · exact Or.inl ⟨e0,Or.inr (by omega),by omega⟩
    · exact Or.inr ⟨e1,by omega,by omega⟩

private theorem fifteen_l_eight
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 4+9*eta) :
    l = 8 := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have in9 : i ≠ 9 := by
    intro i9
    have b1 : bi = 1 := by omega
    simp only [i9,b1,Nat.reduceAdd,Nat.reduceMod] at ei
    rcases ec with e0 | e1 <;> omega
  have id : i/10 = 1 := by omega
  have ir1 := Nat.mod_add_div i 10
  have ir2 := Nat.mod_add_div (i+bi) 10
  rw [id] at ir1
  rw [_qi] at ir2
  have iv : i = 12+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jn9 : j ≠ 9 := by
    intro j9
    have b1 : bj = 1 := by omega
    simp only [j9,b1,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases ec with e0 | e1 <;> omega
  have jd : j/10 = 1 := by omega
  have jr1 := Nat.mod_add_div j 10
  have jr2 := Nat.mod_add_div (j+bj) 10
  rw [jd] at jr1
  rw [_qj] at jr2
  have jv : j = 16+2*eta ∧ bj = 0 := by
    rcases ec with e0 | e1 <;> omega
  have kd : (k+1)/10 = 1 := by omega
  have kr1 := Nat.mod_add_div (k+1) 10
  have kr2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at kr1
  rw [_qk] at kr2
  have kv : k = 17+eta ∧ bk = 1 := by omega
  have ln9 : l ≠ 9 := by
    intro l9
    have b0 : bl = 0 := by omega
    simp only [l9,b0,Nat.reduceAdd,Nat.reduceMod] at el
    omega
  have ll1 : l+1 < 10 := by omega
  have llb : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt ll1,Nat.mod_eq_of_lt llb] at el
  omega


private theorem first_six_profile
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : NineSurvivor s) (hr : RootCoupled s)
    (hH : (s 6).high = 0) (hb : a 10 = 0 ∨ a 10 = 11) :
    SixProfile t := by
  obtain ⟨v2,v3,v4,v5,v6,_v7,v8,v9,_v10,b2,b3,b4,b5,b7,b8,b9⟩ :=
    nine_survivor_next_inputs s t a ht he hp hb
  obtain ⟨_ph,_pl,_vp,hu,_hbal⟩ :=
    nine_survivor_root_synchronized_balances s t a ht he hp hr hb
  have upper : SynchronizedUpper 6 t := by
    simpa only [hH,Nat.reduceAdd] using hu
  rcases hp with ⟨_phi,_plo,_hhi,_pg,_pb,l,k,j,i,h,g,f,e⟩
  have vl : a 2 = 8 := by simpa only [hH,Nat.reduceAdd] using v2
  have vk : a 3 = 17 := by simpa only [hH,Nat.reduceAdd] using v3
  have vj : a 4 = 16 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v4
  have vi : a 5 = 12 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v5
  have vh : a 6 = 4 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v6
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 0 1
    (ht 2 (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
  have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
    (ht 3 (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
  have nj := next_nongrowth_port (s 4) (t 4) (a 4) 1 0
    (ht 4 (by decide)) j.1
    (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
  have ni := next_nongrowth_port (s 5) (t 5) (a 5) 1 0
    (ht 5 (by decide)) i.1
    (by simp only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
  have hbit := (ht 6 (by decide)).2.2.1
  have nh := next_growing_port (s 6) (t 6) (a 6) 0 (t 6).high (4+(t 6).high)
    (ht 6 (by decide)) h.1
    (by simp only [vh,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
    (by rw [vh]; omega)
  have ng := next_nongrowth_port (s 7) (t 7) (a 7) 0 1
    (ht 7 (by decide)) g.1
    (by
      have vg : a 7 = 9 := _v7
      simp only [vg,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) b7
  have nf := next_growing_port (s 8) (t 8) (a 8) 1 1 0
    (ht 8 (by decide)) f.1
    (by simp only [v8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) b8
    (by simp only [v8,b8,Nat.reduceAdd,Nat.reduceMod])
  have ne := next_nongrowth_port (s 9) (t 9) (a 9) 0 0
    (ht 9 (by decide)) e.1
    (by simp only [v9,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) b9
  exact ⟨upper,hbit,nl,nk,nj,ni,nh,ng,nf,ne⟩


private theorem six_nine_data
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixProfile s) (vg : a 7 = 9) :
    a 6 = 5+9*(s 6).high ∧
    a 3 = 9+(s 6).high ∧ a 4 = 2*(s 6).high ∧
    a 5 = 2+4*(s 6).high ∧
    (t 3).high = 1 ∧ (t 4).high = 1 ∧ (t 5).high = (s 6).high ∧
    (a 1+(s 1).low)/10 = (s 1).high ∧
    a 1+6 = a 2+9*(s 1).high ∧ 5 ≤ a 1 ∧ a 1 ≤ 16 ∧
    (((s 6).high = 0 ∧ (a 2 = 9 ∨ a 2 = 14) ∧ (t 2).high = 1) ∨
     ((s 6).high = 1 ∧ a 2 = 15 ∧ (t 2).high = 0)) := by
  rcases hp with ⟨upper,heta,l,k,j,i,h,_g,_f,_e⟩
  rcases upper with ⟨rg,pg,rl,rhi,pl,_phi,rb,pb⟩
  have hbal : (s 6).delay.toNat+(s 6).low = 4+(s 6).high := by
    have hl := h.2.1
    have hd := h.2.2.2
    omega
  have hs := growth_nine_complements_balance (s 6) (t 6) (a 6) 4
    (ht 6 (by decide)) ((he 6 (by decide)).trans vg)
    h.1 (by have hl := h.2.1; omega) (by decide) (by decide) hbal
  have vh : a 6 = 5+9*(s 6).high := by have hx := hs.1; omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 2 (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = 5+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 5 (by decide)
  obtain ⟨vk,vj,vi,bk,bj,bi,choices⟩ := six_numbers
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 4 (by decide)).1 (ht 5 (by decide)).1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1 heta
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) el ek ej ei
  have lrange : 6 ≤ a 2 ∧ a 2 ≤ 15 := by
    rcases choices with ⟨_h0,vl,_bl⟩ | ⟨_h1,vl,_bl⟩
    · rcases vl with vl | vl <;> omega
    · omega
  obtain ⟨npl,_npbal⟩ := growing_balance (s 1) (t 1) (a 1) 6 (a 2)
    (ht 1 (by decide)) (he 1 (by decide)) pg pl pb
    lrange.1 (by omega)
  have qpl : (a 1+(s 1).low)/10 = (s 1).high :=
    (next_low (s 1) (t 1) (a 1) (ht 1 (by decide))).symm.trans npl
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using he 1 (by decide)
  have pin : a 1+6 = a 2+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [qpl] at hm
    omega
  have re : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,rg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have rrem := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  have prange : 5 ≤ a 1 ∧ a 1 ≤ 16 := by omega
  exact ⟨vh,vk,vj,vi,bk,bj,bi,qpl,pin,prange.1,prange.2,choices⟩

private theorem six_pin_choices
    (p l h : Nat) (_hbit : h ≤ 1) (_hlo : 5 ≤ p) (_hhi : p ≤ 16)
    (_eq : p+6 = l+9*h) :
    (l = 9 → p = 12) ∧ (l = 14 → p = 8) ∧
    (l = 15 → p = 9 ∧ h = 0) := by
  constructor
  · intro h9
    omega
  constructor
  · intro h14
    omega
  · intro h15
    omega

private theorem six_nine_after
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (hp : SixProfile s)
    (vp : a 1 = 12) (vl : a 2 = 9) (vk : a 3 = 9)
    (bl : (t 2).high = 1) (bk : (t 3).high = 1) (bj : (t 4).high = 1) :
    NineAfter t := by
  rcases hp with ⟨upper,_heta,l,k,_j,_i,_h,_g,_f,_e⟩
  have pg := upper.2.1
  have npd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide)) pg
  have pbit := (ht 1 (by decide)).2.2.1
  have pd : (t 1).delay.toNat ≤ 3 := by rw [npd,vp]; omega
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 0 1
    (ht 2 (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) bl
  have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
    (ht 3 (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
  exact ⟨(next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide))).trans pg,
    pd,nl,nk,bj⟩

private theorem six_fourteen_survivor
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixProfile s)
    (vp : a 1 = 8) (vl : a 2 = 14) (vk : a 3 = 9)
    (vj : a 4 = 0) (vi : a 5 = 2) (vh : a 6 = 5)
    (bl : (t 2).high = 1) (bk : (t 3).high = 1)
    (bj : (t 4).high = 1) (bi : (t 5).high = 0)
    (ng : Port (t 7) 0 0 1 0) (nf : Port (t 8) 1 1 1 0)
    (ne : Port (t 9) 0 0 0 0) : SixSurvivor t := by
  rcases hp with ⟨upper,_heta,l,k,j,i,h,_g,_f,_e⟩
  rcases upper with ⟨rg,pg,rl,rhi,pl,_phi,rb,_pb⟩
  have pbit := (ht 1 (by decide)).2.2.1
  have np := next_growing_port (s 1) (t 1) (a 1) 0 (t 1).high (8+(t 1).high)
    (ht 1 (by decide)) pg
    (by rw [vp]; exact Nat.div_eq_of_lt (by omega)) rfl
    (by rw [vp]; exact Nat.mod_eq_of_lt (by omega))
  obtain ⟨nrl,nrb⟩ := growing_balance (s 0) (t 0) (a 0) 6 8
    (ht 0 (by decide)) ((he 0 (by decide)).trans vp)
    rg rl rb (by decide) (by decide)
  have nrlbit : (t 0).low ≤ 1 := by simpa only [nrl] using rhi
  have nrbal : (t 0).delay.toNat+(t 0).low = 2+(t 0).high := by omega
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 1 1
    (ht 2 (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) bl
  have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
    (ht 3 (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
  have nj := next_nongrowth_port (s 4) (t 4) (a 4) 0 1
    (ht 4 (by decide)) j.1
    (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) bj
  have ni := next_nongrowth_port (s 5) (t 5) (a 5) 0 0
    (ht 5 (by decide)) i.1
    (by simp only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) bi
  have hbit := (ht 6 (by decide)).2.2.1
  have nh := next_growing_port (s 6) (t 6) (a 6) 0 (t 6).high (5+(t 6).high)
    (ht 6 (by decide)) h.1
    (by simp only [vh,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
    (by rw [vh]; exact Nat.mod_eq_of_lt (by omega))
  exact ⟨(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans rg,
    nrlbit,(ht 0 (by decide)).2.2.1,nrbal,
    pbit,hbit,np,nl,nk,nj,ni,nh,ng,nf,ne⟩

private theorem six_fifteen_after
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (hp : SixProfile s)
    (vp : a 1 = 9) (ph0 : (s 1).high = 0)
    (qpl : (a 1+(s 1).low)/10 = (s 1).high)
    (vl : a 2 = 15) (vk : a 3 = 10) (vj : a 4 = 2)
    (vi : a 5 = 6) (vh : a 6 = 14)
    (bl : (t 2).high = 0) (bk : (t 3).high = 1)
    (bj : (t 4).high = 1) (bi : (t 5).high = 1)
    (ng : Port (t 7) 0 0 1 0) (nf : Port (t 8) 1 1 1 0)
    (ne : Port (t 9) 0 0 0 0) : FifteenAfter t := by
  rcases hp with ⟨upper,_heta,l,k,j,i,h,_g,_f,_e⟩
  have pg := upper.2.1
  have pb0 : (t 1).high = 0 := by
    have pq := (ht 1 (by decide)).2.2.2.1
    rw [vp,ph0] at pq
    omega
  have pl0 : (s 1).low = 0 := by rw [vp,ph0] at qpl; omega
  have np := next_growing_port (s 1) (t 1) (a 1) 0 0 9
    (ht 1 (by decide)) pg
    (by simp only [vp,pl0,Nat.reduceAdd,Nat.reduceDiv]) pb0
    (by simp only [vp,pb0,Nat.reduceAdd,Nat.reduceMod])
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 1 0
    (ht 2 (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) bl
  have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
    (ht 3 (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
  have nj := next_nongrowth_port (s 4) (t 4) (a 4) 0 1
    (ht 4 (by decide)) j.1
    (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) bj
  have ni := next_nongrowth_port (s 5) (t 5) (a 5) 0 1
    (ht 5 (by decide)) i.1
    (by simp only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) bi
  have hbit := (ht 6 (by decide)).2.2.1
  have nh := next_growing_port (s 6) (t 6) (a 6) 1 (t 6).high (4+(t 6).high)
    (ht 6 (by decide)) h.1
    (by simp only [vh,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
    (by
      rw [vh]
      have rmod := Nat.mod_add_div (14+(t 6).high) 10
      have div1 : (14+(t 6).high)/10 = 1 := by omega
      rw [div1] at rmod
      omega)
  exact ⟨hbit,np,nl,nk,nj,ni,nh,ng,nf,ne⟩

private theorem six_fourteen_high_trap
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixProfile s) (vg : a 7 = 14) (bg : (t 7).high = 1) :
    HighTrapped (t 6) (t 7) := by
  obtain ⟨_upper,heta,_l,_k,_j,_i,h,_g,_f,_e⟩ := hp
  have eh : a 6%10+(4+(s 6).high) = 14 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,
      Nat.add_zero,vg] using he 6 (by decide)
  have hrem := Nat.mod_lt (a 6) (by decide : 0 < 10)
  have hc : (s 6).high = 1 := by omega
  have hq := (ht 6 (by decide)).2.2.2.1
  have ha := (ht 6 (by decide)).1
  have hbit := (ht 6 (by decide)).2.2.1
  have hv : a 6 = 9 := by omega
  have bh : (t 6).high = 1 := by omega
  have nh := next_growing_port (s 6) (t 6) (a 6) 0 1 0
    (ht 6 (by decide)) h.1
    (by simp only [hv,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) bh
    (by simp only [hv,bh,Nat.reduceAdd,Nat.reduceMod])
  exact ⟨nh.1,nh.2.1,nh.2.2.1,nh.2.2.2,bg⟩

private theorem six_next_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixProfile s) (hb : a 10 = 0 ∨ a 10 = 11) :
    HighTrapped (t 6) (t 7) ∨ NineAfter t ∨ FifteenAfter t ∨
      (a 1 = 8 ∧ a 2 = 14 ∧ a 7 = 9 ∧ a 10 = 0 ∧ SixSurvivor t) := by
  have original := hp
  rcases hp with ⟨upper,heta,_l,_k,_j,_i,h,g,f,e⟩
  have eh : a 6%10+(4+(s 6).high) = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero]
      using he 6 (by decide)
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,
      f.2.2.2,Nat.add_zero] using he 8 (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide)
  have hrem := Nat.mod_lt (a 6) (by decide : 0 < 10)
  have gmax : a 7 ≤ 14 := by omega
  obtain ⟨vgcases,vf,ve,bg,bf,be⟩ :=
    bounded_zero_one_tail (a 7) (a 8) (a 9) (a 10)
      (t 7).high (t 8).high (t 9).high
      (ht 8 (by decide)).1
      (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1
      (ht 9 (by decide)).2.2.1 gmax
      ((ht 7 (by decide)).2.2.2.1.trans g.2.2.1)
      ((ht 8 (by decide)).2.2.2.1.trans f.2.2.1)
      ((ht 9 (by decide)).2.2.2.1.trans e.2.2.1) eg ef ee hb
  have vd : a 10 = 0 := by
    simpa only [ve,be,Nat.reduceAdd,Nat.reduceMod] using ee.symm
  rcases vgcases with vg | vg
  · obtain ⟨vh,vk,vj,vi,bk,bj,bi,qpl,pin,plo,phiCap,choices⟩ :=
      six_nine_data s t a ht he original vg
    have pchoices := six_pin_choices (a 1) (a 2) (s 1).high
      upper.2.2.2.2.2.1 plo phiCap pin
    have ng := next_nongrowth_port (s 7) (t 7) (a 7) 0 1
      (ht 7 (by decide)) g.1
      (by simp only [vg,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) bg
    have nf := next_growing_port (s 8) (t 8) (a 8) 1 1 0
      (ht 8 (by decide)) f.1
      (by simp only [vf,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) bf
      (by simp only [vf,bf,Nat.reduceAdd,Nat.reduceMod])
    have ne := next_nongrowth_port (s 9) (t 9) (a 9) 0 0
      (ht 9 (by decide)) e.1
      (by simp only [ve,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) be
    rcases choices with ⟨h0,lc,bl⟩ | ⟨h1,vl,bl⟩
    · rcases lc with vl | vl
      · exact Or.inr (Or.inl (six_nine_after s t a ht original
          (pchoices.1 vl) vl
          (by simpa only [h0,Nat.reduceAdd] using vk) bl bk bj))
      · have vp : a 1 = 8 := pchoices.2.1 vl
        have survivor := six_fourteen_survivor s t a ht he original
          vp vl (by simpa only [h0,Nat.reduceAdd] using vk)
          (by simpa only [h0,Nat.reduceMul] using vj)
          (by simpa only [h0,Nat.reduceMul,Nat.reduceAdd] using vi)
          (by simpa only [h0,Nat.reduceMul,Nat.reduceAdd] using vh)
          bl bk bj (by simpa only [h0] using bi) ng nf ne
        exact Or.inr (Or.inr (Or.inr ⟨vp,vl,vg,vd,survivor⟩))
    · obtain ⟨vp,ph0⟩ := pchoices.2.2 vl
      have after := six_fifteen_after s t a ht original vp ph0 qpl vl
        (by simpa only [h1,Nat.reduceAdd] using vk)
        (by simpa only [h1,Nat.reduceMul] using vj)
        (by simpa only [h1,Nat.reduceMul,Nat.reduceAdd] using vi)
        (by simpa only [h1,Nat.reduceMul,Nat.reduceAdd] using vh)
        bl bk bj (by simpa only [h1] using bi) ng nf ne
      exact Or.inr (Or.inr (Or.inl after))
  · exact Or.inl (six_fourteen_high_trap s t a ht he original vg bg)


private theorem zero_one_image_le_seventeen
    (q b y : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hd : (q+b)/10 = 1) (he : q%10+(q+b)%10 = y) :
    y ≤ 17 := by
  by_cases h9 : q = 9
  · have b1 : b = 1 := by omega
    simp only [h9,b1,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  · have qd : q/10 = 1 := by omega
    have r1 := Nat.mod_add_div q 10
    have r2 := Nat.mod_add_div (q+b) 10
    rw [qd] at r1
    rw [_hd] at r2
    omega

private theorem nine_after_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : NineAfter s) : False := by
  rcases hp with ⟨pg,pd,l,k,jh⟩
  obtain ⟨_v2,v3,_b2⟩ := AZeroLowCarryPropagation.small_delay_forces_nines
    (s 1) (s 2) (s 3) (t 1) (t 2) (t 3) (a 1) (a 2) (a 3)
    (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide))
    (he 1 (by decide)) (he 2 (by decide))
    pg (by omega) l.1 l.2.1 l.2.2.1 k.2.2.1
  have bk := (ht 3 (by decide)).2.2.1
  have qk : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide)).2.2.2.1.trans k.2.2.1
  have b3 : (t 3).high = 1 := by omega
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have v4 : a 4 = 0 := by
    simpa only [v3,b3,Nat.reduceAdd,Nat.reduceMod] using em3.symm
  have bj := (ht 4 (by decide)).2.2.1
  have qj : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide)).2.2.2.1.trans jh
  omega

private theorem fifteen_after_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FifteenAfter s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨heta,p,l,k,j,i,h,g,f,e⟩
  have eh : (a 6+1)%10+(4+(s 6).high) = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2]
      using he 6 (by decide)
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,
      f.2.2.2,Nat.add_zero] using he 8 (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide)
  have hrem := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
  have gmax : a 7 ≤ 14 := by omega
  obtain ⟨gc,_vf,_ve,_bg,_bf,_be⟩ :=
    bounded_zero_one_tail (a 7) (a 8) (a 9) (a 10)
      (t 7).high (t 8).high (t 9).high
      (ht 8 (by decide)).1
      (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1
      (ht 9 (by decide)).2.2.1 gmax
      ((ht 7 (by decide)).2.2.2.1.trans g.2.2.1)
      ((ht 8 (by decide)).2.2.2.1.trans f.2.2.1)
      ((ht 9 (by decide)).2.2.2.1.trans e.2.2.1) eg ef ee hb
  have ei0 : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he 5 (by decide)
  have hcap : a 6 ≤ 17 := zero_one_image_le_seventeen
    (a 5) (t 5).high (a 6) (ht 5 (by decide)).1
    (ht 5 (by decide)).2.2.1
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) ei0
  obtain ⟨_vg,vh⟩ := bounded_low_one_H_nine
    (a 6) (t 6).high (s 6).high (a 7)
    hcap (ht 6 (by decide)).2.2.1 heta
    (ht 6 (by decide)).2.2.2.1 eh gc
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 4 (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 4+9*(s 6).high := ei0.trans vh
  have vl := fifteen_l_eight
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 4 (by decide)).1 (ht 5 (by decide)).1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1 heta
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) el ek ej ei
  have ep : a 1%10+9 = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,Nat.add_zero]
      using he 1 (by decide)
  omega

/-- Three coherent columns of the low-H coupled survivor leave the
existing H/G high trap or exactly the L14/P8 arm. The latter remains
a necessary profile, not an asserted occurrence or exclusion. -/
theorem nine_survivor_low_three_columns_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : NineSurvivor (s 0)) (hr : RootCoupled (s 0))
    (hH : (s 0 6).high = 0)
    (hb : ∀ c, c < 3 → a c 10 = 0 ∨ a c 10 = 11) :
    HighTrapped (s 2 6) (s 2 7) ∨
      (a 1 1 = 8 ∧ a 1 2 = 14 ∧ a 1 7 = 9 ∧ a 1 10 = 0 ∧
        SixSurvivor (s 2)) := by
  have hs := first_six_profile (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hp hr hH (hb 0 (by decide))
  have hc := six_next_cases (s 1) (s 2) (a 1)
    (ht 1 (by decide)) (he 1 (by decide)) hs (hb 1 (by decide))
  rcases hc with htrap | hnine | hfifteen | hsurvive
  · exact Or.inl htrap
  · exact False.elim (nine_after_impossible (s 2) (s 3) (a 2)
      (ht 2 (by decide)) (he 2 (by decide)) hnine)
  · exact False.elim (fifteen_after_impossible (s 2) (s 3) (a 2)
      (ht 2 (by decide)) (he 2 (by decide)) hfifteen (hb 2 (by decide)))
  · exact Or.inr hsurvive

#print axioms nine_survivor_low_three_columns_cases
end Direct196Overflow.AZeroLowGUpperSix
