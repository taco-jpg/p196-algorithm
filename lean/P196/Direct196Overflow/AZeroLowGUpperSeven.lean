import P196.Direct196Overflow.AZeroLowGThirdNineRoot
import P196.Direct196Overflow.AZeroAbsorbingLow

/-!
Two further columns of the same coupled NineSurvivor, restricted to its
H-high1 arm. The first column gives synchronized R/P balance7. The next
column enters the existing P/L low trap or retains the explicit survivor.
No occurrence, later-column existence, or full-family exclusion is claimed.
-/
namespace Direct196Overflow.AZeroLowGUpperSeven
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

private def SevenProfile (s : Nat → State) : Prop :=
  SynchronizedUpper 7 s ∧ (s 6).high ≤ 1 ∧
  Port (s 2) 0 0 0 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 1 0 ∧
  Port (s 6) 1 1 (s 6).high (3+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

/-- The unresolved arm retains the same R balance2 and P10/delay9. -/
def SevenSurvivor (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 2+(s 0).high ∧
  (s 6).high ≤ 1 ∧
  Port (s 1) 1 1 0 9 ∧ Port (s 2) 0 0 1 0 ∧
  Port (s 3) 0 1 0 0 ∧ Port (s 4) 0 0 1 0 ∧
  Port (s 5) 0 1 1 0 ∧
  Port (s 6) 1 1 (s 6).high (4+(s 6).high) ∧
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

private theorem seven_six_wrap (q b lo hi d : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hl : lo ≤ 1) (_hh : hi ≤ 1)
    (_hd : d+lo = 7+hi) (_hqhi : (q+b)/10 = hi)
    (_he : (q+lo)%10+d = 6) :
    q = 9 ∧ b = 0 ∧ lo = 1 ∧ hi = 0 ∧ d = 6 := by
  have hd : d = 6 := by omega
  have hlo : lo = 1 := by omega
  have hhi : hi = 0 := by omega
  have hqsmall : q ≤ 9 := by omega
  have hmod : (q+1)%10 = 0 := by
    have hm : (q+1)%10+6 = 6 := by simpa only [hlo,hd] using _he
    omega
  have hq : q = 9 := by omega
  exact ⟨hq,by omega,hlo,hhi,hd⟩

private theorem seven_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 1)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 5+9*eta) :
    l = 6 ∧ k = 12+eta ∧ j = 5+2*eta ∧ i = 12+4*eta ∧
      bl = eta ∧ bk = 0 ∧ bj = 1 ∧ bi = eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have idiv : (i+1)/10 = 1 := by omega
  have ir1 := Nat.mod_add_div (i+1) 10
  have ir2 := Nat.mod_add_div (i+bi) 10
  rw [idiv] at ir1
  rw [_qi] at ir2
  have iv : i = 12+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jn9 : j ≠ 9 := by
    intro j9
    have b0 : bj = 0 := by omega
    simp only [j9,b0,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases ec with e0 | e1 <;> omega
  have jl1 : j+1 < 10 := by omega
  have jlb : j+bj < 10 := by omega
  rw [Nat.mod_eq_of_lt jl1,Nat.mod_eq_of_lt jlb] at ej
  have jv : j = 5+2*eta ∧ bj = 1 := by
    rcases ec with e0 | e1 <;> omega
  have kd : (k+1)/10 = 1 := by omega
  have kr1 := Nat.mod_add_div (k+1) 10
  have kr2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at kr1
  rw [_qk] at kr2
  have kv : k = 12+eta ∧ bk = 0 := by
    rcases ec with e0 | e1 <;> omega
  have ll0 : l < 10 := by omega
  have llb : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt ll0,Nat.mod_eq_of_lt llb] at el
  have lv : l = 6 ∧ bl = eta := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩

private theorem first_seven_profile
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : NineSurvivor s) (hr : RootCoupled s)
    (hH : (s 6).high = 1) (hb : a 10 = 0 ∨ a 10 = 11) :
    SevenProfile t := by
  obtain ⟨v2,v3,v4,v5,v6,_v7,v8,v9,_v10,b2,b3,b4,b5,b7,b8,b9⟩ :=
    nine_survivor_next_inputs s t a ht he hp hb
  obtain ⟨_ph,_pl,_vp,hu,_hbal⟩ :=
    nine_survivor_root_synchronized_balances s t a ht he hp hr hb
  have upper : SynchronizedUpper 7 t := by
    simpa only [hH,Nat.reduceAdd] using hu
  rcases hp with ⟨_phi,_plo,_hhi,_pg,_pb,l,k,j,i,h,g,f,e⟩
  have vl : a 2 = 9 := by simpa only [hH,Nat.reduceAdd] using v2
  have vk : a 3 = 18 := by simpa only [hH,Nat.reduceAdd] using v3
  have vj : a 4 = 18 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v4
  have vi : a 5 = 16 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v5
  have vh : a 6 = 13 := by
    simpa only [hH,Nat.reduceMul,Nat.reduceAdd] using v6
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 0 0
    (ht 2 (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
  have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
    (ht 3 (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
  have nj := next_nongrowth_port (s 4) (t 4) (a 4) 1 0
    (ht 4 (by decide)) j.1
    (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
  have ni := next_nongrowth_port (s 5) (t 5) (a 5) 1 1
    (ht 5 (by decide)) i.1
    (by simp only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
  have hbit := (ht 6 (by decide)).2.2.1
  have nh := next_growing_port (s 6) (t 6) (a 6) 1 (t 6).high (3+(t 6).high)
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

private theorem seven_next_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SevenProfile s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 1 = 9 ∧ a 2 = 6 ∧ a 7 = 9 ∧ a 10 = 0 ∧
      (LowTrapped (t 1) (t 2) ∨ SevenSurvivor t) := by
  rcases hp with ⟨upper,heta,l,k,j,i,h,g,f,e⟩
  rcases upper with ⟨rg,pg,rl,rhi,pl,phi,rb,pb⟩
  have eh : (a 6+1)%10+(3+(s 6).high) = a 7 := by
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
  have gmax : a 7 ≤ 13 := by omega
  obtain ⟨vgcases,vf,ve,bg,bf,be⟩ :=
    bounded_zero_one_tail (a 7) (a 8) (a 9) (a 10)
      (t 7).high (t 8).high (t 9).high
      (ht 8 (by decide)).1
      (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1
      (ht 9 (by decide)).2.2.1 (by omega)
      ((ht 7 (by decide)).2.2.2.1.trans g.2.2.1)
      ((ht 8 (by decide)).2.2.2.1.trans f.2.2.1)
      ((ht 9 (by decide)).2.2.2.1.trans e.2.2.1) eg ef ee hb
  have vg : a 7 = 9 := by rcases vgcases with vg | vg <;> omega
  have vd : a 10 = 0 := by
    simpa only [ve,be,Nat.reduceAdd,Nat.reduceMod] using ee.symm
  have hbal : (s 6).delay.toNat+(s 6).low = 4+(s 6).high := by
    have hl := h.2.1
    have hd := h.2.2.2
    omega
  have hs := growth_nine_complements_balance (s 6) (t 6) (a 6) 4
    (ht 6 (by decide)) ((he 6 (by decide)).trans vg)
    h.1 (by simpa only [h.2.1] using (Nat.le_refl 1)) (by decide) (by decide) hbal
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
  obtain ⟨vl,vk,vj,vi,bl,bk,bj,bi⟩ := seven_numbers
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 4 (by decide)).1 (ht 5 (by decide)).1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1 heta
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 6 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,vl]
      using he 1 (by decide)
  obtain ⟨vp,bp,pone,_pzero,_pd⟩ := seven_six_wrap
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat
    (ht 1 (by decide)).1 (ht 1 (by decide)).2.2.1 pl phi pb
    (ht 1 (by decide)).2.2.2.1 ep
  have np := next_growing_port (s 1) (t 1) (a 1) 1 0 9
    (ht 1 (by decide)) pg
    (by simp only [vp,pone,Nat.reduceAdd,Nat.reduceDiv]) bp
    (by simp only [vp,bp,Nat.reduceAdd,Nat.reduceMod])
  have hc : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
  refine ⟨vp,vl,vg,vd,?_⟩
  rcases hc with h0 | h1
  · exact Or.inl ⟨np.1,np.2.1,np.2.2.1,np.2.2.2,by omega⟩
  · apply Or.inr
    obtain ⟨nrlo,nrbal⟩ := growing_balance (s 0) (t 0) (a 0) 7 9
      (ht 0 (by decide)) ((he 0 (by decide)).trans vp)
      rg rl rb (by decide) (by decide)
    have nrl : (t 0).low ≤ 1 := by omega
    have nrb : (t 0).delay.toNat+(t 0).low = 2+(t 0).high := by omega
    have nl := next_nongrowth_port (s 2) (t 2) (a 2) 0 1
      (ht 2 (by decide)) l.1
      (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
    have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 0
      (ht 3 (by decide)) k.1
      (by simp only [vk,k.2.1,h1,Nat.reduceAdd,Nat.reduceDiv]) bk
    have nj := next_nongrowth_port (s 4) (t 4) (a 4) 0 1
      (ht 4 (by decide)) j.1
      (by simp only [vj,j.2.1,h1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]) bj
    have ni := next_nongrowth_port (s 5) (t 5) (a 5) 1 1
      (ht 5 (by decide)) i.1
      (by simp only [vi,i.2.1,h1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]) (by omega)
    have hbit := (ht 6 (by decide)).2.2.1
    have nh := next_growing_port (s 6) (t 6) (a 6) 1 (t 6).high (4+(t 6).high)
      (ht 6 (by decide)) h.1
      (by simp only [vh,h.2.1,h1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]) rfl
      (by rw [vh,h1]; omega)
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
    exact ⟨(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans rg,
      nrl,(ht 0 (by decide)).2.2.1,nrb,hbit,np,nl,nk,nj,ni,nh,ng,nf,ne⟩

/-- The high-H arm of the same coupled survivor reaches either the
existing P/L low trap or an explicitly retained upper profile. -/
theorem nine_survivor_high_two_columns_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 2 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 2 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : NineSurvivor (s 0)) (hr : RootCoupled (s 0))
    (hH : (s 0 6).high = 1)
    (hb : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11) :
    a 1 1 = 9 ∧ a 1 2 = 6 ∧ a 1 7 = 9 ∧ a 1 10 = 0 ∧
      (LowTrapped (s 2 1) (s 2 2) ∨ SevenSurvivor (s 2)) := by
  have hs := first_seven_profile (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hp hr hH (hb 0 (by decide))
  exact seven_next_cases (s 1) (s 2) (a 1)
    (ht 1 (by decide)) (he 1 (by decide)) hs (hb 1 (by decide))

#print axioms nine_survivor_high_two_columns_cases
end Direct196Overflow.AZeroLowGUpperSeven
