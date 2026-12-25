import P196.Direct196Overflow.AZeroLowGUpperSix
import P196.Direct196Overflow.AZeroTwoGrowthDelay
import P196.Direct196Overflow.AZeroFourRowIntervals

/-!
Two further original columns on the same SixSurvivor.
Only the first column needs a binary D output. The second preserves
the R/P/L/K coupling that excludes the G9 and low-H/G14 arms.
The high-H/G14 arm keeps both J9 and J14 possibilities.
-/
namespace Direct196Overflow.AZeroLowGUpperSixNext
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGUpperSix
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

/-- Both surviving arms retain the same complete successor port tuple
and the original R/P balance relation. No occurrence is asserted. -/
def SixContinuation (a : Nat → Nat) (t : Nat → State) : Prop :=
  a 7 = 14 ∧ a 6 = 18 ∧ a 5 = 9 ∧
  a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
  (t 0).overflow = 1 ∧ (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
  (t 1).high ≤ 1 ∧ (t 6).high ≤ 1 ∧
  Port (t 2) 0 1 1 0 ∧ Port (t 5) 0 0 0 0 ∧
  Port (t 6) 1 1 (t 6).high (8+(t 6).high) ∧
  Port (t 7) 0 1 1 0 ∧ Port (t 8) 1 1 1 0 ∧ Port (t 9) 0 0 0 0 ∧
  ((a 1 = 8 ∧ a 2 = 16 ∧ a 3 = 14 ∧ a 4 = 9 ∧
      (t 0).delay.toNat+(t 0).low = 6+(t 0).high ∧
      Port (t 1) 1 0 (t 1).high (8+(t 1).high) ∧
      Port (t 3) 0 1 0 0 ∧ Port (t 4) 0 0 1 0) ∨
   (a 1 = 9 ∧ a 2 = 17 ∧ a 3 = 16 ∧ a 4 = 14 ∧
      (t 0).delay.toNat+(t 0).low = 7+(t 0).high ∧
      Port (t 1) 1 0 0 9 ∧
      Port (t 3) 0 1 1 0 ∧ Port (t 4) 0 1 1 0))

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem next_nongrowth_port
    (s t : State) (q l h : Nat) (ht : Transition s q t)
    (hg : s.overflow = 0) (hl : (q+s.low)/10 = l) (hh : t.high = h) :
    Port t 0 l h 0 := by
  have hd : t.delay.toNat = 0 := by
    have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
    simpa [nextState,hg] using hx
  exact ⟨(next_overflow s t q ht).trans hg,
    (next_low s t q ht).trans hl,hh,hd⟩

private theorem next_growing_port
    (s t : State) (q l h d : Nat) (ht : Transition s q t)
    (hg : s.overflow = 1) (hl : (q+s.low)/10 = l)
    (hh : t.high = h) (hd : (q+t.high)%10 = d) :
    Port t 1 l h d :=
  ⟨(next_overflow s t q ht).trans hg,
    (next_low s t q ht).trans hl,hh,(next_delay s t q ht hg).trans hd⟩

private theorem growing_balance (s t : State) (q B y : Nat)
    (ht : Transition s q t) (he : emit s q t.high = y)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hb : s.delay.toNat+s.low = B+s.high) (hBy : B ≤ y) (hyB : y ≤ B+9) :
    q+B = y+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low+B = y+t.high := by
  have hem : (q+s.low)%10+s.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have hx := bounded_output_balance q t.high s.low s.high s.delay.toNat B y
    ht.1 ht.2.2.1 hl ht.2.2.2.1 hb hem hBy hyB
  have hm := Nat.mod_add_div (q+s.low) 10
  rw [hx.1] at hm
  refine ⟨by omega,(next_low s t q ht).trans hx.1,?_⟩
  rw [next_delay s t q ht hg,next_low s t q ht]
  exact hx.2

private theorem tail_below_sixteen
    (g f e d bg bf be : Nat)
    (hf : f ≤ 18) (hbg : bg ≤ 1) (hbf : bf ≤ 1) (hbe : be ≤ 1)
    (hgmax : g ≤ 15)
    (qg : (g+bg)/10 = 1) (qf : (f+bf)/10 = 1)
    (qe : (e+be)/10 = 0)
    (eg : g%10+(g+bg)%10 = f) (ef : (f+1)%10 = e)
    (ee : e%10+(e+be)%10 = d) (hb : d = 0 ∨ d = 11) :
    (g = 9 ∨ g = 14) ∧ f = 9 ∧ e = 0 ∧ bg = 1 ∧ bf = 1 ∧ be = 0 := by
  have hcap : g ≤ 14 := by
    by_cases hc : g ≤ 14
    · exact hc
    · have g15 : g = 15 := by omega
      have gm := Nat.mod_add_div (g+bg) 10
      rw [qg] at gm
      have gr : g%10 = 5 := by simp only [g15,Nat.reduceMod]
      rw [gr] at eg
      have fv : f = 10+bg := by omega
      have fd : (f+1)/10 = 1 := by omega
      have fm := Nat.mod_add_div (f+1) 10
      rw [fd] at fm
      have ev : e = 1+bg := by omega
      have el : e < 10 := by omega
      have elb : e+be < 10 := by omega
      rw [Nat.mod_eq_of_lt el,Nat.mod_eq_of_lt elb] at ee
      rcases hb with h0 | h11 <;> omega
  exact bounded_zero_one_tail g f e d bg bf be
    hf hbg hbf hbe hcap qg qf qe eg ef ee hb

private theorem later_nine_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hrg : (s 0).overflow = 1) (hrlow : (s 0).low ≤ 1)
    (hrbal : (s 0).delay.toNat+(s 0).low = 7+(s 0).high)
    (hp : Port (s 1) 1 0 0 9)
    (hlg : (s 2).overflow = 0) (hllow : (s 2).low = 1)
    (hh : (s 2).high = 0 ∨ ((s 2).high = 1 ∧ (s 3).high = 0)) :
    False := by
  have lower : 15 ≤ (s 0).delay.toNat+(s 1).delay.toNat := by
    have pd := hp.2.2.2
    omega
  rcases hh with h0 | ⟨h1,hk⟩
  · have upper := AZeroTwoGrowthDelay.low_delay_sum_upper
      (s 0) (s 1) (s 2) (t 0) (t 1) (t 2) (a 0) (a 1) (a 2)
      (ht 0 (by decide)) (ht 1 (by decide)) (ht 2 (by decide))
      (he 0 (by decide)) (he 1 (by decide))
      hrg hp.1 hp.2.1 hp.2.2.1 h0
    omega
  · have upper := AZeroFourRowIntervals.low_ports_high_middle_delay_upper
      (s 0) (s 1) (s 2) (s 3) (t 0) (t 1) (t 2) (t 3)
      (a 0) (a 1) (a 2) (a 3)
      (ht 0 (by decide)) (ht 1 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide))
      hrg hp.1 hp.2.1 hp.2.2.1 hlg (by omega) h1 hk
    omega

private theorem nine_inputs
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 4+9*eta) :
    l = 17 ∧ k = 15+eta ∧ j = 11+2*eta ∧ i = 2+4*eta ∧
      bl = eta ∧ bk = 0 ∧ bj = 0 ∧ bi = eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have il : i < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt ilb] at ei
  have iv : i = 2+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jn : j ≠ 9 := by
    intro j9
    have b1 : bj = 1 := by omega
    simp only [j9,b1,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases ec with e0 | e1 <;> omega
  have jd : j/10 = 1 := by omega
  have jm0 := Nat.mod_add_div j 10
  have jm1 := Nat.mod_add_div (j+bj) 10
  rw [jd] at jm0
  rw [_qj] at jm1
  have jv : j = 11+2*eta ∧ bj = 0 := by
    rcases ec with e0 | e1 <;> omega
  have kd : (k+1)/10 = 1 := by omega
  have km0 := Nat.mod_add_div (k+1) 10
  have km1 := Nat.mod_add_div (k+bk) 10
  rw [kd] at km0
  rw [_qk] at km1
  have kv : k = 15+eta ∧ bk = 0 := by
    rcases ec with e0 | e1 <;> omega
  have ld : (l+1)/10 = 1 := by omega
  have lm0 := Nat.mod_add_div (l+1) 10
  have lm1 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lm0
  rw [_ql] at lm1
  have lv : l = 17 ∧ bl = eta := by
    rcases ec with e0 | e1 <;> omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩

private theorem fourteen_inputs
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 9+9*eta) :
    (eta = 0 ∧ l = 17 ∧ k = 15 ∧ j = 12 ∧ i = 4 ∧
      bl = 0 ∧ bk = 1 ∧ bj = 0 ∧ bi = 1) ∨
    (eta = 1 ∧ i = 9 ∧ bl = 1 ∧ bj = 1 ∧ bi = 0 ∧
      ((l = 16 ∧ k = 14 ∧ j = 9 ∧ bk = 0) ∨
       (l = 17 ∧ k = 16 ∧ j = 14 ∧ bk = 1))) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have il : i < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt ilb] at ei
  have iv : (eta = 0 ∧ i = 4 ∧ bi = 1) ∨
      (eta = 1 ∧ i = 9 ∧ bi = 0) := by
    rcases ec with e0 | e1
    · exact Or.inl ⟨e0,by omega,by omega⟩
    · exact Or.inr ⟨e1,by omega,by omega⟩
  have kd : (k+1)/10 = 1 := by omega
  have km0 := Nat.mod_add_div (k+1) 10
  have km1 := Nat.mod_add_div (k+bk) 10
  rw [kd] at km0
  rw [_qk] at km1
  have ld : (l+1)/10 = 1 := by omega
  have lm0 := Nat.mod_add_div (l+1) 10
  have lm1 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lm0
  rw [_ql] at lm1
  by_cases j9 : j = 9
  · have b1 : bj = 1 := by omega
    simp only [j9,b1,Nat.reduceAdd,Nat.reduceMod] at ej
    rcases iv with ⟨e0,i4,_⟩ | ⟨e1,i9,bi0⟩
    · omega
    · exact Or.inr ⟨e1,i9,by omega,b1,bi0,
        Or.inl ⟨by omega,by omega,j9,by omega⟩⟩
  · have jd : j/10 = 1 := by omega
    have jm0 := Nat.mod_add_div j 10
    have jm1 := Nat.mod_add_div (j+bj) 10
    rw [jd] at jm0
    rw [_qj] at jm1
    rcases iv with ⟨e0,i4,bi1⟩ | ⟨e1,i9,bi0⟩
    · exact Or.inl ⟨e0,by omega,by omega,by omega,i4,
        by omega,by omega,by omega,bi1⟩
    · exact Or.inr ⟨e1,i9,by omega,by omega,bi0,
        Or.inr ⟨by omega,by omega,by omega,by omega⟩⟩

private theorem first_tail_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixSurvivor s) (hb : a 10 = 0 ∨ a 10 = 11) :
    (a 7 = 9 ∨ a 7 = 14) ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
      (t 7).high = 1 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
  rcases hp with ⟨_rg,_rl,_rh,_rb,_phi,heta,_p,_l,_k,_j,_i,h,g,f,e⟩
  have eh : a 6%10+(5+(s 6).high) = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,
      h.2.2.2,Nat.add_zero] using he 6 (by decide)
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,
      f.2.2.2,Nat.add_zero] using he 8 (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide)
  have hm := Nat.mod_lt (a 6) (by decide : 0 < 10)
  have hcap : a 7 ≤ 15 := by omega
  obtain ⟨gc,fv,ev,bg,bf,be⟩ :=
    tail_below_sixteen (a 7) (a 8) (a 9) (a 10)
      (t 7).high (t 8).high (t 9).high
      (ht 8 (by decide)).1
      (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1
      (ht 9 (by decide)).2.2.1 hcap
      ((ht 7 (by decide)).2.2.2.1.trans g.2.2.1)
      ((ht 8 (by decide)).2.2.2.1.trans f.2.2.1)
      ((ht 9 (by decide)).2.2.2.1.trans e.2.2.1) eg ef ee hb
  have dv : a 10 = 0 := by
    simpa only [ev,be,Nat.reduceAdd,Nat.reduceMod] using ee.symm
  exact ⟨gc,fv,ev,dv,bg,bf,be⟩

private theorem upper_inputs
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixSurvivor s) (hlower : 16 ≤ a 2) (hupper : a 2 ≤ 17) :
    a 1+8 = a 2 ∧ (s 1).high = 0 ∧
      (t 0).overflow = 1 ∧ (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low+2 = a 1+(t 0).high ∧
      (t 1).overflow = 1 ∧ (t 1).low = 0 ∧ (t 1).high ≤ 1 ∧
      (t 1).delay.toNat = (a 1+(t 1).high)%10 := by
  rcases hp with ⟨rg,rl,rhi,rb,phi,_heta,p,_l,_k,_j,_i,_h,_g,_f,_e⟩
  have pbal : (s 1).delay.toNat+(s 1).low = 8+(s 1).high := by
    have pl := p.2.1
    have pd := p.2.2.2
    omega
  obtain ⟨pe,plow,_pnext⟩ := growing_balance (s 1) (t 1) (a 1) 8 (a 2)
    (ht 1 (by decide)) (he 1 (by decide)) p.1
    (by have pl := p.2.1; omega) pbal (by omega) (by omega)
  have er : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,rg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have rm := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  have pcap : a 1 ≤ 12 := by omega
  have ph0 : (s 1).high = 0 := by omega
  have pv : a 1+8 = a 2 := by omega
  have prange : 2 ≤ a 1 ∧ a 1 ≤ 11 := by omega
  obtain ⟨_re,rlow,rnext⟩ := growing_balance (s 0) (t 0) (a 0) 2 (a 1)
    (ht 0 (by decide)) (he 0 (by decide)) rg rl rb
    prange.1 prange.2
  exact ⟨pv,ph0,
    (next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans rg,
    by omega,(ht 0 (by decide)).2.2.1,rnext,
    (next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide))).trans p.1,
    by omega,(ht 1 (by decide)).2.2.1,
    next_delay (s 1) (t 1) (a 1) (ht 1 (by decide)) p.1⟩

private theorem seventeen_upper
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixSurvivor s) (hL : a 2 = 17) :
    (t 0).overflow = 1 ∧ (t 0).low ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = 7+(t 0).high ∧
      Port (t 1) 1 0 0 9 := by
  obtain ⟨pv,ph0,rg,rl,_rhi,rb,pg,pl,phi,pd⟩ :=
    upper_inputs s t a ht he hp (by omega) (by omega)
  have vp : a 1 = 9 := by omega
  have pq := (ht 1 (by decide)).2.2.2.1
  have bh : (t 1).high = 0 := by omega
  have nd : (t 1).delay.toNat = 9 := by
    simpa only [vp,bh,Nat.reduceAdd,Nat.reduceMod] using pd
  exact ⟨rg,rl,by omega,⟨pg,pl,bh,nd⟩⟩

private theorem first_nine_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht' : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (he' : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : SixSurvivor s) (vg : a 7 = 9) : False := by
  have hs := hp
  rcases hp with ⟨_rg,_rl,_rh,_rb,_phi,heta,_p,l,k,j,i,h,_g,_f,_e⟩
  have hbal : (s 6).delay.toNat+(s 6).low = 5+(s 6).high := by
    have hl := h.2.1
    have hd := h.2.2.2
    omega
  obtain ⟨hv,_hlow,_hnext⟩ := growing_balance (s 6) (t 6) (a 6) 5 9
    (ht 6 (by decide)) ((he 6 (by decide)).trans vg)
    h.1 (by have hl := h.2.1; omega) hbal (by decide) (by decide)
  have vh : a 6 = 4+9*(s 6).high := by omega
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 4 (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 4+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,vh] using he 5 (by decide)
  obtain ⟨vl,_vk,_vj,_vi,bl,bk,_bj,_bi⟩ := nine_inputs
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high
    (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1 heta
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) el ek ej ei
  obtain ⟨rg,rl,rb,np⟩ := seventeen_upper s t a ht he hs vl
  have nl : (t 2).low = 1 := by
    simpa only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  have lg : (t 2).overflow = 0 :=
    (next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide))).trans l.1
  have hh : (t 2).high = 0 ∨ ((t 2).high = 1 ∧ (t 3).high = 0) := by
    have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
    rcases ec with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,bk⟩
  exact later_nine_impossible t u b ht' he' rg rl rb np lg nl hh

private theorem high_fourteen_successor
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixSurvivor s)
    (vg : a 7 = 14) (vh : a 6 = 18) (vi : a 5 = 9)
    (vf : a 8 = 9) (ve : a 9 = 0) (vd : a 10 = 0)
    (bl : (t 2).high = 1) (bj : (t 4).high = 1) (bi : (t 5).high = 0)
    (bg : (t 7).high = 1) (bf : (t 8).high = 1) (be : (t 9).high = 0)
    (hc : (a 2 = 16 ∧ a 3 = 14 ∧ a 4 = 9 ∧ (t 3).high = 0) ∨
      (a 2 = 17 ∧ a 3 = 16 ∧ a 4 = 14 ∧ (t 3).high = 1)) :
    SixContinuation a t := by
  have hrange : 16 ≤ a 2 ∧ a 2 ≤ 17 := by
    rcases hc with ⟨v2,_,_,_⟩ | ⟨v2,_,_,_⟩ <;> omega
  obtain ⟨pv,ph0,rg,rl,rhi,rb,pg,pl,phi,pd⟩ :=
    upper_inputs s t a ht he hp hrange.1 hrange.2
  rcases hp with ⟨_rg,_rl,_rh,_rb,_phi,_heta,_p,l,k,j,i,h,g,f,e⟩
  have nl := next_nongrowth_port (s 2) (t 2) (a 2) 1 1
    (ht 2 (by decide)) l.1
    (by rw [l.2.1]; omega) bl
  have ni := next_nongrowth_port (s 5) (t 5) (a 5) 0 0
    (ht 5 (by decide)) i.1
    (by simp only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) bi
  have hbit := (ht 6 (by decide)).2.2.1
  have nh := next_growing_port (s 6) (t 6) (a 6) 1 (t 6).high (8+(t 6).high)
    (ht 6 (by decide)) h.1
    (by simp only [vh,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
    (by rw [vh]; omega)
  have ng := next_nongrowth_port (s 7) (t 7) (a 7) 1 1
    (ht 7 (by decide)) g.1
    (by simp only [vg,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) bg
  have nf := next_growing_port (s 8) (t 8) (a 8) 1 1 0
    (ht 8 (by decide)) f.1
    (by simp only [vf,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) bf
    (by simp only [vf,bf,Nat.reduceAdd,Nat.reduceMod])
  have ne := next_nongrowth_port (s 9) (t 9) (a 9) 0 0
    (ht 9 (by decide)) e.1
    (by simp only [ve,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) be
  refine ⟨vg,vh,vi,vf,ve,vd,rg,rl,rhi,phi,hbit,nl,ni,nh,ng,nf,ne,?_⟩
  rcases hc with ⟨vl,vk,vj,bk⟩ | ⟨vl,vk,vj,bk⟩
  · have vp : a 1 = 8 := by omega
    have nd : (t 1).delay.toNat = 8+(t 1).high := by
      rw [pd,vp]
      exact Nat.mod_eq_of_lt (by omega)
    have np : Port (t 1) 1 0 (t 1).high (8+(t 1).high) := ⟨pg,pl,rfl,nd⟩
    have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 0
      (ht 3 (by decide)) k.1
      (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
    have nj := next_nongrowth_port (s 4) (t 4) (a 4) 0 1
      (ht 4 (by decide)) j.1
      (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) bj
    exact Or.inl ⟨vp,vl,vk,vj,by omega,np,nk,nj⟩
  · have vp : a 1 = 9 := by omega
    have pq := (ht 1 (by decide)).2.2.2.1
    have bp : (t 1).high = 0 := by omega
    have nd : (t 1).delay.toNat = 9 := by
      simpa only [vp,bp,Nat.reduceAdd,Nat.reduceMod] using pd
    have np : Port (t 1) 1 0 0 9 := ⟨pg,pl,bp,nd⟩
    have nk := next_nongrowth_port (s 3) (t 3) (a 3) 1 1
      (ht 3 (by decide)) k.1
      (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
    have nj := next_nongrowth_port (s 4) (t 4) (a 4) 1 1
      (ht 4 (by decide)) j.1
      (by simp only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) bj
    exact Or.inr ⟨vp,vl,vk,vj,by omega,np,nk,nj⟩

private theorem first_fourteen_cases
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht' : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (he' : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : SixSurvivor s) (vg : a 7 = 14)
    (vf : a 8 = 9) (ve : a 9 = 0) (vd : a 10 = 0)
    (bg : (t 7).high = 1) (bf : (t 8).high = 1) (be : (t 9).high = 0) :
    (s 6).high = 1 ∧ SixContinuation a t := by
  have hs := hp
  rcases hp with ⟨_rg,_rl,_rh,_rb,_phi,heta,_p,l,k,j,i,h,_g,_f,_e⟩
  have hbal : (s 6).delay.toNat+(s 6).low = 5+(s 6).high := by
    have hl := h.2.1
    have hd := h.2.2.2
    omega
  obtain ⟨hv,_hlow,_hnext⟩ := growing_balance (s 6) (t 6) (a 6) 5 14
    (ht 6 (by decide)) ((he 6 (by decide)).trans vg)
    h.1 (by have hl := h.2.1; omega) hbal (by decide) (by decide)
  have vh : a 6 = 9+9*(s 6).high := by omega
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 4 (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 9+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,vh] using he 5 (by decide)
  have hc := fourteen_inputs
    (a 2) (a 3) (a 4) (a 5) (t 2).high (t 3).high
    (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1 heta
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1) el ek ej ei
  rcases hc with ⟨_h0,vl,_vk,_vj,_vi,bl,_bk,_bj,_bi⟩ |
      ⟨h1,vi,bl,bj,bi,choices⟩
  · obtain ⟨rg,rl,rb,np⟩ := seventeen_upper s t a ht he hs vl
    have nl : (t 2).low = 1 := by
      simpa only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
    have lg : (t 2).overflow = 0 :=
      (next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide))).trans l.1
    exact False.elim (later_nine_impossible t u b ht' he' rg rl rb np lg nl (Or.inl bl))
  · have vh18 : a 6 = 18 := by omega
    exact ⟨h1,high_fourteen_successor s t a ht he hs vg vh18 vi vf ve vd
      bl bj bi bg bf be choices⟩

/-- Two coherent original columns force the high-H/G14 continuation.
The second column requires no binary output premise. The conclusion
retains both correlated upper alternatives and does not exclude them. -/
theorem six_survivor_two_columns_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 2 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 2 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : SixSurvivor (s 0)) (hb : a 0 10 = 0 ∨ a 0 10 = 11) :
    (s 0 6).high = 1 ∧ SixContinuation (a 0) (s 1) := by
  obtain ⟨gc,vf,ve,vd,bg,bf,be⟩ := first_tail_cases
    (s 0) (s 1) (a 0) (ht 0 (by decide)) (he 0 (by decide)) hp hb
  rcases gc with g9 | g14
  · exact False.elim (first_nine_impossible (s 0) (s 1) (s 2) (a 0) (a 1)
      (ht 0 (by decide)) (he 0 (by decide))
      (ht 1 (by decide)) (he 1 (by decide)) hp g9)
  · exact first_fourteen_cases (s 0) (s 1) (s 2) (a 0) (a 1)
      (ht 0 (by decide)) (he 0 (by decide))
      (ht 1 (by decide)) (he 1 (by decide)) hp g14 vf ve vd bg bf be

#print axioms six_survivor_two_columns_cases
end Direct196Overflow.AZeroLowGUpperSixNext
