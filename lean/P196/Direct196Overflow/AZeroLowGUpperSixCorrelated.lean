import P196.Direct196Overflow.AZeroBinaryTailForcing
import P196.Direct196Overflow.AZeroLowGUpperSixFirstLow
import P196.Direct196Overflow.AZeroElevenFourTail
import P196.Direct196Overflow.AZeroThreeRowDelay
import P196.Direct196Overflow.AZeroAbsorbingLow

/-!
Four original columns on the first SixContinuation arm, with current H.high0.
The same R/P balance removes the independently chosen low P input.
A shared P/L low trap or the exact third G9 continuation remains.
Only the first three D outputs are binary; the fourth column supplies the
accepted small-delay obstruction. No occurrence or family exclusion is asserted.
-/
namespace Direct196Overflow.AZeroLowGUpperSixCorrelated
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGUpperSixNext
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroAbsorbingLow
set_option autoImplicit false
set_option Elab.async false

private def NG (s : State) (l h : Nat) : Prop :=
  s.overflow = 0 ∧ s.low = l ∧ s.high = h

private def GP (s : State) (l d : Nat) : Prop :=
  s.overflow = 1 ∧ s.low = l ∧ s.high ≤ 1 ∧ s.delay.toNat = d+s.high

private def RB (s : State) (b : Nat) : Prop :=
  s.overflow = 1 ∧ s.low ≤ 1 ∧ s.high ≤ 1 ∧
    s.delay.toNat+s.low = b+s.high

private def FirstSixteen (s : Nat → State) : Prop :=
  RB (s 0) 7 ∧ GP (s 1) 1 3 ∧
  NG (s 2) 1 0 ∧ NG (s 3) 0 0 ∧ NG (s 4) 1 1 ∧ NG (s 5) 0 1 ∧
  GP (s 6) 0 7 ∧ NG (s 7) 1 1 ∧ GP (s 8) 1 4 ∧ NG (s 9) 0 1

private def SecondSixteen (s : Nat → State) : Prop :=
  RB (s 0) 2 ∧ Port (s 1) 1 1 0 9 ∧
  NG (s 2) 0 1 ∧ NG (s 3) 0 0 ∧ NG (s 4) 1 1 ∧ NG (s 5) 1 1 ∧
  Port (s 6) 1 0 0 9 ∧ NG (s 7) 1 1 ∧ GP (s 8) 1 4 ∧ NG (s 9) 1 0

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
    (if s.overflow = 0 then (-1 : Int)
     else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx

private theorem emit_n (s t : State) (q z l h : Nat)
    (he : emit s q t.high = z) (hp : NG s l h) :
    (q+l)%10+(q+t.high)%10 = z := by
  simpa only [emit,hp.1,if_true,hp.2.1] using he

private theorem emit_g (s t : State) (q z l d : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 1)
    (hl : s.low = l) (hd : s.delay.toNat = d) :
    (q+l)%10+d = z := by
  simpa only [emit,hg,Nat.one_ne_zero,if_false,hl,hd] using he

private theorem n00 (q b z : Nat) (_hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = z) : 2*q+b = z := by
  have hq0 : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem n11 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : (q+1)%10+(q+b)%10 = z) :
    2*q+1+b = z+20 := by
  have hd : (q+1)/10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q+1) 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [hd] at hm0
  rw [hquot] at hm1
  omega

private theorem n01 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : q%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨ 2*q+b = z+20 := by
  by_cases h9 : q = 9
  · have b1 : b = 1 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
    exact Or.inl ⟨h9,b1,z9⟩
  · have hd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hd] at hm0
    rw [hquot] at hm1
    exact Or.inr (by omega)

private theorem n10 (q b z : Nat) (_hb : b ≤ 1)
    (_hquot : (q+b)/10 = 0) (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
        using he.symm
    exact Or.inl ⟨h9,b0,z9⟩
  · have hq0 : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
    exact Or.inr (by omega)

private theorem ng_next (s t : State) (q l h l' h' : Nat)
    (ht : Transition s q t) (hp : NG s l h)
    (hl : (q+l)/10 = l') (hh : t.high = h') : NG t l' h' := by
  refine ⟨(next_growth s t q ht).trans hp.1,?_,hh⟩
  have hx := next_low s t q ht
  rw [hp.2.1] at hx
  exact hx.trans hl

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

private theorem root_next (s t : State) (q B y : Nat)
    (ht : Transition s q t) (he : emit s q t.high = y)
    (hp : RB s B) (hBy : B ≤ y) (hyB : y ≤ B+9) :
    RB t (y-B) := by
  have hx := growing_balance s t q B y ht he hp.1 hp.2.1 hp.2.2.2 hBy hyB
  refine ⟨(next_growth s t q ht).trans hp.1,?_,ht.2.2.1,?_⟩
  · rw [hx.2.1]
    exact hp.2.2.1
  · have hz := hx.2.2
    omega

private theorem first_sixteen_profile
    (w : Nat → Nat) (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SixContinuation w s) (hw : w 1 = 8)
    (hH : (s 6).high = 0)
    (h16 : a 7 = 16) (hf14 : a 8 = 14) (he5 : a 9 = 5) (hd11 : a 10 = 11) :
    FirstSixteen t := by
  rcases hp with ⟨_wg,_wh,_wi,_wf,_we,_wd,rg,rl,rh,pb,_hb,
    lp,ip,hp,gp,fp,ep,arms⟩
  have first : (s 0).delay.toNat+(s 0).low = 6+(s 0).high ∧
      Port (s 1) 1 0 (s 1).high (8+(s 1).high) ∧
      Port (s 3) 0 1 0 0 ∧ Port (s 4) 0 0 1 0 := by
    rcases arms with ⟨_w1,_w2,_w3,_w4,rb,pp,kp,jp⟩ |
      ⟨w1,_w2,_w3,_w4,_rb,_pp,_kp,_jp⟩
    · exact ⟨rb,pp,kp,jp⟩
    · omega
  obtain ⟨rb,pp,kp,jp⟩ := first
  have l : NG (s 2) 1 1 := ⟨lp.1,lp.2.1,lp.2.2.1⟩
  have k : NG (s 3) 1 0 := ⟨kp.1,kp.2.1,kp.2.2.1⟩
  have j : NG (s 4) 0 1 := ⟨jp.1,jp.2.1,jp.2.2.1⟩
  have i : NG (s 5) 0 0 := ⟨ip.1,ip.2.1,ip.2.2.1⟩
  have g : NG (s 7) 1 1 := ⟨gp.1,gp.2.1,gp.2.2.1⟩
  have e : NG (s 9) 0 0 := ⟨ep.1,ep.2.1,ep.2.2.1⟩
  have hbal : (s 6).delay.toNat+(s 6).low = 9+(s 6).high := by
    rw [hp.2.1,hp.2.2.2]
    omega
  have hx := growing_balance (s 6) (t 6) (a 6) 9 16
    (ht 6 (by decide)) (by simpa only [h16] using he 6 (by decide))
    hp.1 (by simpa only [hp.2.1] using (Nat.le_refl 1)) hbal (by decide) (by decide)
  have a6 : a 6 = 7 := by have h := hx.1; omega
  have ib := (ht 5 (by decide)).2.2.1
  have ie : a 5%10+(a 5+(t 5).high)%10 = 7 := by
    simpa only [Nat.add_zero,a6] using emit_n (s 5) (t 5) (a 5) (a 6) 0 0
      (he 5 (by decide)) i
  have il := n00 (a 5) (t 5).high 7
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2) ie
  have iv : a 5 = 3 ∧ (t 5).high = 1 := by omega
  have jb := (ht 4 (by decide)).2.2.1
  have je : a 4%10+(a 4+(t 4).high)%10 = 3 := by
    simpa only [Nat.add_zero,iv.1] using emit_n (s 4) (t 4) (a 4) (a 5) 0 1
      (he 4 (by decide)) j
  have jc := n01 (a 4) (t 4).high 3 (ht 4 (by decide)).1 jb
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2) je
  have jv : a 4 = 11 ∧ (t 4).high = 1 := by
    rcases jc with h9 | hlin <;> omega
  have kb := (ht 3 (by decide)).2.2.1
  have ke : (a 3+1)%10+(a 3+(t 3).high)%10 = 11 := by
    simpa only [jv.1] using emit_n (s 3) (t 3) (a 3) (a 4) 1 0
      (he 3 (by decide)) k
  have kc := n10 (a 3) (t 3).high 11 kb
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2) ke
  have kv : a 3 = 5 ∧ (t 3).high = 0 := by
    rcases kc with h9 | hlin <;> omega
  have lb := (ht 2 (by decide)).2.2.1
  have le : (a 2+1)%10+(a 2+(t 2).high)%10 = 5 := by
    simpa only [kv.1] using emit_n (s 2) (t 2) (a 2) (a 3) 1 1
      (he 2 (by decide)) l
  have ll := n11 (a 2) (t 2).high 5 (ht 2 (by decide)).1 lb
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2) le
  have lv : a 2 = 12 ∧ (t 2).high = 0 := by omega
  have rdelay : 5 ≤ (s 0).delay.toNat := by omega
  have re : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,rg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have pmin : 5 ≤ a 1 := by omega
  have pbal : (s 1).delay.toNat+(s 1).low = 8+(s 1).high := by
    rw [pp.2.1,pp.2.2.2]
    omega
  have px := growing_balance (s 1) (t 1) (a 1) 8 12
    (ht 1 (by decide)) (by simpa only [lv.1] using he 1 (by decide))
    pp.1 (by simpa only [pp.2.1] using (Nat.zero_le 1)) pbal (by decide) (by decide)
  have pv : a 1 = 13 ∧ (s 1).high = 1 := by have h := px.1; omega
  have r' : RB (t 0) 7 := by
    have z := root_next (s 0) (t 0) (a 0) 6 13
      (ht 0 (by decide)) (by simpa only [pv.1] using he 0 (by decide))
      ⟨rg,rl,rh,rb⟩ (by decide) (by decide)
    exact z
  have p' : GP (t 1) 1 3 := by
    refine ⟨(next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans pp.1,
      px.2.1.trans pv.2,(ht 1 (by decide)).2.2.1,?_⟩
    have z := px.2.2
    have zl := px.2.1.trans pv.2
    omega
  have h' : GP (t 6) 0 7 := by
    refine ⟨(next_growth (s 6) (t 6) (a 6) (ht 6 (by decide))).trans hp.1,
      hx.2.1.trans hH,(ht 6 (by decide)).2.2.1,?_⟩
    have z := hx.2.2
    have zl := hx.2.1.trans hH
    omega
  have gb := (ht 7 (by decide)).2.2.1
  have ge : (a 7+1)%10+(a 7+(t 7).high)%10 = 14 := by
    simpa only [hf14] using emit_n (s 7) (t 7) (a 7) (a 8) 1 1
      (he 7 (by decide)) g
  have gl := n11 (a 7) (t 7).high 14 (ht 7 (by decide)).1 gb
    ((ht 7 (by decide)).2.2.2.1.trans g.2.2) ge
  have gh : (t 7).high = 1 := by omega
  have f' : GP (t 8) 1 4 := by
    have fl := next_low (s 8) (t 8) (a 8) (ht 8 (by decide))
    have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide)) fp.1
    have fb := (ht 8 (by decide)).2.2.1
    rw [hf14,fp.2.1] at fl
    rw [hf14] at fd
    refine ⟨(next_growth (s 8) (t 8) (a 8) (ht 8 (by decide))).trans fp.1,
      by simpa only [Nat.reduceAdd,Nat.reduceDiv] using fl,fb,?_⟩
    omega
  have ee : a 9%10+(a 9+(t 9).high)%10 = 11 := by
    simpa only [Nat.add_zero,hd11] using emit_n (s 9) (t 9) (a 9) (a 10) 0 0
      (he 9 (by decide)) e
  have el := n00 (a 9) (t 9).high 11
    ((ht 9 (by decide)).2.2.2.1.trans e.2.2) ee
  have eh : (t 9).high = 1 := by omega
  exact ⟨r',p',
    ng_next (s 2) (t 2) (a 2) 1 1 1 0 (ht 2 (by decide)) l
      (by simp only [lv.1,Nat.reduceAdd,Nat.reduceDiv]) lv.2,
    ng_next (s 3) (t 3) (a 3) 1 0 0 0 (ht 3 (by decide)) k
      (by simp only [kv.1,Nat.reduceAdd,Nat.reduceDiv]) kv.2,
    ng_next (s 4) (t 4) (a 4) 0 1 1 1 (ht 4 (by decide)) j
      (by simp only [jv.1,Nat.add_zero,Nat.reduceDiv]) jv.2,
    ng_next (s 5) (t 5) (a 5) 0 0 0 1 (ht 5 (by decide)) i
      (by simp only [iv.1,Nat.add_zero,Nat.reduceDiv]) iv.2,
    h',
    ng_next (s 7) (t 7) (a 7) 1 1 1 1 (ht 7 (by decide)) g
      (by simp only [h16,Nat.reduceAdd,Nat.reduceDiv]) gh,
    f',
    ng_next (s 9) (t 9) (a 9) 0 0 0 1 (ht 9 (by decide)) e
      (by simp only [he5,Nat.add_zero,Nat.reduceDiv]) eh⟩

private theorem second_sixteen_profile
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FirstSixteen s)
    (h16 : a 7 = 16) (hf14 : a 8 = 14) (he10 : a 9 = 10) (hd0 : a 10 = 0) :
    LowTrapped (t 1) (t 2) ∨ SecondSixteen t := by
  obtain ⟨r,p,l,k,j,i,h,g,f,e⟩ := hp
  have ib := (ht 5 (by decide)).2.2.1
  have ie : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [Nat.add_zero] using emit_n (s 5) (t 5) (a 5) (a 6) 0 1
      (he 5 (by decide)) i
  have ic := n01 (a 5) (t 5).high (a 6) (ht 5 (by decide)).1 ib
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2) ie
  have imax : a 6 ≤ 17 := by
    have ia := (ht 5 (by decide)).1
    rcases ic with h9 | hlin <;> omega
  have hbal : (s 6).delay.toNat+(s 6).low = 7+(s 6).high := by
    rw [h.2.1,h.2.2.2]
    omega
  have hx := growing_balance (s 6) (t 6) (a 6) 7 16
    (ht 6 (by decide)) (by simpa only [h16] using he 6 (by decide))
    h.1 (by simpa only [h.2.1] using (Nat.zero_le 1)) hbal (by decide) (by decide)
  have hv : a 6 = 9 ∧ (s 6).high = 0 := by have z := hx.1; omega
  have hh : (t 6).high = 0 := by
    have q := (ht 6 (by decide)).2.2.2.1
    rw [hv.1,hv.2] at q
    omega
  have h' : Port (t 6) 1 0 0 9 := by
    refine ⟨(next_growth (s 6) (t 6) (a 6) (ht 6 (by decide))).trans h.1,
      hx.2.1.trans hv.2,hh,?_⟩
    have z := hx.2.2
    have zl := hx.2.1.trans hv.2
    omega
  have iv : (a 5 = 9 ∧ (t 5).high = 1) ∨
      (a 5 = 14 ∧ (t 5).high = 1) := by
    rcases ic with h9 | hlin
    · exact Or.inl ⟨h9.1,h9.2.1⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have jb := (ht 4 (by decide)).2.2.1
  have jl := n11 (a 4) (t 4).high (a 5) (ht 4 (by decide)).1 jb
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2)
    (emit_n (s 4) (t 4) (a 4) (a 5) 1 1 (he 4 (by decide)) j)
  have kb := (ht 3 (by decide)).2.2.1
  have ke : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [Nat.add_zero] using emit_n (s 3) (t 3) (a 3) (a 4) 0 0
      (he 3 (by decide)) k
  have kl := n00 (a 3) (t 3).high (a 4)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2) ke
  have lb := (ht 2 (by decide)).2.2.1
  have lc := n10 (a 2) (t 2).high (a 3) lb
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2)
    (emit_n (s 2) (t 2) (a 2) (a 3) 1 0 (he 2 (by decide)) l)
  have middle :
      (a 5 = 9 ∧ a 4 = 14 ∧ a 3 = 7 ∧ a 2 = 3 ∧
        (t 5).high = 1 ∧ (t 4).high = 0 ∧ (t 3).high = 0 ∧ (t 2).high = 0) ∨
      (a 5 = 14 ∧ a 4 = 16 ∧ a 3 = 8 ∧ a 2 = 3 ∧
        (t 5).high = 1 ∧ (t 4).high = 1 ∧ (t 3).high = 0 ∧ (t 2).high = 1) := by
    rcases iv with i9 | i14
    · rcases lc with h9 | hlin
      · omega
      · exact Or.inl ⟨i9.1,by omega,by omega,by omega,i9.2,by omega,by omega,by omega⟩
    · rcases lc with h9 | hlin
      · omega
      · exact Or.inr ⟨i14.1,by omega,by omega,by omega,i14.2,by omega,by omega,by omega⟩
  have a2 : a 2 = 3 := by rcases middle with z | z <;> omega
  have pe : (a 1+1)%10+(3+(s 1).high) = 3 := by
    simpa only [a2] using emit_g (s 1) (t 1) (a 1) (a 2) 1 (3+(s 1).high)
      (he 1 (by decide)) p.1 p.2.1 p.2.2.2
  have ph : (s 1).high = 0 := by omega
  have pq := (ht 1 (by decide)).2.2.2.1
  have pb := (ht 1 (by decide)).2.2.1
  have pv : a 1 = 9 ∧ (t 1).high = 0 := by omega
  have p' : Port (t 1) 1 1 0 9 := by
    have pl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    have pd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide)) p.1
    refine ⟨(next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans p.1,
      ?_,pv.2,?_⟩
    · simpa only [pv.1,p.2.1,Nat.reduceAdd,Nat.reduceDiv] using pl
    · simpa only [pv.1,pv.2,Nat.add_zero,Nat.reduceMod] using pd
  rcases middle with ⟨_i9,_j14,_k7,_l3,_ih,_jh,_kh,lh⟩ |
    ⟨i14,j16,k8,l3,ih,jh,kh,lh⟩
  · exact Or.inl ⟨p'.1,p'.2.1,p'.2.2.1,p'.2.2.2,lh⟩
  · have r' : RB (t 0) 2 := by
      exact root_next (s 0) (t 0) (a 0) 7 9 (ht 0 (by decide))
        (by simpa only [pv.1] using he 0 (by decide)) r (by decide) (by decide)
    have gb := (ht 7 (by decide)).2.2.1
    have gl := n11 (a 7) (t 7).high (a 8) (ht 7 (by decide)).1 gb
      ((ht 7 (by decide)).2.2.2.1.trans g.2.2)
      (emit_n (s 7) (t 7) (a 7) (a 8) 1 1 (he 7 (by decide)) g)
    have gh : (t 7).high = 1 := by omega
    have f' : GP (t 8) 1 4 := by
      have fl := next_low (s 8) (t 8) (a 8) (ht 8 (by decide))
      have fd := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide)) f.1
      have fb := (ht 8 (by decide)).2.2.1
      rw [hf14,f.2.1] at fl
      rw [hf14] at fd
      refine ⟨(next_growth (s 8) (t 8) (a 8) (ht 8 (by decide))).trans f.1,
        by simpa only [Nat.reduceAdd,Nat.reduceDiv] using fl,fb,?_⟩
      omega
    have ee : a 9%10+(a 9+(t 9).high)%10 = 0 := by
      simpa only [Nat.add_zero,hd0] using emit_n (s 9) (t 9) (a 9) (a 10) 0 1
        (he 9 (by decide)) e
    have eb := (ht 9 (by decide)).2.2.1
    have ec := n01 (a 9) (t 9).high 0 (ht 9 (by decide)).1 eb
      ((ht 9 (by decide)).2.2.2.1.trans e.2.2) ee
    have eh : (t 9).high = 0 := by
      rcases ec with h9 | hlin <;> omega
    exact Or.inr ⟨r',p',
      ng_next (s 2) (t 2) (a 2) 1 0 0 1 (ht 2 (by decide)) l
        (by simp only [l3,Nat.reduceAdd,Nat.reduceDiv]) lh,
      ng_next (s 3) (t 3) (a 3) 0 0 0 0 (ht 3 (by decide)) k
        (by simp only [k8,Nat.add_zero,Nat.reduceDiv]) kh,
      ng_next (s 4) (t 4) (a 4) 1 1 1 1 (ht 4 (by decide)) j
        (by simp only [j16,Nat.reduceAdd,Nat.reduceDiv]) jh,
      ng_next (s 5) (t 5) (a 5) 0 1 1 1 (ht 5 (by decide)) i
        (by simp only [i14,Nat.add_zero,Nat.reduceDiv]) ih,
      h',
      ng_next (s 7) (t 7) (a 7) 1 1 1 1 (ht 7 (by decide)) g
        (by simp only [h16,Nat.reduceAdd,Nat.reduceDiv]) gh,
      f',
      ng_next (s 9) (t 9) (a 9) 0 1 1 0 (ht 9 (by decide)) e
        (by simp only [he10,Nat.add_zero,Nat.reduceDiv]) eh⟩

private theorem four_delay_to_five (q b phi : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hp : phi ≤ 1)
    (hquot : (q+b)/10 = phi) (hem : (q+1)%10+(4+phi) = 5) :
    (phi = 0 ∧ q = 0) ∨ (phi = 1 ∧ q = 9) := by
  have pc : phi = 0 ∨ phi = 1 := by omega
  rcases pc with p0 | p1
  · have qlt : q < 10 := by omega
    have qnine : q ≠ 9 := by
      intro h9
      simp only [h9,p0,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    have qnext : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt qnext] at hem
    exact Or.inl ⟨p0,by omega⟩
  · have qdiv : (q+1)/10 = 1 := by omega
    have hm := Nat.mod_add_div (q+1) 10
    rw [qdiv] at hm
    exact Or.inr ⟨p1,by omega⟩

private theorem third_binary_nine
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : SecondSixteen s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 7 = 9 ∧ a 1 = 3 ∧ a 2 = 13 ∧ a 3 = 7 ∧ a 4 = 14 ∧
      a 5 = 9 ∧ a 6 = 0 ∧ a 8 = 0 ∧ a 9 = 5 ∧ a 10 = 11 := by
  obtain ⟨_r,p,l,k,j,i,h,g,f,e⟩ := hp
  have eb := (ht 9 (by decide)).2.2.1
  have ec := n10 (a 9) (t 9).high (a 10) eb
    ((ht 9 (by decide)).2.2.2.1.trans e.2.2)
    (emit_n (s 9) (t 9) (a 9) (a 10) 1 0 (he 9 (by decide)) e)
  have ev : a 9 = 5 ∧ (t 9).high = 0 ∧ a 10 = 11 := by
    rcases ec with h9 | hlin
    · rcases hb with h0 | h11 <;> omega
    · rcases hb with h0 | h11
      · omega
      · exact ⟨by omega,by omega,h11⟩
  have fe : (a 8+1)%10+(4+(s 8).high) = 5 := by
    simpa only [ev.1] using emit_g (s 8) (t 8) (a 8) (a 9) 1 (4+(s 8).high)
      (he 8 (by decide)) f.1 f.2.1 f.2.2.2
  have fc := four_delay_to_five (a 8) (t 8).high (s 8).high
    (ht 8 (by decide)).1 (ht 8 (by decide)).2.2.1 f.2.2.1
    (ht 8 (by decide)).2.2.2.1 fe
  have gb := (ht 7 (by decide)).2.2.1
  have gl := n11 (a 7) (t 7).high (a 8) (ht 7 (by decide)).1 gb
    ((ht 7 (by decide)).2.2.2.1.trans g.2.2)
    (emit_n (s 7) (t 7) (a 7) (a 8) 1 1 (he 7 (by decide)) g)
  have gc : (a 7 = 9 ∧ a 8 = 0) ∨ (a 7 = 14 ∧ a 8 = 9) := by
    rcases fc with f0 | f9
    · exact Or.inl ⟨by omega,f0.2⟩
    · exact Or.inr ⟨by omega,f9.2⟩
  have heq : a 6%10+9 = a 7 := by
    simpa only [Nat.add_zero] using emit_g (s 6) (t 6) (a 6) (a 7) 0 9
      (he 6 (by decide)) h.1 h.2.1 h.2.2.2
  have hquot : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide)).2.2.2.1.trans h.2.2.1
  have hlt : a 6 < 10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at heq
  have ib := (ht 5 (by decide)).2.2.1
  have il := n11 (a 5) (t 5).high (a 6) (ht 5 (by decide)).1 ib
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2)
    (emit_n (s 5) (t 5) (a 5) (a 6) 1 1 (he 5 (by decide)) i)
  have jb := (ht 4 (by decide)).2.2.1
  have jl := n11 (a 4) (t 4).high (a 5) (ht 4 (by decide)).1 jb
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2)
    (emit_n (s 4) (t 4) (a 4) (a 5) 1 1 (he 4 (by decide)) j)
  have kb := (ht 3 (by decide)).2.2.1
  have ke : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [Nat.add_zero] using emit_n (s 3) (t 3) (a 3) (a 4) 0 0
      (he 3 (by decide)) k
  have kl := n00 (a 3) (t 3).high (a 4)
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2) ke
  have middle :
      (a 7 = 9 ∧ a 8 = 0 ∧ a 6 = 0 ∧ a 5 = 9 ∧ a 4 = 14 ∧
        a 3 = 7 ∧ (t 3).high = 0) ∨
      (a 7 = 14 ∧ a 8 = 9 ∧ a 6 = 5 ∧ a 5 = 12 ∧ a 4 = 15 ∧
        a 3 = 7 ∧ (t 3).high = 1) := by
    rcases gc with g9 | g14
    · exact Or.inl ⟨g9.1,g9.2,by omega,by omega,by omega,by omega,by omega⟩
    · exact Or.inr ⟨g14.1,g14.2,by omega,by omega,by omega,by omega,by omega⟩
  have a3 : a 3 = 7 := by rcases middle with z | z <;> omega
  have lb := (ht 2 (by decide)).2.2.1
  have le : a 2%10+(a 2+(t 2).high)%10 = 7 := by
    simpa only [Nat.add_zero,a3] using emit_n (s 2) (t 2) (a 2) (a 3) 0 1
      (he 2 (by decide)) l
  have lc := n01 (a 2) (t 2).high 7 (ht 2 (by decide)).1 lb
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2) le
  have lv : a 2 = 13 ∧ (t 2).high = 1 := by
    rcases lc with h9 | hlin <;> omega
  have pbal : (s 1).delay.toNat+(s 1).low = 10+(s 1).high := by
    have pl := p.2.1
    have ph := p.2.2.1
    have pd := p.2.2.2
    omega
  have px := growing_balance (s 1) (t 1) (a 1) 10 13
    (ht 1 (by decide)) (by simpa only [lv.1] using he 1 (by decide))
    p.1 (by simpa only [p.2.1] using (Nat.le_refl 1)) pbal (by decide) (by decide)
  have pv : a 1 = 3 := by have z := px.1; have ph := p.2.2.1; omega
  rcases middle with ⟨g9,f0,h0,i9,j14,k7,_kh⟩ |
    ⟨_g14,_f9,_h5,_i12,_j15,_k7,kh⟩
  · exact ⟨g9,pv,lv.1,k7,j14,i9,h0,f0,ev.1,ev.2.2⟩
  · have pg : (t 1).overflow = 1 :=
      (next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans p.1
    have pl : (t 1).low = 0 := px.2.1.trans p.2.2.1
    have pd : (t 1).delay.toNat ≤ 4 := by
      have z := px.2.2
      have pb := (ht 1 (by decide)).2.2.1
      omega
    have lg : (t 2).overflow = 0 :=
      (next_growth (s 2) (t 2) (a 2) (ht 2 (by decide))).trans l.1
    have ll : (t 2).low = 1 := by
      simpa only [lv.1,l.2.1,Nat.add_zero,Nat.reduceDiv] using
        next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
    exact False.elim (AZeroThreeRowDelay.no_small_delay_column
      (t 1) (t 2) (t 3) (u 1) (u 2) (u 3) (b 1) (b 2) (b 3)
      (htn 1 (by decide)) (htn 2 (by decide)) (htn 3 (by decide))
      (hen 1 (by decide)) (hen 2 (by decide)) pg lg ll lv.2 kh pd)

/-- Four SAME original columns retain the P/L low-trap alternative, or
force the exact third G9 column. The fourth D output is unrestricted. -/
theorem first_arm_low_H_four_columns
    (w : Nat → Nat) (s t u v z : Nat → State) (a b c d : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (htm : ∀ r, r < 10 → Transition (u r) (c r) (v r))
    (hem : ∀ r, r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (htk : ∀ r, r < 10 → Transition (v r) (d r) (z r))
    (hek : ∀ r, r < 10 → emit (v r) (d r) (z r).high = d (r+1))
    (hp : SixContinuation w s) (hw : w 1 = 8) (hH : (s 6).high = 0)
    (hb : a 10 = 0 ∨ a 10 = 11) (hbn : b 10 = 0 ∨ b 10 = 11)
    (hbm : c 10 = 0 ∨ c 10 = 11) :
    LowTrapped (u 1) (u 2) ∨
      (a 7 = 16 ∧ b 7 = 16 ∧ c 7 = 9 ∧
       c 1 = 3 ∧ c 2 = 13 ∧ c 3 = 7 ∧ c 4 = 14 ∧ c 5 = 9 ∧
       c 6 = 0 ∧ c 8 = 0 ∧ c 9 = 5 ∧ c 10 = 11) := by
  have hp0 := hp
  rcases hp0 with ⟨_wg,_wh,_wi,_wf,_we,_wd,_rg,_rl,_rh,_pb,_hb,
    _l,_i,_h,g,f,e,_arms⟩
  have hg : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1 :=
    ⟨g.1,g.2.1,g.2.2.1⟩
  have hf : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0 := f
  have he0 : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0 :=
    ⟨e.1,e.2.1,e.2.2.1⟩
  have gc := AZeroBinaryTailForcing.terminal_three_inputs_public
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide)) (ht 8 (by decide)) (ht 9 (by decide))
    (he 7 (by decide)) (he 8 (by decide)) (he 9 (by decide)) hg hf he0 hb
  have a16 : a 7 = 16 := by
    rcases gc with a14 | a16
    · exact False.elim (AZeroLowGUpperSixFirstLow.first_arm_low_H_fourteen_impossible
        w s t u a b ht he htn hen hp hw hH a14)
    · exact a16
  have tail : a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11 ∧
      b 7 = 16 ∧ b 8 = 14 ∧ b 9 = 10 ∧ b 10 = 0 := by
    simpa only [Nat.reduceAdd] using
      AZeroElevenFourTail.sixteen_then_two_binary_columns
        (fun r => s (7+r)) (fun r => t (7+r))
        (fun r => u (7+r)) (fun r => v (7+r))
        (fun r => a (7+r)) (fun r => b (7+r)) (fun r => c (7+r))
        (by intro r hr; exact ht (7+r) (by omega))
        (by intro r hr; simpa only [Nat.add_assoc] using he (7+r) (by omega))
        (by intro r hr; exact htn (7+r) (by omega))
        (by intro r hr; simpa only [Nat.add_assoc] using hen (7+r) (by omega))
        (by intro r hr; exact htm (7+r) (by omega))
        (by intro r hr; simpa only [Nat.add_assoc] using hem (7+r) (by omega))
        hg ⟨f.1,f.2.1,f.2.2.2⟩ he0 a16 hb hbn hbm
  obtain ⟨af14,ae5,ad11,bg16,bf14,be10,bd0⟩ := tail
  have first := first_sixteen_profile w s t a ht he hp hw hH a16 af14 ae5 ad11
  rcases second_sixteen_profile t u b htn hen first bg16 bf14 be10 bd0 with trap | second
  · exact Or.inl trap
  · exact Or.inr ⟨a16,bg16,
      third_binary_nine u v z c d htm hem htk hek second hbm⟩

#print axioms first_arm_low_H_four_columns
end Direct196Overflow.AZeroLowGUpperSixCorrelated
