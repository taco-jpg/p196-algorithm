import P196.Direct196Overflow.AZeroSecondHold
import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
The long SAME-row neutral route cannot have a third initial hold.
The existing literal Agent107 transitions supply all scalar equations.
No new graph, freely chosen carry path, or complete-palindrome premise is used.
The surviving initial route prefix is 9,9,14,14; a later state3 hold9 is allowed.
-/
namespace Direct196Overflow.AZeroThirdHold
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
set_option autoImplicit false
set_option Elab.async false

private theorem nongrowth_data (l h x y : Nat) (s r : State)
    (hg : s.overflow = 0) (hl : s.low = l) (hh : s.high = h)
    (ht : Transition s x r) (he : emit s x r.high = y) :
    x ≤ 18 ∧ r.high ≤ 1 ∧ (x + r.high) / 10 = h ∧
      r.low = (x + l) / 10 ∧
      y = (x + l) % 10 + (x + r.high) % 10 := by
  refine ⟨ht.1, ht.2.2.1, ?_, ?_, ?_⟩
  · exact ht.2.2.2.1.trans hh
  · have hr := congrArg State.low ht.2.2.2.2
    simpa only [nextState, hl] using hr
  · simpa only [emit, hg, if_pos rfl, hl] using he.symm

private theorem overflow_data (l h z x y : Nat) (s r : State)
    (hg : s.overflow = 1) (hl : s.low = l) (hh : s.high = h)
    (hd : s.delay.toNat = z)
    (ht : Transition s x r) (he : emit s x r.high = y) :
    x ≤ 18 ∧ r.high ≤ 1 ∧ (x + r.high) / 10 = h ∧
      r.low = (x + l) / 10 ∧
      r.delay.toNat = (x + r.high) % 10 ∧
      y = (x + l) % 10 + z := by
  refine ⟨ht.1, ht.2.2.1, ?_, ?_, ?_, ?_⟩
  · exact ht.2.2.2.1.trans hh
  · have hr := congrArg State.low ht.2.2.2.2
    simpa only [nextState, hl] using hr
  · have hr := congrArg (fun u : State => u.delay.toNat) ht.2.2.2.2
    simpa [nextState, hg] using hr
  · simpa only [emit, hg, Nat.one_ne_zero, if_false, hl, hd] using he.symm

private theorem overflow_three_input (p h x b : Nat)
    (_hp : p = 2 ∨ p = 11) (_hh : h ≤ 1) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hc : (x+b)/10 = h)
    (_he : 3 = (x+p/10)%10 + (p+h)%10) : x = 1 ∨ x = 10 := by
  rcases _hp with rfl | rfl <;>
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;>
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.add_zero] at _he _hc <;>
    omega

/-- The actual preceding source coefficient is2 or11. If its next two
overflow emissions are3 and at least11, the second is exactly11 and
the following overflow port is (low0,high1,delay0). -/
private theorem overflow_three_then_large
    (p x y z : Nat) (s r u : State)
    (hp : p = 2 ∨ p = 11) (hh : s.high ≤ 1)
    (hs : s.overflow = 1) (hr : r.overflow = 1)
    (hl : s.low = p / 10)
    (hd : s.delay.toNat = (p + s.high) % 10)
    (ht : Transition s x r) (he : emit s x r.high = 3)
    (ht' : Transition r y u) (he' : emit r y u.high = z)
    (hz : 11 ≤ z) :
    z = 11 ∧ y = 9 ∧ u.low = 0 ∧ u.high = 1 ∧ u.delay.toNat = 0 := by
  obtain ⟨hx,hrh,hxc,hrl,hrd,hxe⟩ :=
    overflow_data (p / 10) s.high ((p + s.high) % 10) x 3 s r
      hs hl rfl hd ht he
  have hpl : p / 10 ≤ 1 := by omega
  have hxcase : x = 1 ∨ x = 10 :=
    overflow_three_input p s.high x r.high hp hh hx hrh hxc hxe
  rcases hxcase with hxone | hxten
  · have hrl0 : r.low = 0 := by omega
    have hrd' : r.delay.toNat = 1 + r.high := by omega
    obtain ⟨hy,huh,hyc,hul,hud,hye⟩ :=
      overflow_data 0 r.high (1 + r.high) y z r u hr hrl0 rfl hrd' ht' he'
    have hy9 : y = 9 := by omega
    have hu1 : u.high = 1 := by omega
    refine ⟨by omega,hy9,?_,hu1,?_⟩
    · rw [hy9] at hul
      exact hul
    · rw [hy9,hu1] at hud
      exact hud
  · have hrl1 : r.low = 1 := by omega
    have hrd' : r.delay.toNat = r.high := by omega
    obtain ⟨hy,huh,hyc,hul,hud,hye⟩ :=
      overflow_data 1 r.high r.high y z r u hr hrl1 rfl hrd' ht' he'
    have hm : (y + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
    omega

/-- A bounded scalar arithmetic certificate; no transducer row is searched. -/
private theorem fixed_nongrowth (l h y v lo hi x : Nat) (s r : State)
    (hg : s.overflow = 0) (hl : s.low = l) (hh : s.high = h)
    (ht : Transition s x r) (he : emit s x r.high = y)
    (hcheck : ∀ a : Fin 19, ∀ b : Fin 2,
      (a.val+b.val)/10 = h →
      y = (a.val+l)%10 + (a.val+b.val)%10 →
      a.val = v ∧ (a.val+l)/10 = lo ∧ b.val = hi) :
    x = v ∧ r.low = lo ∧ r.high = hi := by
  obtain ⟨hx,hb,hc,hrl,hout⟩ := nongrowth_data l h x y s r hg hl hh ht he
  have h := hcheck ⟨x,by omega⟩ ⟨r.high,by omega⟩ hc hout
  exact ⟨h.1,hrl.trans h.2.1,h.2.2⟩

private structure Strip where
  a : Nat → Nat
  b : Nat → Nat
  c : Nat → Nat
  d : Nat → Nat
  e : Nat → Nat
  pb : Nat → State
  pc : Nat → State
  pd : Nat → State
  pe : Nat → State
  bg : ∀ i, i < 5 → (pb i).overflow = 0
  cg : ∀ i, i < 5 → (pc i).overflow = 0
  dg : ∀ i, i < 5 → (pd i).overflow = 0
  eg : ∀ i, i < 5 → (pe i).overflow = 1
  bt : ∀ i, i < 5 → Transition (pb i) (b i) (pb (i+1))
  ct : ∀ i, i < 5 → Transition (pc i) (c i) (pc (i+1))
  dt : ∀ i, i < 5 → Transition (pd i) (d i) (pd (i+1))
  et : ∀ i, i < 5 → Transition (pe i) (e i) (pe (i+1))
  be : ∀ i, i < 5 → emit (pb i) (b i) (pb (i+1)).high = a i
  ce : ∀ i, i < 5 → emit (pc i) (c i) (pc (i+1)).high = b i
  de : ∀ i, i < 5 → emit (pd i) (d i) (pd (i+1)).high = c i
  ee : ∀ i, i < 5 → emit (pe i) (e i) (pe (i+1)).high = d i

private theorem b_fixed (S : Strip) (i l h y v lo hi : Nat)
    (hi5 : i < 5) (hl : (S.pb i).low = l) (hh : (S.pb i).high = h)
    (hy : S.a i = y) (hcheck : ∀ a : Fin 19, ∀ b : Fin 2,
      (a.val+b.val)/10 = h →
      y = (a.val+l)%10 + (a.val+b.val)%10 →
      a.val = v ∧ (a.val+l)/10 = lo ∧ b.val = hi) :
    S.b i = v ∧ (S.pb (i+1)).low = lo ∧ (S.pb (i+1)).high = hi := by
  exact fixed_nongrowth l h y v lo hi (S.b i) (S.pb i) (S.pb (i+1))
    (S.bg i hi5) hl hh (S.bt i hi5) ((S.be i hi5).trans hy) hcheck

private theorem c_fixed (S : Strip) (i l h y v lo hi : Nat)
    (hi5 : i < 5) (hl : (S.pc i).low = l) (hh : (S.pc i).high = h)
    (hy : S.b i = y) (hcheck : ∀ a : Fin 19, ∀ b : Fin 2,
      (a.val+b.val)/10 = h →
      y = (a.val+l)%10 + (a.val+b.val)%10 →
      a.val = v ∧ (a.val+l)/10 = lo ∧ b.val = hi) :
    S.c i = v ∧ (S.pc (i+1)).low = lo ∧ (S.pc (i+1)).high = hi := by
  exact fixed_nongrowth l h y v lo hi (S.c i) (S.pc i) (S.pc (i+1))
    (S.cg i hi5) hl hh (S.ct i hi5) ((S.ce i hi5).trans hy) hcheck

private theorem d_fixed (S : Strip) (i l h y v lo hi : Nat)
    (hi5 : i < 5) (hl : (S.pd i).low = l) (hh : (S.pd i).high = h)
    (hy : S.c i = y) (hcheck : ∀ a : Fin 19, ∀ b : Fin 2,
      (a.val+b.val)/10 = h →
      y = (a.val+l)%10 + (a.val+b.val)%10 →
      a.val = v ∧ (a.val+l)/10 = lo ∧ b.val = hi) :
    S.d i = v ∧ (S.pd (i+1)).low = lo ∧ (S.pd (i+1)).high = hi := by
  exact fixed_nongrowth l h y v lo hi (S.d i) (S.pd i) (S.pd (i+1))
    (S.dg i hi5) hl hh (S.dt i hi5) ((S.de i hi5).trans hy) hcheck


private theorem overflow_one_input (x b : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : (x+b)/10 = 1)
    (_he : 1 = x%10) : x = 11 := by omega

private theorem overflow_zero_input (x b : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : (x+b)/10 = 1)
    (_he : 0 = x%10) : x = 10 := by omega

private theorem six_overflow_delay_le (x h b : Nat)
    (_hx : x ≤ 18) (_hh : h ≤ 1) (_hb : b ≤ 1)
    (_hc : (x+b)/10 = h) (_he : 6 = (x+1)%10 + (1+h)) :
    (x+b)%10 ≤ 5 := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> omega

private theorem overflow_output_bound (x l z y : Nat)
    (_he : y = (x+l)%10 + z) : y ≤ 9+z := by
  have := Nat.mod_lt (x+l) (by decide : 0 < 10)
  omega

private theorem zero_one_nine_fourteen (x b y : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : (x+b)/10 = 1)
    (_he : y = x%10+(x+b)%10) (_hy : y = 9 ∨ y = 14) :
    x = 9 ∨ x = 14 ∨ x = 17 := by omega

private theorem zero_zero_nine_fourteen_seventeen (x b y : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : (x+b)/10 = 0)
    (_he : y = x%10+(x+b)%10) (_hy : y = 9 ∨ y = 14 ∨ y = 17) :
    x = 4 ∨ x = 7 ∨ x = 8 := by omega

private theorem zero_one_four_seven_eight (x b y : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : (x+b)/10 = 1)
    (_he : y = x%10+(x+b)%10) (_hy : y = 4 ∨ y = 7 ∨ y = 8) :
    12 ≤ x := by omega

private theorem initial_large_scalar (a b c d hb hc hd : Nat)
    (_ha : a = 9 ∨ a = 14)
    (_bb : b ≤ 18) (_cb : c ≤ 18) (_db : d ≤ 18)
    (_bh : hb ≤ 1) (_ch : hc ≤ 1) (_dh : hd ≤ 1)
    (_bc : (b+hb)/10 = 0) (_cc : (c+hc)/10 = 0) (_dc : (d+hd)/10 = 1)
    (_bo : a = (b+1)%10+(b+hb)%10)
    (_co : b = c%10+(c+hc)%10)
    (_do_ : c = d%10+(d+hd)%10) : 11 ≤ d := by omega

private theorem initial_ports (S : Strip) (p : Nat)
    (hbl : (S.pb 0).low = 1) (hbh : (S.pb 0).high = 1)
    (hcl : (S.pc 0).low = 0) (hch : (S.pc 0).high = 0)
    (hdl : (S.pd 0).low = 0) (hdh : (S.pd 0).high = 0)
    (hp : p = 2 ∨ p = 11) (heh : (S.pe 0).high ≤ 1)
    (hel : (S.pe 0).low = p/10)
    (hed : (S.pe 0).delay.toNat = (p+(S.pe 0).high)%10)
    (ha0 : S.a 0 = 9) (ha1 : S.a 1 = 9 ∨ S.a 1 = 14) :
    (S.pb 1).low = 1 ∧ (S.pb 1).high = 0 ∧
    (S.pc 1).low = 0 ∧ (S.pc 1).high = 0 ∧
    (S.pd 1).low = 0 ∧ (S.pd 1).high = 1 ∧
    S.d 1 = 11 ∧
    (S.pe 2).low = 0 ∧ (S.pe 2).high = 1 ∧ (S.pe 2).delay.toNat = 0 := by
  obtain ⟨bv0,bl1,bh1⟩ := b_fixed S 0 1 1 9 14 1 0
    (by decide) hbl hbh ha0 (by decide +kernel)
  obtain ⟨cv0,cl1,ch1⟩ := c_fixed S 0 0 0 14 7 0 0
    (by decide) hcl hch bv0 (by decide +kernel)
  obtain ⟨dv0,dl1,dh1⟩ := d_fixed S 0 0 0 7 3 0 1
    (by decide) hdl hdh cv0 (by decide +kernel)
  obtain ⟨bb,bh,bc,_,bo⟩ :=
    nongrowth_data 1 0 (S.b 1) (S.a 1) (S.pb 1) (S.pb 2)
      (S.bg 1 (by decide)) bl1 bh1 (S.bt 1 (by decide)) (S.be 1 (by decide))
  obtain ⟨cb,ch,cc,_,co⟩ :=
    nongrowth_data 0 0 (S.c 1) (S.b 1) (S.pc 1) (S.pc 2)
      (S.cg 1 (by decide)) cl1 ch1 (S.ct 1 (by decide)) (S.ce 1 (by decide))
  obtain ⟨db,dh,dc,_,do_⟩ :=
    nongrowth_data 0 1 (S.d 1) (S.c 1) (S.pd 1) (S.pd 2)
      (S.dg 1 (by decide)) dl1 dh1 (S.dt 1 (by decide)) (S.de 1 (by decide))
  have hz := initial_large_scalar (S.a 1) (S.b 1) (S.c 1) (S.d 1)
    (S.pb 2).high (S.pc 2).high (S.pd 2).high
    ha1 bb cb db bh ch dh bc cc dc bo
    (by simpa only [Nat.add_zero] using co)
    (by simpa only [Nat.add_zero] using do_)
  obtain ⟨dv1,_,el2,eh2,ed2⟩ :=
    overflow_three_then_large p (S.e 0) (S.e 1) (S.d 1)
      (S.pe 0) (S.pe 1) (S.pe 2) hp heh
      (S.eg 0 (by decide)) (S.eg 1 (by decide)) hel hed
      (S.et 0 (by decide)) ((S.ee 0 (by decide)).trans dv0)
      (S.et 1 (by decide)) (S.ee 1 (by decide)) hz
  exact ⟨bl1,bh1,cl1,ch1,dl1,dh1,dv1,el2,eh2,ed2⟩

private theorem column_one_after_nine (S : Strip)
    (hbl : (S.pb 1).low = 1) (hbh : (S.pb 1).high = 0)
    (hcl : (S.pc 1).low = 0) (hch : (S.pc 1).high = 0)
    (hdl : (S.pd 1).low = 0) (hdh : (S.pd 1).high = 1)
    (ha : S.a 1 = 9) (hd : S.d 1 = 11) :
    (S.pb 2).low = 0 ∧ (S.pb 2).high = 0 ∧
    (S.pc 2).low = 0 ∧ (S.pc 2).high = 0 ∧
    (S.pd 2).low = 1 ∧ (S.pd 2).high = 0 := by
  obtain ⟨bb,bh,bc,bl,bo⟩ :=
    nongrowth_data 1 0 (S.b 1) 9 (S.pb 1) (S.pb 2)
      (S.bg 1 (by decide)) hbl hbh (S.bt 1 (by decide))
      ((S.be 1 (by decide)).trans ha)
  obtain ⟨cb,ch,cc,cl,co⟩ :=
    nongrowth_data 0 0 (S.c 1) (S.b 1) (S.pc 1) (S.pc 2)
      (S.cg 1 (by decide)) hcl hch (S.ct 1 (by decide)) (S.ce 1 (by decide))
  obtain ⟨db,dh,dc,dl,do_⟩ :=
    nongrowth_data 0 1 (S.d 1) (S.c 1) (S.pd 1) (S.pd 2)
      (S.dg 1 (by decide)) hdl hdh (S.dt 1 (by decide)) (S.de 1 (by decide))
  rw [hd] at dc dl do_
  have cv : S.c 1 ≤ 3 := by omega
  have bv : S.b 1 ≤ 7 := by omega
  have b4 : S.b 1 = 4 := by omega
  have c2 : S.c 1 = 2 := by omega
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem short_fourteen_impossible (S : Strip)
    (hbl : (S.pb 2).low = 0) (hbh : (S.pb 2).high = 1)
    (hcl : (S.pc 2).low = 0) (hch : (S.pc 2).high = 0)
    (hdl : (S.pd 2).low = 1) (hdh : (S.pd 2).high = 1)
    (hel : (S.pe 2).low = 0) (heh : (S.pe 2).high = 1)
    (hed : (S.pe 2).delay.toNat = 0) (ha : S.a 2 = 14) : False := by
  obtain ⟨bv,_,_⟩ := b_fixed S 2 0 1 14 17 1 0
    (by decide) hbl hbh ha (by decide +kernel)
  obtain ⟨cv,_,_⟩ := c_fixed S 2 0 0 17 8 0 1
    (by decide) hcl hch bv (by decide +kernel)
  obtain ⟨dv,_,_⟩ := d_fixed S 2 1 1 8 13 1 1
    (by decide) hdl hdh cv (by decide +kernel)
  obtain ⟨_,_,_,_,_,hout⟩ :=
    overflow_data 0 1 0 (S.e 2) 13 (S.pe 2) (S.pe 3)
      (S.eg 2 (by decide)) hel heh hed (S.et 2 (by decide))
      ((S.ee 2 (by decide)).trans dv)
  have := overflow_output_bound (S.e 2) 0 0 13 hout
  omega

private theorem last_d_fifteen (S : Strip)
    (hbl : (S.pb 4).low = 0) (hbh : (S.pb 4).high = 0)
    (hcl : (S.pc 4).low = 1) (hch : (S.pc 4).high = 1)
    (hdl : (S.pd 4).low = 0) (hdh : (S.pd 4).high = 1)
    (ha : S.a 4 = 9 ∨ S.a 4 = 4) : S.d 4 = 15 := by
  rcases ha with ha | ha
  · obtain ⟨bv,_,_⟩ := b_fixed S 4 0 0 9 4 0 1
      (by decide) hbl hbh ha (by decide +kernel)
    obtain ⟨cv,_,_⟩ := c_fixed S 4 1 1 4 11 1 1
      (by decide) hcl hch bv (by decide +kernel)
    exact (d_fixed S 4 0 1 11 15 1 1
      (by decide) hdl hdh cv (by decide +kernel)).1
  · obtain ⟨bv,_,_⟩ := b_fixed S 4 0 0 4 2 0 0
      (by decide) hbl hbh ha (by decide +kernel)
    obtain ⟨cv,_,_⟩ := c_fixed S 4 1 1 2 10 1 1
      (by decide) hcl hch bv (by decide +kernel)
    exact (d_fixed S 4 0 1 10 15 1 0
      (by decide) hdl hdh cv (by decide +kernel)).1

private theorem fourteen_mid_ports (S : Strip)
    (hbl : (S.pb 2).low = 0) (hbh : (S.pb 2).high = 0)
    (hcl : (S.pc 2).low = 0) (hch : (S.pc 2).high = 0)
    (hdl : (S.pd 2).low = 1) (hdh : (S.pd 2).high = 0)
    (hel : (S.pe 2).low = 0) (heh : (S.pe 2).high = 1)
    (hed : (S.pe 2).delay.toNat = 0) (ha : S.a 2 = 14) :
    (S.pb 3).low = 0 ∧ (S.pb 3).high = 0 ∧
    (S.pc 3).low = 0 ∧ (S.pc 3).high = 1 ∧
    (S.pd 3).low = 0 ∧ (S.pd 3).high = 0 ∧
    (S.pe 3).low = 1 ∧ (S.pe 3).high ≤ 1 ∧
    (S.pe 3).delay.toNat = 1+(S.pe 3).high := by
  obtain ⟨bv,bl3,bh3⟩ := b_fixed S 2 0 0 14 7 0 0
    (by decide) hbl hbh ha (by decide +kernel)
  obtain ⟨cv,cl3,ch3⟩ := c_fixed S 2 0 0 7 3 0 1
    (by decide) hcl hch bv (by decide +kernel)
  obtain ⟨dv,dl3,dh3⟩ := d_fixed S 2 1 0 3 1 0 0
    (by decide) hdl hdh cv (by decide +kernel)
  obtain ⟨eb,eh,ec,el,ed,eo⟩ :=
    overflow_data 0 1 0 (S.e 2) 1 (S.pe 2) (S.pe 3)
      (S.eg 2 (by decide)) hel heh hed (S.et 2 (by decide))
      ((S.ee 2 (by decide)).trans dv)
  have ev := overflow_one_input (S.e 2) (S.pe 3).high eb eh ec
    (by simpa only [Nat.add_zero] using eo)
  have el' : (S.pe 3).low = 1 := by simpa only [ev] using el
  have ed' : (S.pe 3).delay.toNat = 1+(S.pe 3).high := by
    rw [ed,ev]
    omega
  exact ⟨bl3,bh3,cl3,ch3,dl3,dh3,el',eh,ed'⟩

private theorem fourteen_finish_impossible (S : Strip)
    (hbl : (S.pb 3).low = 0) (hbh : (S.pb 3).high = 0)
    (hcl : (S.pc 3).low = 0) (hch : (S.pc 3).high = 1)
    (hdl : (S.pd 3).low = 0) (hdh : (S.pd 3).high = 0)
    (hel : (S.pe 3).low = 1) (heh : (S.pe 3).high ≤ 1)
    (hed : (S.pe 3).delay.toNat = 1+(S.pe 3).high)
    (ha3 : S.a 3 = 14) (ha4 : S.a 4 = 9 ∨ S.a 4 = 4) : False := by
  obtain ⟨bv,bl4,bh4⟩ := b_fixed S 3 0 0 14 7 0 0
    (by decide) hbl hbh ha3 (by decide +kernel)
  obtain ⟨cv,cl4,ch4⟩ := c_fixed S 3 0 1 7 13 1 1
    (by decide) hcl hch bv (by decide +kernel)
  obtain ⟨dv,dl4,dh4⟩ := d_fixed S 3 0 0 13 6 0 1
    (by decide) hdl hdh cv (by decide +kernel)
  obtain ⟨eb,eh,ec,_,ed,eo⟩ :=
    overflow_data 1 (S.pe 3).high (1+(S.pe 3).high)
      (S.e 3) 6 (S.pe 3) (S.pe 4)
      (S.eg 3 (by decide)) hel rfl hed (S.et 3 (by decide))
      ((S.ee 3 (by decide)).trans dv)
  have ed4 : (S.pe 4).delay.toNat ≤ 5 := by
    rw [ed]
    exact six_overflow_delay_le (S.e 3) (S.pe 3).high (S.pe 4).high
      eb heh eh ec eo
  have dv4 := last_d_fifteen S bl4 bh4 cl4 ch4 dl4 dh4 ha4
  obtain ⟨_,_,_,_,_,eo4⟩ :=
    overflow_data (S.pe 4).low (S.pe 4).high (S.pe 4).delay.toNat
      (S.e 4) 15 (S.pe 4) (S.pe 5)
      (S.eg 4 (by decide)) rfl rfl rfl (S.et 4 (by decide))
      ((S.ee 4 (by decide)).trans dv4)
  have := overflow_output_bound (S.e 4) (S.pe 4).low (S.pe 4).delay.toNat 15 eo4
  omega

private theorem nine_mid_ports (S : Strip)
    (hbl : (S.pb 2).low = 0) (hbh : (S.pb 2).high = 0)
    (hcl : (S.pc 2).low = 0) (hch : (S.pc 2).high = 0)
    (hdl : (S.pd 2).low = 1) (hdh : (S.pd 2).high = 0)
    (hel : (S.pe 2).low = 0) (heh : (S.pe 2).high = 1)
    (hed : (S.pe 2).delay.toNat = 0) (ha : S.a 2 = 9) :
    (S.pb 3).low = 0 ∧ (S.pb 3).high = 1 ∧
    (S.pc 3).low = 0 ∧ (S.pc 3).high = 0 ∧
    (S.pd 3).low = 0 ∧ (S.pd 3).high = 1 ∧
    (S.pe 3).low = 1 ∧ (S.pe 3).high ≤ 1 ∧
    (S.pe 3).delay.toNat = (S.pe 3).high := by
  obtain ⟨bv,bl3,bh3⟩ := b_fixed S 2 0 0 9 4 0 1
    (by decide) hbl hbh ha (by decide +kernel)
  obtain ⟨cv,cl3,ch3⟩ := c_fixed S 2 0 0 4 2 0 0
    (by decide) hcl hch bv (by decide +kernel)
  obtain ⟨dv,dl3,dh3⟩ := d_fixed S 2 1 0 2 0 0 1
    (by decide) hdl hdh cv (by decide +kernel)
  obtain ⟨eb,eh,ec,el,ed,eo⟩ :=
    overflow_data 0 1 0 (S.e 2) 0 (S.pe 2) (S.pe 3)
      (S.eg 2 (by decide)) hel heh hed (S.et 2 (by decide))
      ((S.ee 2 (by decide)).trans dv)
  have ev := overflow_zero_input (S.e 2) (S.pe 3).high eb eh ec
    (by simpa only [Nat.add_zero] using eo)
  have el' : (S.pe 3).low = 1 := by simpa only [ev] using el
  have ed' : (S.pe 3).delay.toNat = (S.pe 3).high := by
    rw [ed,ev]
    omega
  exact ⟨bl3,bh3,cl3,ch3,dl3,dh3,el',eh,ed'⟩

private theorem nine_finish_impossible (S : Strip)
    (hbl : (S.pb 3).low = 0) (hbh : (S.pb 3).high = 1)
    (hcl : (S.pc 3).low = 0) (hch : (S.pc 3).high = 0)
    (hdl : (S.pd 3).low = 0) (hdh : (S.pd 3).high = 1)
    (hel : (S.pe 3).low = 1) (_heh : (S.pe 3).high ≤ 1)
    (hed : (S.pe 3).delay.toNat = (S.pe 3).high)
    (ha : S.a 3 = 9 ∨ S.a 3 = 14) : False := by
  obtain ⟨bb,bh,bc,_,bo⟩ :=
    nongrowth_data 0 1 (S.b 3) (S.a 3) (S.pb 3) (S.pb 4)
      (S.bg 3 (by decide)) hbl hbh (S.bt 3 (by decide)) (S.be 3 (by decide))
  have bv := zero_one_nine_fourteen (S.b 3) (S.pb 4).high (S.a 3)
    bb bh bc (by simpa only [Nat.add_zero] using bo) ha
  obtain ⟨cb,ch,cc,_,co⟩ :=
    nongrowth_data 0 0 (S.c 3) (S.b 3) (S.pc 3) (S.pc 4)
      (S.cg 3 (by decide)) hcl hch (S.ct 3 (by decide)) (S.ce 3 (by decide))
  have cv := zero_zero_nine_fourteen_seventeen (S.c 3) (S.pc 4).high (S.b 3)
    cb ch cc (by simpa only [Nat.add_zero] using co) bv
  obtain ⟨db,dh,dc,_,do_⟩ :=
    nongrowth_data 0 1 (S.d 3) (S.c 3) (S.pd 3) (S.pd 4)
      (S.dg 3 (by decide)) hdl hdh (S.dt 3 (by decide)) (S.de 3 (by decide))
  have dv := zero_one_four_seven_eight (S.d 3) (S.pd 4).high (S.c 3)
    db dh dc (by simpa only [Nat.add_zero] using do_) cv
  obtain ⟨_,_,_,_,_,eo⟩ :=
    overflow_data 1 (S.pe 3).high (S.pe 3).high (S.e 3) (S.d 3)
      (S.pe 3) (S.pe 4) (S.eg 3 (by decide)) hel rfl hed
      (S.et 3 (by decide)) (S.ee 3 (by decide))
  have := overflow_output_bound (S.e 3) 1 (S.pe 3).high (S.d 3) eo
  omega

/-- A finite strip of the ORIGINAL four literal transitions cannot carry
the indicated third-hold continuation. No centre or arbitrary state graph
is assumed: every emitted coefficient is the next layer's actual input. -/
theorem third_hold_transitions_impossible
    (a b c d e : Nat → Nat) (pb pc pd pe : Nat → State) (p : Nat)
    (hbg : ∀ i, i < 5 → (pb i).overflow = 0)
    (hcg : ∀ i, i < 5 → (pc i).overflow = 0)
    (hdg : ∀ i, i < 5 → (pd i).overflow = 0)
    (heg : ∀ i, i < 5 → (pe i).overflow = 1)
    (hbt : ∀ i, i < 5 → Transition (pb i) (b i) (pb (i+1)))
    (hct : ∀ i, i < 5 → Transition (pc i) (c i) (pc (i+1)))
    (hdt : ∀ i, i < 5 → Transition (pd i) (d i) (pd (i+1)))
    (het : ∀ i, i < 5 → Transition (pe i) (e i) (pe (i+1)))
    (hbe : ∀ i, i < 5 → emit (pb i) (b i) (pb (i+1)).high = a i)
    (hce : ∀ i, i < 5 → emit (pc i) (c i) (pc (i+1)).high = b i)
    (hde : ∀ i, i < 5 → emit (pd i) (d i) (pd (i+1)).high = c i)
    (hee : ∀ i, i < 5 → emit (pe i) (e i) (pe (i+1)).high = d i)
    (hb0l : (pb 0).low = 1) (hb0h : (pb 0).high = 1)
    (hc0l : (pc 0).low = 0) (hc0h : (pc 0).high = 0)
    (hd0l : (pd 0).low = 0) (hd0h : (pd 0).high = 0)
    (hp : p = 2 ∨ p = 11) (he0h : (pe 0).high ≤ 1)
    (he0l : (pe 0).low = p / 10)
    (he0d : (pe 0).delay.toNat = (p + (pe 0).high) % 10)
    (ha0 : a 0 = 9)
    (hshape : (a 1 = 14 ∧ a 2 = 14) ∨
      (a 1 = 9 ∧
        ((a 2 = 14 ∧ a 3 = 14 ∧ (a 4 = 9 ∨ a 4 = 4)) ∨
         (a 2 = 9 ∧ (a 3 = 9 ∨ a 3 = 14))))) : False := by
  let S : Strip :=
    { a:=a, b:=b, c:=c, d:=d, e:=e,
      pb:=pb, pc:=pc, pd:=pd, pe:=pe,
      bg:=hbg, cg:=hcg, dg:=hdg, eg:=heg,
      bt:=hbt, ct:=hct, dt:=hdt, et:=het,
      be:=hbe, ce:=hce, de:=hde, ee:=hee }
  have ha1 : S.a 1 = 9 ∨ S.a 1 = 14 := by
    rcases hshape with ⟨h14,_⟩ | ⟨h9,_⟩
    · exact Or.inr h14
    · exact Or.inl h9
  obtain ⟨bl1,bh1,cl1,ch1,dl1,dh1,dv1,el2,eh2,ed2⟩ :=
    initial_ports S p hb0l hb0h hc0l hc0h hd0l hd0h
      hp he0h he0l he0d ha0 ha1
  rcases hshape with ⟨ha1,ha2⟩ | ⟨ha1,hrest⟩
  · obtain ⟨bv1,bl2,bh2⟩ := b_fixed S 1 1 0 14 6 0 1
      (by decide) bl1 bh1 ha1 (by decide +kernel)
    obtain ⟨cv1,cl2,ch2⟩ := c_fixed S 1 0 0 6 3 0 0
      (by decide) cl1 ch1 bv1 (by decide +kernel)
    obtain ⟨_,dl2,dh2⟩ := d_fixed S 1 0 1 3 11 1 1
      (by decide) dl1 dh1 cv1 (by decide +kernel)
    exact short_fourteen_impossible S bl2 bh2 cl2 ch2 dl2 dh2 el2 eh2 ed2 ha2
  · obtain ⟨bl2,bh2,cl2,ch2,dl2,dh2⟩ :=
      column_one_after_nine S bl1 bh1 cl1 ch1 dl1 dh1 ha1 dv1
    rcases hrest with ⟨ha2,ha3,ha4⟩ | ⟨ha2,ha3⟩
    · obtain ⟨bl3,bh3,cl3,ch3,dl3,dh3,el3,eh3,ed3⟩ :=
        fourteen_mid_ports S bl2 bh2 cl2 ch2 dl2 dh2 el2 eh2 ed2 ha2
      exact fourteen_finish_impossible S bl3 bh3 cl3 ch3 dl3 dh3
        el3 eh3 ed3 ha3 ha4
    · obtain ⟨bl3,bh3,cl3,ch3,dl3,dh3,el3,eh3,ed3⟩ :=
        nine_mid_ports S bl2 bh2 cl2 ch2 dl2 dh2 el2 eh2 ed2 ha2
      exact nine_finish_impossible S bl3 bh3 cl3 ch3 dl3 dh3 el3 eh3 ed3 ha3

private theorem actual_third_hold_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hL : 19 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 9)
    (h4 : columnSum d L 4 = 9)
    (hshape :
      (columnSum d L 5 = 14 ∧ columnSum d L 6 = 14) ∨
      (columnSum d L 5 = 9 ∧
        ((columnSum d L 6 = 14 ∧ columnSum d L 7 = 14 ∧
            (columnSum d L 8 = 9 ∨ columnSum d L 8 = 4)) ∨
         (columnSum d L 6 = 9 ∧
            (columnSum d L 7 = 9 ∨ columnSum d L 7 = 14))))) : False := by
  obtain ⟨e,f,g,he,hf,hg,hge,hgf,hgg,_,_,hpg,hce,hcf,hcg⟩ :=
    AZeroTripleHistory.previous_three_triple_rows t L d (by omega) (by omega)
      hcan h0 h1 (Or.inl h2)
  let qe := columnSum e L
  let qf := columnSum f L
  let qg := columnSum g L
  change DecimalDigits.carry qe L = 0 at hge
  change DecimalDigits.carry qf L = 0 at hgf
  change DecimalDigits.carry qg L = 0 at hgg
  change ∀ i, i < L → nextColumns qe L i = columnSum d L i at hce
  change ∀ i, i < L → nextColumns qf L i = qe i at hcf
  change ∀ i, i < L → nextColumns qg L i = qf i at hcg
  have hae : Admissible L qe := NormalizationBridge.canonical_admissible _ _ _ he
  have haf : Admissible L qf := NormalizationBridge.canonical_admissible _ _ _ hf
  have hag : Admissible L qg := NormalizationBridge.canonical_admissible _ _ _ hg
  obtain ⟨g',a,hg',ha,_,hga,_,hal3,_,hca,hg'3,ha3,hcases⟩ :=
    AZeroHoldFourth.late_initial_hold_fourth t L d ht (by omega)
      hcan h0 h1 h2 (Or.inl h3)
  have hg'h4 : DecimalDigits.carry (columnSum g' L) (L - 4) = 0 := by
    rcases hcases with hhold | hmove
    · exact hhold.2
    · omega
  obtain ⟨_,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg hg'
  have hsame : ∀ i, i < L → qg i = columnSum g' L i := by
    intro i hi
    simp only [qg,columnSum,reflected]
    rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]
  have hg3 : qg 3 = 3 := (hsame 3 (by omega)).trans hg'3
  have hgh4 : DecimalDigits.carry qg (L - 4) = 0 := by
    rw [carry_congr_upto qg (columnSum g' L) L hsame (L - 4) (by omega)]
    exact hg'h4
  let qa := columnSum a (L - 1)
  change DecimalDigits.carry qa (L - 1) = 1 at hga
  have haa : Admissible (L - 1) qa :=
    NormalizationBridge.canonical_admissible _ _ _ ha
  have hacols : ∀ i, i < L → nextColumns qa (L - 1) i = qg i := by
    intro i hi
    exact (hca i hi).trans (hsame i hi).symm

  obtain ⟨_,he0,he1,hel2,heh2⟩ :=
    AZeroOuterHistory.halving_boundary qe L 4 hae (by omega) (Or.inr rfl)
      ((hce 0 (by omega)).trans h0) ((hce 1 (by omega)).trans h1)
  obtain ⟨he2,hel3,hem2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qe L hae (by omega) hge hel2 heh2
  rw [hce 2 (by omega),h2] at he2 hem2
  have he2' : qe 2 = 4 := he2
  have heh3 : DecimalDigits.carry qe (L - 3) = 1 := by omega
  obtain ⟨_,hf0,hf1,hfl2,hfh2⟩ :=
    AZeroOuterHistory.halving_boundary qf L 2 haf (by omega) (Or.inl rfl)
      ((hcf 0 (by omega)).trans he0) ((hcf 1 (by omega)).trans he1)
  obtain ⟨hf2,hfl3,hfm2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qf L haf (by omega) hgf hfl2 hfh2
  rw [hcf 2 (by omega),he2'] at hf2 hfm2
  have hf2' : qf 2 = 2 := hf2
  have hfh3 : DecimalDigits.carry qf (L - 3) = 0 := by omega
  obtain ⟨_,_,_,_,hgl3,_,_⟩ :=
    AZeroTripleHistory.small_triple_source qg L hag (by omega)
      ((hcg 0 (by omega)).trans hf0) ((hcg 1 (by omega)).trans hf1)
      (Or.inl ((hcg 2 (by omega)).trans hf2'))
  have hgcell := folded_emission_no_overflow qg L 3 (by omega) hag.2.2.2.1 hgg
  rw [hcg 3 (by omega),hg3,hgl3,
    show L - 1 - 3 = L - 4 by omega,hgh4] at hgcell
  have hf3 : qf 3 = 7 := hgcell
  have hem3 : emit (actualState L qe 3) (qe 3)
      (actualState L qe 4).high = 9 :=
    (actual_emit L qe hae 3 (by omega)).trans
      ((hce 3 (by omega)).trans h3)
  have hfm3 : emit (actualState L qf 3) (qf 3)
      (actualState L qf 4).high = qe 3 :=
    (actual_emit L qf haf 3 (by omega)).trans (hcf 3 (by omega))
  obtain ⟨eb3,eh4,ec3,el4,eo3⟩ :=
    nongrowth_data 0 1 (qe 3) 9 (actualState L qe 3) (actualState L qe 4)
      hge hel3 heh3 (actual_transition L qe hae 3 (by omega)) hem3
  obtain ⟨fb3,fh4,fc3,fl4,fo3⟩ :=
    nongrowth_data 0 0 (qf 3) (qe 3) (actualState L qf 3) (actualState L qf 4)
      hgf hfl3 hfh3 (actual_transition L qf haf 3 (by omega)) hfm3
  rw [hf3] at fc3 fl4 fo3
  have he3 : qe 3 = 14 := by omega
  have hel4 : (actualState L qe 4).low = 1 := by omega
  have heh4 : (actualState L qe 4).high = 1 := by omega
  have hfl4 : (actualState L qf 4).low = 0 := by omega
  have hfh4 : (actualState L qf 4).high = 0 := by omega
  have hgl4 : (actualState L qg 4).low = 0 := by
    change (qg 3 + DecimalDigits.carry qg 3) / 10 = 0
    rw [hg3,hgl3]
  have hal4 : (actualState (L - 1) qa 4).low = qa 3 / 10 := by
    change (qa 3 + DecimalDigits.carry qa 3) / 10 = qa 3 / 10
    rw [hal3,Nat.add_zero]
  have hd4 := folded_delay_update qa (L - 1) 3 (by omega) haa.2.2.2.1
  have hd4' : extended qa (L - 1) (L - 1 - 4) =
      (qa 3 + DecimalDigits.carry qa (L - 1 - 4)) % 10 := by
    simpa only [Nat.reduceAdd,
      show L - 1 - 1 - 3 = L - 1 - 4 by omega] using hd4
  have had4 : (actualState (L - 1) qa 4).delay.toNat =
      (qa 3 + (actualState (L - 1) qa 4).high) % 10 := by
    simpa [actualState,hga] using hd4'

  apply third_hold_transitions_impossible
    (fun i => columnSum d L (4+i)) (fun i => qe (4+i))
    (fun i => qf (4+i)) (fun i => qg (4+i)) (fun i => qa (4+i))
    (fun i => actualState L qe (4+i)) (fun i => actualState L qf (4+i))
    (fun i => actualState L qg (4+i)) (fun i => actualState (L-1) qa (4+i))
    (qa 3)
  · intro i hi; exact hge
  · intro i hi; exact hgf
  · intro i hi; exact hgg
  · intro i hi; exact hga
  · intro i hi
    exact actual_transition L qe hae (4+i) (by omega)
  · intro i hi
    exact actual_transition L qf haf (4+i) (by omega)
  · intro i hi
    exact actual_transition L qg hag (4+i) (by omega)
  · intro i hi
    exact actual_transition (L-1) qa haa (4+i) (by omega)
  · intro i hi
    exact (actual_emit L qe hae (4+i) (by omega)).trans (hce (4+i) (by omega))
  · intro i hi
    exact (actual_emit L qf haf (4+i) (by omega)).trans (hcf (4+i) (by omega))
  · intro i hi
    exact (actual_emit L qg hag (4+i) (by omega)).trans (hcg (4+i) (by omega))
  · intro i hi
    exact (actual_emit (L-1) qa haa (4+i) (by omega)).trans (hacols (4+i) (by omega))
  · exact hel4
  · exact heh4
  · exact hfl4
  · exact hfh4
  · exact hgl4
  · exact hgh4
  · exact ha3
  · exact carry_bounded qa (L-1) haa.2.2.1 (L-1-4) (by omega)
  · exact hal4
  · exact had4
  · exact h4
  · exact hshape

private theorem route_nine_tail (a : Nat) (w : List Nat) (finish : Nat)
    (hr : Route 1 (a :: w) finish) (ha : a = 9) :
    Route 1 w finish := by
  cases hr with
  | hold _ htail => exact htail
  | move _ => change 14 = 9 at ha; omega

private theorem route_head_one (a : Nat) (w : List Nat) (finish : Nat)
    (hr : Route 1 (a :: w) finish) :
    (a = 9 ∧ Route 1 w finish) ∨ (a = 14 ∧ Route 2 w finish) := by
  cases hr with
  | hold _ htail => exact Or.inl ⟨rfl,htail⟩
  | move htail => exact Or.inr ⟨rfl,htail⟩

private theorem route_head_two (a : Nat) (w : List Nat) (finish : Nat)
    (hr : Route 2 (a :: w) finish) :
    a = 14 ∧ Route 3 w finish := by
  cases hr with
  | hold hs _ => simp [canHold] at hs
  | move htail => exact ⟨rfl,htail⟩

private theorem route_head_three (a : Nat) (w : List Nat) (finish : Nat)
    (hr : Route 3 (a :: w) finish) : a = 9 ∨ a = 4 := by
  cases hr with
  | hold _ _ => exact Or.inl rfl
  | move _ => exact Or.inr rfl

private theorem route_after_two_holds (q : Nat → Nat) (n finish : Nat)
    (hr : Route 1 (interval q 2 (n + 7)) finish)
    (h2 : q 2 = 9) (h3 : q 3 = 9) :
    q 4 = 9 ∨ (q 4 = 14 ∧ q 5 = 14) := by
  have hr' : Route 1 (q 4 :: q 5 :: interval q 6 (n + 3)) finish :=
    route_nine_tail (q 3) _ finish
      (route_nine_tail (q 2) _ finish hr h2) h3
  rcases route_head_one (q 4) (q 5 :: interval q 6 (n + 3)) finish hr'
    with hhold | hmove
  · exact Or.inl hhold.1
  · have hnext := route_head_two (q 5) (interval q 6 (n + 3)) finish hmove.2
    exact Or.inr ⟨hmove.1,hnext.1⟩

private theorem route_after_three_holds (q : Nat → Nat) (n finish : Nat)
    (hr : Route 1 (interval q 2 (n + 7)) finish)
    (h2 : q 2 = 9) (h3 : q 3 = 9) (h4 : q 4 = 9) :
    (q 5 = 14 ∧ q 6 = 14) ∨
      (q 5 = 9 ∧
        ((q 6 = 14 ∧ q 7 = 14 ∧ (q 8 = 9 ∨ q 8 = 4)) ∨
         (q 6 = 9 ∧ (q 7 = 9 ∨ q 7 = 14)))) := by
  have hr' : Route 1 (q 5 :: q 6 :: q 7 :: q 8 :: interval q 9 n) finish :=
    route_nine_tail (q 4) _ finish
      (route_nine_tail (q 3) _ finish
        (route_nine_tail (q 2) _ finish hr h2) h3) h4
  rcases route_head_one (q 5) (q 6 :: q 7 :: q 8 :: interval q 9 n) finish hr'
    with hhold | hmove
  · right
    refine ⟨hhold.1,?_⟩
    rcases route_head_one (q 6) (q 7 :: q 8 :: interval q 9 n) finish hhold.2
      with hhold' | hmove'
    · right
      refine ⟨hhold'.1,?_⟩
      rcases route_head_one (q 7) (q 8 :: interval q 9 n) finish hhold'.2
        with hhold'' | hmove''
      · exact Or.inl hhold''.1
      · exact Or.inr hmove''.1
    · left
      obtain ⟨h7,htail⟩ :=
        route_head_two (q 7) (q 8 :: interval q 9 n) finish hmove'.2
      exact ⟨hmove'.1,h7,route_head_three (q 8) (interval q 9 n) finish htail⟩
  · left
    have hnext :=
      route_head_two (q 6) (q 7 :: q 8 :: interval q 9 n) finish hmove.2
    exact ⟨hmove.1,hnext.1⟩


/-- A long actual neutral strip has initial route letters9,9,14,14.
The fourth-only control remains valid; the new exclusion uses its coherent
continuation through the SAME three nongrowth rows and older overflow. -/
theorem actual_long_initial_route_prefix (t L n finish : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hL : 19 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (hr : Route 1 (interval (columnSum d L) 2 (n + 7)) finish) :
    wordPrefix (columnSum d L) 6 = [8,4,9,9,14,14] := by
  obtain ⟨h2,h3⟩ := AZeroSecondHold.actual_initial_two_neutral_holds
    t L (n+4) finish d (by omega) (by omega) hcan h0 h1
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hr)
  have hcases := route_after_two_holds (columnSum d L) n finish hr h2 h3
  have h45 : columnSum d L 4 = 14 ∧ columnSum d L 5 = 14 := by
    rcases hcases with hhold | hmove
    · have hshape := route_after_three_holds (columnSum d L) n finish hr h2 h3 hhold
      exact False.elim (actual_third_hold_impossible t L d ht hL hcan
        h0 h1 h2 h3 hhold hshape)
    · exact hmove
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4,columnSum d L 5] = [8,4,9,9,14,14]
  rw [h0,h1,h2,h3,h45.1,h45.2]

/-- The earlier sixteen/nines row retains its SAME actual predecessor,
the whole original Route, terminal carries and complete column identity.
The late threshold belongs to the original84 row one step earlier. -/
theorem previous_sixteen_nines_route_prefix (t L n : Nat) (d : Nat → Nat)
    (ht : 106 ≤ t) (hL : 19 ≤ L) (hfit : n + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 16)
    (hnine : ∀ j, j < n + 8 → columnSum d L (j + 1) = 9) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 6 = [8,4,9,9,14,14] ∧
      Route 1 (interval (columnSum e L) 2 (n + 7))
        (state (DecimalDigits.carry (columnSum e L) (2 + (n + 7)))
          (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 7))))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,he,hg,he0,he1,hr,hcols⟩ :=
    AZeroEarlierRoute.previous_sixteen_nine_run t L (n + 7) d
      (by omega) (by omega) (by omega) hcan h0
      (by intro j hj; exact hnine j (by omega))
  have hp := actual_long_initial_route_prefix (t - 1) L n
    (state (DecimalDigits.carry (columnSum e L) (2 + (n + 7)))
      (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 7)))))
    e (by omega) hL he he0 he1 hr
  exact ⟨e,he,hg,hp,hr,hcols⟩

#print axioms third_hold_transitions_impossible
#print axioms actual_long_initial_route_prefix
#print axioms previous_sixteen_nines_route_prefix

end Direct196Overflow.AZeroThirdHold
