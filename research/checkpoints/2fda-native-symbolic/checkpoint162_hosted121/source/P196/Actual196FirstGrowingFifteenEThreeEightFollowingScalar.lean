import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar
import P196.Actual196FirstGrowingFifteenEThreePortsScalar

/-!
Further scalar consequences for the SAME selected I7=11, I8=8 history.
Every incoming and following coefficient is explicit. The two original
terminal alternatives are retained until their stated reverse ports are used.
-/
namespace Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeFollowingPortsAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreePortsScalar
    (`Actual196FirstGrowingFifteenEThreePortsScalar ++ n.getId)))

theorem e_three_eight_incoming_shape
    (q j qr jr : Nat) (hjr : jr<2)
    (hq : q=j-8+9*qr)
    (hc : (j=9 ∧ 8=3+jr) ∨ (10≤j ∧ jr=1 ∧ 8=j-5)) :
    j=13 ∧ jr=1 ∧ q=5+9*qr := by
  rcases hc with hc | hc
  · omega
  · exact ⟨by omega,hc.2.1,by omega⟩

private theorem five_fourteen_delay_upper
    (q a r : Nat) (ha : a<2) (hr : r<2) (hq : q=5+9*a) :
    lowDigit q r≤6 := by
  have haCases : a=0 ∨ a=1 := by omega
  rcases haCases with ha0 | ha1
  · have hq5 : q=5 := by omega
    have hd := (eThreeEightAccepted% small_column_digit) 5 r (by omega)
    rw [hq5,hd]
    omega
  · have hq14 : q=14 := by omega
    have hd := (eThreeEightAccepted% high_column_digit) 14 r
      (by decide) (by decide) hr
    rw [hq14,hd]
    omega

private theorem thirteen_delay_upper
    (j i r : Nat) (hj : j≤15) (hr : r<2)
    (hem : i=lowDigit j 1+lowDigit 13 (carry j r)) : i≤12 := by
  by_cases hj8 : j≤8
  · have hc := (eThreeEightAccepted% small_column_carry) j r hj8 hr
    have hd := (eThreeEightAccepted% small_column_digit) j 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · by_cases hj9 : j=9
    · have hc : carry j r=r := by
        simpa only [hj9] using (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 13 r
        (by decide) (by decide) hr
      rw [hc,hj9,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · have hj10 : 10≤j := by omega
      have hj18 : j≤18 := by omega
      have hc := (eThreeEightAccepted% high_column_carry) j r hj10 hj18 hr
      have hd := (eThreeEightAccepted% high_column_digit) j 1 hj10 hj18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega

theorem e_three_eight_following_upper
    (q x j i l a r s : Nat)
    (ha : a<2) (hr : r<2) (hs : s<2)
    (hq : q=5+9*a)
    (hQJ : j=lowDigit x l+lowDigit q r)
    (hJI : i=lowDigit j 1+lowDigit 13 (carry j s)) :
    j≤15 ∧ i≤12 := by
  have hdelay := five_fourteen_delay_upper q a r ha hr hq
  have hfront : lowDigit x l<10 := Nat.mod_lt _ (by decide)
  have hj : j≤15 := by omega
  exact ⟨hj,thirteen_delay_upper j i s hj hs hJI⟩

private theorem one_port_zero_lower_cases
    (i h r : Nat) (hi : i≤12) (hr : r<2)
    (hrev : carry i r=1)
    (hem : h=lowDigit i 0+lowDigit i r) :
    (i=9 ∧ r=1 ∧ h=9) ∨ (10≤i ∧ h≤5) := by
  have hilo := (eThreeEightAccepted% reverse_one_lower) i r hr hrev
  by_cases hi9 : i=9
  · have hc := (eThreeEightAccepted% nine_column_carry) r hr
    have hr1 : r=1 := by
      rw [hi9,hc] at hrev
      exact hrev
    have hh9 : h=9 := by
      simpa only [hi9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    exact Or.inl ⟨hi9,hr1,hh9⟩
  · have hi10 : 10≤i := by omega
    have hi18 : i≤18 := by omega
    have hd0 := (eThreeEightAccepted% high_column_digit) i 0 hi10 hi18 (by decide)
    have hdr := (eThreeEightAccepted% high_column_digit) i r hi10 hi18 hr
    rw [hd0,hdr] at hem
    exact Or.inr ⟨hi10,by omega⟩

private theorem small_or_nine_following_upper
    (h g r : Nat) (hr : r<2) (hh : h=9 ∨ h≤5)
    (hem : g=lowDigit h 1+lowDigit h r) : g≤12 := by
  rcases hh with hh9 | hh5
  · rw [hh9] at hem
    have hd : lowDigit 9 r<10 := Nat.mod_lt _ (by decide)
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    change (9+r)%10<10 at hd
    omega
  · have hd1 := (eThreeEightAccepted% small_column_digit) h 1 (by omega)
    have hdr := (eThreeEightAccepted% small_column_digit) h r (by omega)
    rw [hd1,hdr] at hem
    omega

theorem e_three_eight_following_double_one_impossible
    (i h g f ir hr gr fr : Nat)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGr : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFr : carry f fr=1) : False := by
  have hc := one_port_zero_lower_cases i h ir hi hir hIr hIH
  have hh : h=9 ∨ h≤5 := by
    rcases hc with hc | hc
    · exact Or.inl hc.2.2
    · exact Or.inr hc.2
  have hg := small_or_nine_following_upper h g hr hhr hh hHG
  have hf := (eThreeFollowingPortsAccepted% small_nongrowing_after_one)
    g f gr hgr hg hGr hGF
  have hflow := (eThreeEightAccepted% reverse_one_lower) f fr hfr hFr
  omega

theorem e_three_eight_following_high_middle_zero
    (i h g ir hr : Nat)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr) :
    i=9 ∧ ir=1 ∧ h=9 ∧ hr=1 ∧ g=0 := by
  have hc := one_port_zero_lower_cases i h ir hi hir hIr hIH
  have hhlo := (eThreeEightAccepted% reverse_one_lower) h hr hhr hHr
  rcases hc with hc | hc
  · obtain ⟨hi9,hir1,hh9⟩ := hc
    have hr9 := (eThreeEightAccepted% nine_column_carry) hr hhr
    have hhr1 : hr=1 := by
      rw [hh9,hr9] at hHr
      exact hHr
    have hg0 : g=0 := by
      simpa only [hh9,hhr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
    exact ⟨hi9,hir1,hh9,hhr1,hg0⟩
  · omega

theorem e_three_eight_following_zero_port_range
    (i h g ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2)
    (hIr : carry i ir=0) (hHr : carry h hr=1) (hGr : carry g gr=0)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr) : 4≤i ∧ i≤7 := by
  have hi9 := (eThreeEightAccepted% reverse_zero_upper) i ir hIr
  have hhlo := (eThreeEightAccepted% reverse_one_lower) h hr hhr hHr
  have hghi := (eThreeEightAccepted% reverse_zero_upper) g gr hGr
  by_cases hiEq9 : i=9
  · have hc := (eThreeEightAccepted% nine_column_carry) ir hir
    have hir0 : ir=0 := by
      rw [hiEq9,hc] at hIr
      exact hIr
    have hh18 : h=18 := by
      simpa only [hiEq9,hir0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
    have hd := (eThreeEightAccepted% high_column_digit) 18 hr
      (by decide) (by decide) hhr
    rw [hh18,hd] at hHG
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hHG
    omega
  · have hi8 : i≤8 := by omega
    have hd0 := (eThreeEightAccepted% small_column_digit) i 0 (by omega)
    have hdr := (eThreeEightAccepted% small_column_digit) i ir (by omega)
    rw [hd0,hdr] at hIH
    have hil : 4≤i := by omega
    by_cases hh9 : h=9
    · exact ⟨hil,by omega⟩
    · have hh10 : 10≤h := by omega
      have hh18 : h≤18 := by omega
      have hd1 := (eThreeEightAccepted% high_column_digit) h 1 hh10 hh18 (by decide)
      have hdr' := (eThreeEightAccepted% high_column_digit) h hr hh10 hh18 hhr
      rw [hd1,hdr'] at hHG
      exact ⟨hil,by omega⟩

private theorem terminal_nine_twelve_source
    (p c r : Nat) (hp : p≤9) (hr : r<2)
    (hc : c=9 ∨ c=12)
    (hem : c=lowDigit p 0+lowDigit 2 (carry p r)) :
    (c=9 ∧ p=7) ∨ (c=12 ∧ p=9 ∧ r=1) := by
  by_cases hp8 : p≤8
  · have hcarry := (eThreeEightAccepted% small_column_carry) p r hp8 hr
    have hd := (eThreeEightAccepted% small_column_digit) p 0 (by omega)
    rw [hcarry,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hem
    rcases hc with hc9 | hc12
    · exact Or.inl ⟨hc9,by omega⟩
    · omega
  · have hp9 : p=9 := by omega
    have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
    have hd := (eThreeEightAccepted% small_column_digit) 2 r (by omega)
    rw [hp9,hcarry,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    rcases hc with hc9 | hc12
    · omega
    · exact Or.inr ⟨hc12,hp9,by omega⟩

private theorem seven_nine_delayed_ten_source
    (a p r : Nat) (ha : a≤15) (hr : r<2)
    (hp : p=7 ∨ p=9)
    (hem : p=lowDigit a 1+lowDigit 10 (carry a r)) :
    (p=7 ∧ (a=6 ∨ a=15)) ∨ (p=9 ∧ a=8) := by
  by_cases ha8 : a≤8
  · have hcarry := (eThreeEightAccepted% small_column_carry) a r ha8 hr
    have hd := (eThreeEightAccepted% small_column_digit) a 1 (by omega)
    rw [hcarry,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hem
    rcases hp with hp7 | hp9
    · exact Or.inl ⟨hp7,Or.inl (by omega)⟩
    · exact Or.inr ⟨hp9,by omega⟩
  · by_cases ha9 : a=9
    · have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 10 r
        (by decide) (by decide) hr
      rw [ha9,hcarry,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      rcases hp with hp7 | hp9 <;> omega
    · have ha10 : 10≤a := by omega
      have ha18 : a≤18 := by omega
      have hcarry := (eThreeEightAccepted% high_column_carry) a r ha10 ha18 hr
      have hd := (eThreeEightAccepted% high_column_digit) a 1 ha10 ha18 (by decide)
      rw [hcarry,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      rcases hp with hp7 | hp9
      · exact Or.inl ⟨hp7,Or.inr (by omega)⟩
      · omega

private theorem six_eight_fifteen_delayed_sixteen_source
    (e a r : Nat) (he : e≤12) (hr : r<2)
    (ha : a=6 ∨ a=8 ∨ a=15)
    (hem : a=lowDigit e 1+lowDigit 16 (carry e r)) :
    (a=6 ∧ e=9 ∧ r=0) ∨
    (a=8 ∧ (e=1 ∨ e=10)) ∨ (a=15 ∧ e=8) := by
  by_cases he8 : e≤8
  · have hcarry := (eThreeEightAccepted% small_column_carry) e r he8 hr
    have hd := (eThreeEightAccepted% small_column_digit) e 1 (by omega)
    rw [hcarry,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    rcases ha with ha6 | ha8 | ha15
    · omega
    · exact Or.inr (Or.inl ⟨ha8,Or.inl (by omega)⟩)
    · exact Or.inr (Or.inr ⟨ha15,by omega⟩)
  · by_cases he9 : e=9
    · have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 16 r
        (by decide) (by decide) hr
      rw [he9,hcarry,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      rcases ha with ha6 | ha8 | ha15
      · exact Or.inl ⟨ha6,he9,by omega⟩
      · omega
      · omega
    · have he10 : 10≤e := by omega
      have he18 : e≤18 := by omega
      have hcarry := (eThreeEightAccepted% high_column_carry) e r he10 he18 hr
      have hd := (eThreeEightAccepted% high_column_digit) e 1 he10 he18 (by decide)
      rw [hcarry,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      rcases ha with ha6 | ha8 | ha15
      · omega
      · exact Or.inr (Or.inl ⟨ha8,Or.inr (by omega)⟩)
      · omega

private theorem selected_nongrowing_source
    (f e r : Nat) (hf : f≤15) (hr : r<2)
    (he : e=1 ∨ e=8 ∨ e=9 ∨ e=10)
    (hrev : carry f r=1)
    (hem : e=lowDigit f 1+lowDigit f r) :
    (e=1 ∧ f=10 ∧ r=0) ∨ (e=8 ∧ f=13 ∧ r=1) ∨
    (e=9 ∧ f=14 ∧ r=0) ∨ (e=10 ∧ f=14 ∧ r=1) := by
  have hf9 := (eThreeEightAccepted% reverse_one_lower) f r hr hrev
  by_cases hfEq9 : f=9
  · have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
    have hr1 : r=1 := by
      rw [hfEq9,hcarry] at hrev
      exact hrev
    rw [hfEq9,hr1] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    rcases he with h1 | h8 | h9 | h10 <;> omega
  · have hf10 : 10≤f := by omega
    have hf18 : f≤18 := by omega
    have hd1 := (eThreeEightAccepted% high_column_digit) f 1 hf10 hf18 (by decide)
    have hdr := (eThreeEightAccepted% high_column_digit) f r hf10 hf18 hr
    rw [hd1,hdr] at hem
    rcases he with h1 | h8 | h9 | h10
    · exact Or.inl ⟨h1,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨h8,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h9,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h10,by omega,by omega⟩))

def EightTerminalSourceCases
    (c p a e f i h g fr er pr : Nat) : Prop :=
  (c=9 ∧ p=7 ∧ a=6 ∧ e=9 ∧ f=14 ∧
    i=1 ∧ h=1 ∧ g=0 ∧ fr=0 ∧ er=0) ∨
  (c=9 ∧ p=7 ∧ a=15 ∧ e=8 ∧ f=13 ∧
    i=1 ∧ h=0 ∧ g=1 ∧ fr=1) ∨
  (c=12 ∧ p=9 ∧ a=8 ∧ e=1 ∧ f=10 ∧
    i=0 ∧ h=1 ∧ g=0 ∧ fr=0 ∧ pr=1) ∨
  (c=12 ∧ p=9 ∧ a=8 ∧ e=10 ∧ f=14 ∧
    i=1 ∧ h=1 ∧ g=0 ∧ fr=1 ∧ pr=1)

private theorem terminal_source_linear_join
    (c p a e f i h g fr er pr : Nat)
    (_hi : i<2) (hh : h<2) (hg : g<2)
    (hform : f=8+4*i+2*h+g)
    (hCP : (c=9 ∧ p=7) ∨ (c=12 ∧ p=9 ∧ pr=1))
    (hPA : (p=7 ∧ (a=6 ∨ a=15)) ∨ (p=9 ∧ a=8))
    (hAE : (a=6 ∧ e=9 ∧ er=0) ∨
      (a=8 ∧ (e=1 ∨ e=10)) ∨ (a=15 ∧ e=8))
    (hEF : (e=1 ∧ f=10 ∧ fr=0) ∨ (e=8 ∧ f=13 ∧ fr=1) ∨
      (e=9 ∧ f=14 ∧ fr=0) ∨ (e=10 ∧ f=14 ∧ fr=1)) :
    EightTerminalSourceCases c p a e f i h g fr er pr := by
  unfold EightTerminalSourceCases
  rcases hCP with hCP | hCP <;>
    rcases hPA with hPA | hPA <;>
    rcases hAE with hAE | hAE | hAE <;>
    rcases hEF with hEF | hEF | hEF | hEF <;> omega

theorem e_three_eight_terminal_source_cases
    (c p a e f i h g fr er ar pr : Nat)
    (hi : i<2) (hh : h<2) (hg : g<2)
    (hfr : fr<2) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hf : f≤15) (he : e≤12) (ha : a≤15) (hp : p≤9)
    (hform : f=8+4*i+2*h+g)
    (hc : c=9 ∨ c=12)
    (hFr : carry f fr=1)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 2 (carry p pr)) :
    EightTerminalSourceCases c p a e f i h g fr er pr := by
  have hCP := terminal_nine_twelve_source p c pr hp hpr hc hPC
  have hpCases : p=7 ∨ p=9 := by
    rcases hCP with h9 | h12
    · exact Or.inl h9.2
    · exact Or.inr h12.2.1
  have hPA := seven_nine_delayed_ten_source a p ar ha har hpCases hAP
  have haCases : a=6 ∨ a=8 ∨ a=15 := by
    rcases hPA with h7 | h9
    · rcases h7.2 with h6 | h15
      · exact Or.inl h6
      · exact Or.inr (Or.inr h15)
    · exact Or.inr (Or.inl h9.2)
  have hAE := six_eight_fifteen_delayed_sixteen_source e a er he her haCases hEA
  have heCases : e=1 ∨ e=8 ∨ e=9 ∨ e=10 := by
    rcases hAE with h6 | h8 | h15
    · exact Or.inr (Or.inr (Or.inl h6.2.1))
    · rcases h8.2 with h1 | h10
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr h10))
    · exact Or.inr (Or.inl h15.2)
  have hEF := selected_nongrowing_source f e fr hf hfr heCases hFr hFE
  exact terminal_source_linear_join c p a e f i h g fr er pr
    hi hh hg hform hCP hPA hAE hEF

private theorem zero_nongrowing_reverse_zero
    (f r n b : Nat) (hr : r<2) (hn : n<2)
    (hem : f=lowDigit 0 1+lowDigit 0 r)
    (hrev : carry f n=b) : b=0 := by
  have hd := (eThreeEightAccepted% small_column_digit) 0 r (by omega)
  rw [hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hem
  have hf8 : f≤8 := by omega
  have hc := (eThreeEightAccepted% small_column_carry) f n hf8 hn
  exact hrev.symm.trans hc

def EightFollowingCases
    (c p a e f ib hb gb fb eb pb i h g ir hr : Nat) : Prop :=
  (c=9 ∧ p=7 ∧ a=6 ∧ e=9 ∧ f=14 ∧
    ib=1 ∧ hb=1 ∧ gb=0 ∧ fb=0 ∧ eb=0 ∧
    i=9 ∧ ir=1 ∧ h=9 ∧ hr=1 ∧ g=0) ∨
  (c=12 ∧ p=9 ∧ a=8 ∧ e=1 ∧ f=10 ∧
    ib=0 ∧ hb=1 ∧ gb=0 ∧ fb=0 ∧ pb=1 ∧ 4≤i ∧ i≤7)

theorem e_three_eight_following_select
    (c p a e f ib hb gb fb eb pb i h g F ir hr gr fr : Nat)
    (old : EightTerminalSourceCases c p a e f ib hb gb fb eb pb)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=ib) (hHr : carry h hr=hb)
    (hGr : carry g gr=gb) (hFr : carry F fr=fb)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : F=lowDigit g 1+lowDigit g gr) :
    EightFollowingCases c p a e f ib hb gb fb eb pb i h g ir hr := by
  rcases old with h9 | h8 | h1 | h10
  · obtain ⟨hc,hp,ha,he,hf,hib,hhb,hgb,hfb,heb⟩ := h9
    obtain ⟨hi9,hir1,hh9,hhr1,hg0⟩ :=
      e_three_eight_following_high_middle_zero i h g ir hr hi hir hhr
        (hIr.trans hib) (hHr.trans hhb) hIH hHG
    exact Or.inl ⟨hc,hp,ha,he,hf,hib,hhb,hgb,hfb,heb,hi9,hir1,hh9,hhr1,hg0⟩
  · obtain ⟨_hc,_hp,_ha,_he,_hf,hib,_hhb,hgb,hfb⟩ := h8
    exact False.elim (e_three_eight_following_double_one_impossible
      i h g F ir hr gr fr hi hir hhr hgr hfr
      (hIr.trans hib) hIH hHG (hGr.trans hgb) hGF (hFr.trans hfb))
  · obtain ⟨hc,hp,ha,he,hf,hib,hhb,hgb,hfb,hpb⟩ := h1
    obtain ⟨hil,hiu⟩ := e_three_eight_following_zero_port_range
      i h g ir hr gr hir hhr (hIr.trans hib) (hHr.trans hhb)
        (hGr.trans hgb) hIH hHG
    exact Or.inr ⟨hc,hp,ha,he,hf,hib,hhb,hgb,hfb,hpb,hil,hiu⟩
  · obtain ⟨_hc,_hp,_ha,_he,_hf,hib,hhb,_hgb,hfb,_hpb⟩ := h10
    obtain ⟨_hi9,_hir1,_hh9,_hhr1,hg0⟩ :=
      e_three_eight_following_high_middle_zero i h g ir hr hi hir hhr
        (hIr.trans hib) (hHr.trans hhb) hIH hHG
    have hfb0 := zero_nongrowing_reverse_zero F gr fr fb hgr hfr
      (by simpa only [hg0] using hGF) hFr
    exact False.elim (Nat.one_ne_zero (hfb.symm.trans hfb0))

private theorem tiny_following_nongrowing
    (f e g r : Nat) (hg : g<2) (hr : r<2)
    (hf : f=1+g) (hem : e=lowDigit f 1+lowDigit f r) :
    1≤f ∧ f≤2 ∧ 3≤e ∧ e≤6 ∧ e=2*f+1+r := by
  have hf1 : 1≤f := by omega
  have hf2 : f≤2 := by omega
  have hd1 := (eThreeEightAccepted% small_column_digit) f 1 (by omega)
  have hdr := (eThreeEightAccepted% small_column_digit) f r (by omega)
  rw [hd1,hdr] at hem
  exact ⟨hf1,hf2,by omega,by omega,by omega⟩

private theorem following_nine_delay
    (e a r : Nat) (he : e≤6) (hr : r<2)
    (hem : a=lowDigit e 1+lowDigit 9 (carry e r)) : a=e+10 := by
  have hcarry := (eThreeEightAccepted% small_column_carry) e r (by omega) hr
  have hd := (eThreeEightAccepted% small_column_digit) e 1 (by omega)
  rw [hcarry,hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  omega

private theorem following_six_delay
    (a p r : Nat) (hal : 13≤a) (hau : a≤16) (hr : r<2)
    (hem : p=lowDigit a 0+lowDigit 6 (carry a r)) : p+3=a := by
  have hcarry := (eThreeEightAccepted% high_column_carry) a r
    (by omega) (by omega) hr
  have hd := (eThreeEightAccepted% high_column_digit) a 0
    (by omega) (by omega) (by decide)
  rw [hcarry,hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  omega

private theorem following_seven_delay
    (p c r : Nat) (hpl : 10≤p) (hpu : p≤13) (hr : r<2)
    (hem : c=lowDigit p 0+lowDigit 7 (carry p r)) : c+2=p := by
  have hcarry := (eThreeEightAccepted% high_column_carry) p r
    (by omega) (by omega) hr
  have hd := (eThreeEightAccepted% high_column_digit) p 0
    (by omega) (by omega) (by decide)
  rw [hcarry,hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  omega

private theorem following_linear_values
    (f e a p c r : Nat)
    (hf1 : 1≤f) (hf2 : f≤2) (he3 : 3≤e) (he6 : e≤6)
    (hFE : e=2*f+1+r) (hEA : a=e+10)
    (hAP : p+3=a) (hPC : c+2=p) (hc9 : 9≤c) :
    1≤f ∧ f≤2 ∧ 3≤e ∧ e≤6 ∧ e=2*f+1+r ∧
      a=e+10 ∧ p=e+7 ∧ c=e+5 ∧ 9≤c ∧ c≤11 := by
  omega


private theorem following_a_bounds (e a : Nat)
    (he3 : 3≤e) (he6 : e≤6) (hEA : a=e+10) : 13≤a ∧ a≤16 := by
  omega

private theorem following_p_bounds (a p : Nat)
    (hal : 13≤a) (hau : a≤16) (hAP : p+3=a) : 10≤p ∧ p≤13 := by
  omega

theorem e_three_eight_nine_following_values
    (f e a p c g fr er ar pr cr : Nat)
    (hg : g<2) (hfr : fr<2) (her : er<2)
    (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=1+g)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 9 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 6 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) :
    1≤f ∧ f≤2 ∧ 3≤e ∧ e≤6 ∧ e=2*f+1+fr ∧
      a=e+10 ∧ p=e+7 ∧ c=e+5 ∧ 9≤c ∧ c≤11 := by
  obtain ⟨hf1,hf2,he3,he6,hFEeq⟩ := tiny_following_nongrowing f e g fr hg hfr hF hFE
  have hEAeq := following_nine_delay e a er he6 her hEA
  obtain ⟨hal,hau⟩ := following_a_bounds e a he3 he6 hEAeq
  have hAPeq := following_six_delay a p ar hal hau har hAP
  obtain ⟨hpl,hpu⟩ := following_p_bounds a p hal hau hAPeq
  have hPCeq := following_seven_delay p c pr hpl hpu hpr hPC
  have hc9 := (eThreeEightAccepted% reverse_one_lower) c cr hcr hCr
  exact following_linear_values f e a p c fr
    hf1 hf2 he3 he6 hFEeq hEAeq hAPeq hPCeq hc9

#print axioms e_three_eight_incoming_shape
#print axioms e_three_eight_following_upper
#print axioms e_three_eight_following_double_one_impossible
#print axioms e_three_eight_following_high_middle_zero
#print axioms e_three_eight_following_zero_port_range
#print axioms e_three_eight_terminal_source_cases
#print axioms e_three_eight_following_select
#print axioms e_three_eight_nine_following_values

end Actual196FirstGrowingFifteenEThreeEightFollowingScalar
