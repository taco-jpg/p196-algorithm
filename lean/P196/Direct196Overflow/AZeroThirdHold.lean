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
  have hxcase : x = 1 ∨ x = 10 := by
    rcases hp with hp | hp
    · rw [hp] at hxe
      omega
    · rw [hp] at hxe
      omega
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
  obtain ⟨bb0,bh1,bc0,bl1,bo0⟩ :=
    nongrowth_data 1 1 (b 0) (a 0) (pb 0) (pb 1)
      (hbg 0 (by decide)) hb0l hb0h (hbt 0 (by decide)) (hbe 0 (by decide))
  have bv0 : b 0 = 14 := by omega
  have bp1l : (pb 1).low = 1 := by omega
  have bp1h : (pb 1).high = 0 := by omega
  obtain ⟨cb0,ch1,cc0,cl1,co0⟩ :=
    nongrowth_data 0 0 (c 0) (b 0) (pc 0) (pc 1)
      (hcg 0 (by decide)) hc0l hc0h (hct 0 (by decide)) (hce 0 (by decide))
  have cv0 : c 0 = 7 := by omega
  have cp1l : (pc 1).low = 0 := by omega
  have cp1h : (pc 1).high = 0 := by omega
  obtain ⟨db0,dh1,dc0,dl1,do0⟩ :=
    nongrowth_data 0 0 (d 0) (c 0) (pd 0) (pd 1)
      (hdg 0 (by decide)) hd0l hd0h (hdt 0 (by decide)) (hde 0 (by decide))
  have dv0 : d 0 = 3 := by omega
  have dp1l : (pd 1).low = 0 := by omega
  have dp1h : (pd 1).high = 1 := by omega
  obtain ⟨bb1,bh2,bc1,bl2,bo1⟩ :=
    nongrowth_data 1 0 (b 1) (a 1) (pb 1) (pb 2)
      (hbg 1 (by decide)) bp1l bp1h (hbt 1 (by decide)) (hbe 1 (by decide))
  obtain ⟨cb1,ch2,cc1,cl2,co1⟩ :=
    nongrowth_data 0 0 (c 1) (b 1) (pc 1) (pc 2)
      (hcg 1 (by decide)) cp1l cp1h (hct 1 (by decide)) (hce 1 (by decide))
  obtain ⟨db1,dh2,dc1,dl2,do1⟩ :=
    nongrowth_data 0 1 (d 1) (c 1) (pd 1) (pd 2)
      (hdg 1 (by decide)) dp1l dp1h (hdt 1 (by decide)) (hde 1 (by decide))
  have ha1 : a 1 = 9 ∨ a 1 = 14 := by omega
  have bv1 : b 1 = 4 ∨ b 1 = 6 ∨ b 1 = 9 := by omega
  have cv1 : c 1 = 2 ∨ c 1 = 3 ∨ c 1 = 4 := by omega
  have dv1large : 11 ≤ d 1 := by omega
  have ho0 : emit (pe 0) (e 0) (pe 1).high = 3 :=
    (hee 0 (by decide)).trans dv0
  obtain ⟨dv1,ev1,ep2l,ep2h,ep2d⟩ :=
    overflow_three_then_large p (e 0) (e 1) (d 1) (pe 0) (pe 1) (pe 2)
      hp he0h (heg 0 (by decide)) (heg 1 (by decide)) he0l he0d
      (het 0 (by decide)) ho0 (het 1 (by decide)) (hee 1 (by decide)) dv1large
  rcases hshape with ⟨ha1,ha2⟩ | ⟨ha1,hrest⟩
  · have bv1' : b 1 = 6 := by omega
    have cv1' : c 1 = 3 := by omega
    have bp2l : (pb 2).low = 0 := by omega
    have bp2h : (pb 2).high = 1 := by omega
    have cp2l : (pc 2).low = 0 := by omega
    have cp2h : (pc 2).high = 0 := by omega
    have dp2l : (pd 2).low = 1 := by omega
    have dp2h : (pd 2).high = 1 := by omega
    obtain ⟨bb2,bh3,bc2,bl3,bo2⟩ :=
      nongrowth_data 0 1 (b 2) (a 2) (pb 2) (pb 3)
        (hbg 2 (by decide)) bp2l bp2h (hbt 2 (by decide)) (hbe 2 (by decide))
    have bv2 : b 2 = 17 := by omega
    obtain ⟨cb2,ch3,cc2,cl3,co2⟩ :=
      nongrowth_data 0 0 (c 2) (b 2) (pc 2) (pc 3)
        (hcg 2 (by decide)) cp2l cp2h (hct 2 (by decide)) (hce 2 (by decide))
    have cv2 : c 2 = 8 := by omega
    obtain ⟨db2,dh3,dc2,dl3,do2⟩ :=
      nongrowth_data 1 1 (d 2) (c 2) (pd 2) (pd 3)
        (hdg 2 (by decide)) dp2l dp2h (hdt 2 (by decide)) (hde 2 (by decide))
    have dv2 : d 2 = 13 := by omega
    obtain ⟨eb2,eh3,ec2,el3,ed3,eo2⟩ :=
      overflow_data 0 1 0 (e 2) (d 2) (pe 2) (pe 3)
        (heg 2 (by decide)) ep2l ep2h ep2d (het 2 (by decide)) (hee 2 (by decide))
    have hm : e 2 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega
  · have bv1' : b 1 = 4 := by omega
    have cv1' : c 1 = 2 := by omega
    have bp2l : (pb 2).low = 0 := by omega
    have bp2h : (pb 2).high = 0 := by omega
    have cp2l : (pc 2).low = 0 := by omega
    have cp2h : (pc 2).high = 0 := by omega
    have dp2l : (pd 2).low = 1 := by omega
    have dp2h : (pd 2).high = 0 := by omega
    obtain ⟨bb2,bh3,bc2,bl3,bo2⟩ :=
      nongrowth_data 0 0 (b 2) (a 2) (pb 2) (pb 3)
        (hbg 2 (by decide)) bp2l bp2h (hbt 2 (by decide)) (hbe 2 (by decide))
    obtain ⟨cb2,ch3,cc2,cl3,co2⟩ :=
      nongrowth_data 0 0 (c 2) (b 2) (pc 2) (pc 3)
        (hcg 2 (by decide)) cp2l cp2h (hct 2 (by decide)) (hce 2 (by decide))
    obtain ⟨db2,dh3,dc2,dl3,do2⟩ :=
      nongrowth_data 1 0 (d 2) (c 2) (pd 2) (pd 3)
        (hdg 2 (by decide)) dp2l dp2h (hdt 2 (by decide)) (hde 2 (by decide))
    obtain ⟨eb2,eh3,ec2,el3,ed3,eo2⟩ :=
      overflow_data 0 1 0 (e 2) (d 2) (pe 2) (pe 3)
        (heg 2 (by decide)) ep2l ep2h ep2d (het 2 (by decide)) (hee 2 (by decide))
    rcases hrest with ⟨ha2,ha3,ha4⟩ | ⟨ha2,ha3⟩
    · have bv2 : b 2 = 7 := by omega
      have cv2 : c 2 = 3 := by omega
      have dv2 : d 2 = 1 := by omega
      have ev2 : e 2 = 11 := by omega
      have bp3l : (pb 3).low = 0 := by omega
      have bp3h : (pb 3).high = 0 := by omega
      have cp3l : (pc 3).low = 0 := by omega
      have cp3h : (pc 3).high = 1 := by omega
      have dp3l : (pd 3).low = 0 := by omega
      have dp3h : (pd 3).high = 0 := by omega
      have ep3l : (pe 3).low = 1 := by omega
      have ep3d : (pe 3).delay.toNat = 1 + (pe 3).high := by omega
      obtain ⟨bb3,bh4,bc3,bl4,bo3⟩ :=
        nongrowth_data 0 0 (b 3) (a 3) (pb 3) (pb 4)
          (hbg 3 (by decide)) bp3l bp3h (hbt 3 (by decide)) (hbe 3 (by decide))
      have bv3 : b 3 = 7 := by omega
      have bp4l : (pb 4).low = 0 := by omega
      have bp4h : (pb 4).high = 0 := by omega
      obtain ⟨cb3,ch4,cc3,cl4,co3⟩ :=
        nongrowth_data 0 1 (c 3) (b 3) (pc 3) (pc 4)
          (hcg 3 (by decide)) cp3l cp3h (hct 3 (by decide)) (hce 3 (by decide))
      have cv3 : c 3 = 13 := by omega
      have cp4l : (pc 4).low = 1 := by omega
      have cp4h : (pc 4).high = 1 := by omega
      obtain ⟨db3,dh4,dc3,dl4,do3⟩ :=
        nongrowth_data 0 0 (d 3) (c 3) (pd 3) (pd 4)
          (hdg 3 (by decide)) dp3l dp3h (hdt 3 (by decide)) (hde 3 (by decide))
      have dv3 : d 3 = 6 := by omega
      have dp4l : (pd 4).low = 0 := by omega
      have dp4h : (pd 4).high = 1 := by omega
      obtain ⟨eb3,eh4,ec3,el4,ed4,eo3⟩ :=
        overflow_data 1 (pe 3).high (1 + (pe 3).high) (e 3) (d 3) (pe 3) (pe 4)
          (heg 3 (by decide)) ep3l rfl ep3d (het 3 (by decide)) (hee 3 (by decide))
      have ev3 : e 3 = 4 ∨ e 3 = 13 := by omega
      have ep4d : (pe 4).delay.toNat ≤ 5 := by omega
      obtain ⟨bb4,bh5,bc4,bl5,bo4⟩ :=
        nongrowth_data 0 0 (b 4) (a 4) (pb 4) (pb 5)
          (hbg 4 (by decide)) bp4l bp4h (hbt 4 (by decide)) (hbe 4 (by decide))
      have bv4 : b 4 = 2 ∨ b 4 = 4 := by omega
      obtain ⟨cb4,ch5,cc4,cl5,co4⟩ :=
        nongrowth_data 1 1 (c 4) (b 4) (pc 4) (pc 5)
          (hcg 4 (by decide)) cp4l cp4h (hct 4 (by decide)) (hce 4 (by decide))
      have cv4 : c 4 = 10 ∨ c 4 = 11 := by omega
      obtain ⟨db4,dh5,dc4,dl5,do4⟩ :=
        nongrowth_data 0 1 (d 4) (c 4) (pd 4) (pd 5)
          (hdg 4 (by decide)) dp4l dp4h (hdt 4 (by decide)) (hde 4 (by decide))
      have dv4 : d 4 = 15 := by omega
      obtain ⟨eb4,eh5,ec4,el5,ed5,eo4⟩ :=
        overflow_data (pe 4).low (pe 4).high (pe 4).delay.toNat
          (e 4) (d 4) (pe 4) (pe 5)
          (heg 4 (by decide)) rfl rfl rfl (het 4 (by decide)) (hee 4 (by decide))
      have hm : (e 4 + (pe 4).low) % 10 < 10 := Nat.mod_lt _ (by decide)
      omega
    · have bv2 : b 2 = 4 := by omega
      have cv2 : c 2 = 2 := by omega
      have dv2 : d 2 = 0 := by omega
      have ev2 : e 2 = 10 := by omega
      have bp3l : (pb 3).low = 0 := by omega
      have bp3h : (pb 3).high = 1 := by omega
      have cp3l : (pc 3).low = 0 := by omega
      have cp3h : (pc 3).high = 0 := by omega
      have dp3l : (pd 3).low = 0 := by omega
      have dp3h : (pd 3).high = 1 := by omega
      have ep3l : (pe 3).low = 1 := by omega
      have ep3d : (pe 3).delay.toNat = (pe 3).high := by omega
      obtain ⟨bb3,bh4,bc3,bl4,bo3⟩ :=
        nongrowth_data 0 1 (b 3) (a 3) (pb 3) (pb 4)
          (hbg 3 (by decide)) bp3l bp3h (hbt 3 (by decide)) (hbe 3 (by decide))
      have bv3 : b 3 = 9 ∨ b 3 = 14 ∨ b 3 = 17 := by omega
      obtain ⟨cb3,ch4,cc3,cl4,co3⟩ :=
        nongrowth_data 0 0 (c 3) (b 3) (pc 3) (pc 4)
          (hcg 3 (by decide)) cp3l cp3h (hct 3 (by decide)) (hce 3 (by decide))
      have cv3 : c 3 = 4 ∨ c 3 = 7 ∨ c 3 = 8 := by omega
      obtain ⟨db3,dh4,dc3,dl4,do3⟩ :=
        nongrowth_data 0 1 (d 3) (c 3) (pd 3) (pd 4)
          (hdg 3 (by decide)) dp3l dp3h (hdt 3 (by decide)) (hde 3 (by decide))
      have dv3 : 12 ≤ d 3 := by omega
      obtain ⟨eb3,eh4,ec3,el4,ed4,eo3⟩ :=
        overflow_data 1 (pe 3).high (pe 3).high (e 3) (d 3) (pe 3) (pe 4)
          (heg 3 (by decide)) ep3l rfl ep3d (het 3 (by decide)) (hee 3 (by decide))
      have hm : (e 3 + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      omega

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

private theorem route_after_two_holds (q : Nat → Nat) (n finish : Nat)
    (hr : Route 1 (interval q 2 (n + 7)) finish)
    (h2 : q 2 = 9) (h3 : q 3 = 9) :
    q 4 = 9 ∨ (q 4 = 14 ∧ q 5 = 14) := by
  have hr' : Route 1 (q 4 :: q 5 :: interval q 6 (n + 3)) finish :=
    route_nine_tail (q 3) _ finish
      (route_nine_tail (q 2) _ finish hr h2) h3
  cases hr' with
  | hold _ _ => exact Or.inl rfl
  | move htail =>
    right
    refine ⟨rfl,?_⟩
    have htwo : Route 2 (q 5 :: interval q 6 (n + 3)) finish := htail
    cases htwo with
    | hold hs _ => simp [canHold] at hs
    | move _ => rfl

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
  cases hr' with
  | move htail =>
    left
    refine ⟨rfl,?_⟩
    have htwo : Route 2 (q 6 :: q 7 :: q 8 :: interval q 9 n) finish := htail
    cases htwo with
    | hold hs _ => simp [canHold] at hs
    | move _ => rfl
  | hold _ htail =>
    right
    refine ⟨rfl,?_⟩
    cases htail with
    | hold _ htail =>
      right
      refine ⟨rfl,?_⟩
      cases htail with
      | hold _ _ => exact Or.inl rfl
      | move _ => exact Or.inr rfl
    | move htail =>
      left
      refine ⟨rfl,?_⟩
      have htwo : Route 2 (q 7 :: q 8 :: interval q 9 n) finish := htail
      cases htwo with
      | hold hs _ => simp [canHold] at hs
      | move htail =>
        refine ⟨rfl,?_⟩
        have hthree : Route 3 (q 8 :: interval q 9 n) finish := htail
        cases hthree with
        | hold _ _ => exact Or.inl rfl
        | move _ => exact Or.inr rfl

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
