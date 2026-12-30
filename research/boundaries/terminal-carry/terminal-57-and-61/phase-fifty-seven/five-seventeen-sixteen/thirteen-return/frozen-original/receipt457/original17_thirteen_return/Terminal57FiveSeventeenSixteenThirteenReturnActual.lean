import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturnAlgebra
import P196.W20ScalarT240.Terminal65SeventeenSevenEdgeFifthActual
import P196.W20ScalarT240.Terminal61EightTwelveElevenTenFutureActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturn
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SeventeenThirteenReturnActualEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_edge)
private abbrev actual_edge := p196SeventeenThirteenReturnActualEdge

elab "p196SeventeenThirteenReturnPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.phase_lt)
private abbrev phase_lt := p196SeventeenThirteenReturnPhaseLt

elab "p196SeventeenThirteenReturnActualForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_forward)
private abbrev actual_forward := p196SeventeenThirteenReturnActualForward

elab "p196SeventeenThirteenReturnActualCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_cut)
private abbrev actual_cut := p196SeventeenThirteenReturnActualCut

elab "p196SeventeenThirteenReturnTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.take_value)
private abbrev take_value := p196SeventeenThirteenReturnTakeValue

elab "p196SeventeenThirteenReturnImageValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.image_value)
private abbrev image_value := p196SeventeenThirteenReturnImageValue

elab "p196SeventeenThirteenReturnExtendOne" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
    `W20ScalarT240.Terminal57FiveFifteenFourteenNext.extend_one)
private abbrev extend_one := p196SeventeenThirteenReturnExtendOne

elab "p196SeventeenThirteenReturnLowLateProfile" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
    `W20ScalarT240.Terminal57FiveFifteenFourteenNext.low_late_profile)
private abbrev low_late_profile := p196SeventeenThirteenReturnLowLateProfile

theorem caps_phase61_eight_twelve_eleven_small_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Nat) (hy : y≤12)
    (entry61 : (Q rows base 61).take 6=[7,8,12,11,11,y]) : False := by
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have hw : 6≤width := by
    have lengths := congrArg List.length entry61
    simp only [List.length_take,List.length_cons,List.length_nil] at lengths
    rw [ports61.1] at lengths
    omega
  have entry5 : (Q rows base 61).take 5=[7,8,12,11,11] := by
    simpa only [List.take_take] using congrArg (List.take 5) entry61
  obtain ⟨A,B,C,D,prior⟩ := low_late_profile width rows hc base hb
    (Nat.le_trans (by decide : 5≤6) hw) entry5
  have cut61 : H rows base 61 5=1 := prior.acut.symm.trans prior.selected.1
  have cut63 : H rows base 63 5=0 := prior.ccut.symm.trans prior.selected.2.1
  have Aone : A=(1 : Fin 2) := Fin.ext prior.selected.1
  have Czero : C=(0 : Fin 2) := Fin.ext prior.selected.2.1
  have literal := fixed_low_rows B
  have entry62 : (Q rows base 62).take 5=[15,17,5,4,4] :=
    prior.q62.trans (by simpa only [Aone] using literal.1)
  have entry63 : (Q rows base 63).take 5=[7,14,13,9,8] :=
    prior.q63.trans (by simpa only [Aone] using literal.2.1)
  have entry64 : (Q rows base 64).take 5=[15,9,7,9,17] :=
    prior.q64.trans (by simpa only [Aone,Czero] using literal.2.2)
  have entry65 : (Q rows base 65).take 4=[5,17,17,7] :=
    prior.q65.trans prior.selected.2.2
  obtain ⟨t,tval,raw62⟩ := extend_one width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw _ entry62
  obtain ⟨z,zval,raw63⟩ := extend_one width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw _ entry63
  obtain ⟨w,wval,raw64⟩ := extend_one width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw _ entry64
  obtain ⟨x,xval,raw65⟩ := extend_one width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 4
    (Nat.le_trans (by decide : 5≤6) hw) _ entry65
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 62).take 6=
    (step 61 ((Q rows base 61).take 6) a.val).take 6 at out61
  have timage : t.val=(y+1)%10+(y+a.val)%10 := by
    have image := image_value _ _ 6 5 (by decide) out61
    rw [entry61,sixth62_image] at image
    exact tval.trans image
  have source := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw _ entry61 a acut
  change H rows base 61 5=(y+a.val)/10 at source
  have sourceOne : (y+a.val)/10=1 := source.symm.trans cut61
  have tbound : t.val≤6 := by
    rw [timage]
    exact first_small_bound y a.val hy (Nat.le_of_lt_succ a.isLt) sourceOne
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 63).take 6=
    (step 62 ((Q rows base 62).take 6) b.val).take 6 at out62
  have zimage : z.val=t.val%10+(4+(t.val+b.val)/10)%10 := by
    have image := image_value _ _ 6 5 (by decide) out62
    rw [raw62,sixth63_image] at image
    exact zval.trans image
  have zbound : 4≤z.val := by
    have selected := second_small_bound t.val b.val tbound (Nat.le_of_lt_succ b.isLt)
    rw [zimage,selected.2]
    omega
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 64).take 6=
    (step 63 ((Q rows base 63).take 6) c.val).take 6 at out63
  have wimage : w.val=z.val%10+(z.val+c.val)%10 := by
    have image := image_value _ _ 6 5 (by decide) out63
    rw [raw63,sixth64_image] at image
    exact wval.trans image
  have middle := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw _ raw63 c ccut
  change H rows base 63 5=(z.val+c.val)/10 at middle
  have middleZero : (z.val+c.val)/10=0 := middle.symm.trans cut63
  have wbounds : 8≤w.val ∧ w.val≤18 := by
    rw [wimage]
    exact third_small_bound z.val c.val zbound (Nat.le_of_lt_succ c.isLt) middleZero
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw 5 (by decide)
  change (Q rows base 65).take 5=
    (step 64 ((Q rows base 64).take 6) d.val).take 5 at out64
  have ximage : x.val=(w.val+1)%10+(17+(w.val+d.val)/10)%10 := by
    have image := image_value _ _ 5 4 (by decide) out64
    rw [raw64,fifth65_image] at image
    exact xval.trans image
  have xbounds : 7≤x.val ∧ x.val≤17 := by
    rw [ximage]
    exact last_small_bound w.val d.val wbounds.1 wbounds.2 (Nat.le_of_lt_succ d.isLt)
  exact Terminal65SeventeenSevenEdgeFifth.caps_phase65_seventeen_seven_bounded_fifth_excluded
    width rows hc base hb hw x.val xbounds.1 xbounds.2 raw65

theorem caps_phase56_seven_six_high59_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 8≤width)
    (entry56 : (Q rows base 56).take 7=[14,12,15,9,7,18,6])
    (entry57 : (Q rows base 57).take 6=[8,9,5,17,16,15])
    (entry58 : (Q rows base 58).take 6=[16,18,11,15,14,12])
    (entry59 : (Q rows base 59).take 6=[15,16,11,8,11,8])
    (entry60 : (Q rows base 60).take 6=[11,14,3,18,2,18])
    (entry61 : (Q rows base 61).take 5=[7,8,12,11,11])
    (cut57 : H rows base 57 6=1)
    (cut59 : H rows base 59 6=1) : False := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw
  obtain ⟨x,xval,raw56⟩ := extend_one width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 7 hw _ entry56
  obtain ⟨s,sval,raw57⟩ := extend_one width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 6 hw7 _ entry57
  obtain ⟨u,uval,raw58⟩ := extend_one width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 hw7 _ entry58
  obtain ⟨v,vval,raw59⟩ := extend_one width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 hw7 _ entry59
  obtain ⟨w,wval,raw60⟩ := extend_one width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ entry60
  obtain ⟨y,yval,raw61⟩ := extend_one width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ entry61
  obtain ⟨f56,fcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw 7 (by decide)
  change (Q rows base 57).take 7=
    (step 56 ((Q rows base 56).take 8) f56.val).take 7 at out56
  have simage : s.val=x.val%10+(6+(x.val+f56.val)/10)%10 := by
    have image := image_value _ _ 7 6 (by decide) out56
    rw [raw56,seventh57_image] at image
    exact sval.trans image
  have sbound : s.val≤16 := by
    rw [simage]
    exact next57_upper x.val f56.val (Nat.le_of_lt_succ x.isLt)
      (Nat.le_of_lt_succ f56.isLt)
  obtain ⟨g57,gcut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  change (Q rows base 58).take 7=
    (step 57 ((Q rows base 57).take 7) g57.val).take 7 at out57
  have uimage : u.val=(s.val+1)%10+(s.val+g57.val)%10 := by
    have image := image_value _ _ 7 6 (by decide) out57
    rw [raw57,seventh58_image] at image
    exact uval.trans image
  have source57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 6 hw7 _ raw57 g57 gcut
  change H rows base 57 6=(s.val+g57.val)/10 at source57
  have sourceOne : (s.val+g57.val)/10=1 := source57.symm.trans cut57
  have ubound : u.val≤14 := by
    rw [uimage]
    exact next58_upper s.val g57.val sbound (Nat.le_of_lt_succ g57.isLt) sourceOne
  obtain ⟨h58,hcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  change (Q rows base 59).take 7=
    (step 58 ((Q rows base 58).take 7) h58.val).take 7 at out58
  have vimage : v.val=(u.val+1)%10+(12+(u.val+h58.val)/10)%10 := by
    have image := image_value _ _ 7 6 (by decide) out58
    rw [raw58,seventh59_image] at image
    exact vval.trans image
  have vbound : v.val≤11 := by
    rw [vimage]
    exact next59_upper u.val h58.val ubound (Nat.le_of_lt_succ h58.isLt)
  obtain ⟨i59,icut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  change (Q rows base 60).take 7=
    (step 59 ((Q rows base 59).take 7) i59.val).take 7 at out59
  have wimage : w.val=v.val%10+(v.val+i59.val)%10 := by
    have image := image_value _ _ 7 6 (by decide) out59
    rw [raw59,seventh60_image] at image
    exact wval.trans image
  have source59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 hw7 _ raw59 i59 icut
  change H rows base 59 6=(v.val+i59.val)/10 at source59
  have middleOne : (v.val+i59.val)/10=1 := source59.symm.trans cut59
  obtain ⟨j60,jcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (Q rows base 61).take 6=
    (step 60 ((Q rows base 60).take 7) j60.val).take 6 at out60
  have yimage : y.val=(w.val+1)%10+(18+(w.val+j60.val)/10)%10 := by
    have image := image_value _ _ 6 5 (by decide) out60
    rw [raw60,sixth61_image] at image
    exact yval.trans image
  have ybound : y.val≤12 := by
    rw [yimage,wimage]
    exact next61_upper v.val i59.val j60.val vbound
      (Nat.le_of_lt_succ i59.isLt) (Nat.le_of_lt_succ j60.isLt) middleOne
  exact caps_phase61_eight_twelve_eleven_small_sixth_excluded
    width rows hc base hb y.val ybound raw61

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSixteenTail.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma b58 c59 d60
  width_eight : 8≤width
  r_thirteen : r.val=13
  alpha_zero : alpha.val=0
  k_fifteen : k.val=15
  gamma_one : gamma.val=1
  q55 : (Q rows base 55).take 7=[7,6,7,14,13,8,13]
  q56 : (Q rows base 56).take 7=[14,12,15,9,7,18,6]
  q57 : (Q rows base 57).take 6=[8,9,5,17,16,15]
  q58 : (Q rows base 58).take 6=[16,18,11,15,14,12]
  q59 : (Q rows base 59).take 6=[15,16,11,8,11,8]
  q60 : (Q rows base 60).take 6=[11,14,3,18,2,17]
  q61 : (Q rows base 61).take 5=[7,8,12,11,10]
  c59_zero : c59.val=0
  cut59_six_zero : H rows base 59 6=0
  future61 : Terminal61EightTwelveElevenTenFuture.ActualProfile width rows base

theorem profile_thirteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 : Fin 2)
    (old : Terminal57FiveSeventeenSixteenTail.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma b58 c59 d60)
    (hr : r.val=13) :
    ActualProfile width rows base m y v z u r s k
      A B a b e alpha beta gamma b58 c59 d60 := by
  have low := old.prior.prior
  have nine := low.prior
  have seventh := nine.prior
  have incoming := seventh.prior
  have highWidth := incoming.prior
  have joined := highWidth.prior
  have source := joined.prior
  have hw : 8≤width := highWidth.width_eight
  have chosen : alpha.val=0 ∧ k.val=15 ∧ gamma.val=1 := by
    rcases old.chosen with left | right
    · have incompatible : r.val=11 := left.1
      omega
    · exact right.2
  have alphaZero : alpha.val=0 := chosen.1
  have gammaOne : gamma=(1 : Fin 2) := Fin.ext chosen.2.2
  have kFifteen : k.val=15 := chosen.2.1
  have hsixteen : (Q rows base 57).getD 4 0=16 :=
    take_value _ _ 6 4 (by decide) old.prior.q57
  have sixteen := nine.sixteen hsixteen
  have uEighteen : u.val=18 := sixteen.1
  have zEight : z.val=8 := sixteen.2.1
  have sSix : s.val=6 := by
    simpa only [zEight,hr,alphaZero,Terminal55SevenSeventh.seventh56] using source.s_eq
  have entry55 : (Q rows base 55).take 7=[7,6,7,14,13,8,13] := by
    simpa only [incoming.m_fourteen,incoming.y_thirteen,zEight,hr] using source.q55
  have entry56 : (Q rows base 56).take 7=[14,12,15,9,7,18,6] := by
    simpa only [incoming.v_seven,uEighteen,sSix] using source.q56
  have entry57 : (Q rows base 57).take 6=[8,9,5,17,16,15] := by
    simpa only [kFifteen] using old.prior.q57
  have literal := (Terminal57FiveSeventeenSixteenTail.remaining_rows b58 c59 d60).2
  have entry58 : (Q rows base 58).take 6=[16,18,11,15,14,12] :=
    old.prior.q58.trans (by simpa only [kFifteen,gammaOne] using literal.1)
  have cut57 : H rows base 57 6=1 := old.prior.gamma_cut.symm.trans chosen.2.2
  have cZero : c59.val=0 := by
    have bound := c59.isLt
    have bits : c59.val=0 ∨ c59.val=1 := by omega
    rcases bits with zero | one
    · exact zero
    · have entry60 : (Q rows base 60).take 6=[11,14,3,18,2,18] := by
        simpa only [one] using old.q60
      have entry61 : (Q rows base 61).take 5=[7,8,12,11,11] := by
        simpa only [one] using old.q61
      have cut59 : H rows base 59 6=1 := old.prior.c59_cut.symm.trans one
      exact False.elim (caps_phase56_seven_six_high59_excluded
        width rows hc base hb hw entry56 entry57 entry58 old.q59 entry60 entry61
        cut57 cut59)
  have entry60 : (Q rows base 60).take 6=[11,14,3,18,2,17] := by
    simpa only [cZero] using old.q60
  have entry61 : (Q rows base 61).take 5=[7,8,12,11,10] := by
    simpa only [cZero] using old.q61
  have future := Terminal61EightTwelveElevenTenFuture.caps_phase61_eight_twelve_eleven_ten_profile
    width rows hc base hb entry61
  exact {
    prior := old
    width_eight := hw
    r_thirteen := hr
    alpha_zero := alphaZero
    k_fifteen := kFifteen
    gamma_one := chosen.2.2
    q55 := entry55
    q56 := entry56
    q57 := entry57
    q58 := entry58
    q59 := old.q59
    q60 := entry60
    q61 := entry61
    c59_zero := cZero
    cut59_six_zero := old.prior.c59_cut.symm.trans cZero
    future61 := future }

theorem caps_phase57_five_seventeen_sixteen_thirteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hsixteen : (Q rows base 57).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19,
    ∃ A B a b e alpha beta gamma b58 c59 d60 : Fin 2,
      ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,prior,chosen⟩ :=
    Terminal65SeventeenSevenSmallFifth.caps_phase57_five_seventeen_sixteen_thirteen_profile
      width rows hc base hb hfive hseventeen hsixteen
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,
    profile_thirteen_return width rows hc base hb m y v z u r s k
      A B a b e alpha beta gamma b58 c59 d60 prior chosen.1⟩

theorem caps_phase57_five_seventeen_sixteen_return_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hsixteen : (Q rows base 57).getD 4 0=16) :
    (Q rows base 61).take 5=[7,8,12,11,10] ∧ H rows base 59 6=0 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,p⟩ :=
    caps_phase57_five_seventeen_sixteen_thirteen_return_profile
      width rows hc base hb hfive hseventeen hsixteen
  exact ⟨p.q61,p.cut59_six_zero⟩

#print axioms caps_phase61_eight_twelve_eleven_small_sixth_excluded
#print axioms caps_phase56_seven_six_high59_excluded
#print axioms profile_thirteen_return
#print axioms caps_phase57_five_seventeen_sixteen_thirteen_return_profile
#print axioms caps_phase57_five_seventeen_sixteen_return_ten
end W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturn
