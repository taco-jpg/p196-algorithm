import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenFourEighthAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenFifteenEighthActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal61EightElevenFifteenFourEighth
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenFifteenEdge
private abbrev actual_forward := p196ElevenFifteenForward
private abbrev take_value := p196ElevenFifteenValue
private abbrev take_succ_getD := p196ElevenFifteenExtend
private abbrev actual_cut := p196ElevenFifteenSevenCut

private theorem append_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤64) (hw : n+1≤width)
    (p : List Nat) (entry : (Q rows base s).take n=p) :
    (Q rows base s).take (n+1)=p ++ [(Q rows base s).getD n 0] ∧
      (Q rows base s).getD n 0≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (by omega))
  have hi : n<(Q rows base s).length := by rw [ports.1]; omega
  have wide : (Q rows base s).take (n+1)=p ++ [(Q rows base s).getD n 0] := by
    rw [take_succ_getD _ n hi,entry]
  exact ⟨wide,ports.2.2.1 _ (List.mem_of_mem_take (by rw [wide]; simp))⟩

/-- The two actual shifted54 cuts are independent of its earlier cut7. -/
theorem caps_phase54_two_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 8≤width)
    (seventh : (Q rows base 54).getD 6 0=2)
    (eighth : (Q rows base 54).getD 7 0=9)
    (cut54 : H rows base 54 8=1) (cut55 : H rows base 55 8=1) : False := by
  have before : base+54-1=base+53 := by omega
  have next53 : (base+53+1)%240=base+54 := by omega
  have next54 : (base+54+1)%240=base+55 := by omega
  have edge53 := actual_edge width rows hc (base+53) (by omega)
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  rw [next53] at edge53
  rw [next54] at edge54
  have ports := edge_ports width (base+54) _ _ edge54
  have h6 : 6<(Q rows base 54).length := by rw [ports.1]; omega
  have h7 : 7<(Q rows base 54).length := by rw [ports.1]; omega
  have low6 := ports.2.2.2.1 6
  have low7 : lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 7=0 := by
    change lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) (6+1)=0
    rw [lowCarryAt_succ _ _ 6 h6,seventh]
    omega
  have low8 : lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 8=0 := by
    change lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) (7+1)=0
    rw [lowCarryAt_succ _ _ 7 h7,eighth,low7]
  have previous : highDigitAt (Q rows base 54)
      (scalarCarry (base+54)) (8-1)=0 := by
    change highDigitAt (Q rows base 54) (scalarCarry (base+54)) 7=0
    rw [highDigitAt_eq _ _ 7 h7,eighth]
    change (9+H rows base 54 8)%10=0
    rw [cut54]
  have edgeA : edgeB width (base+54-1) (Q rows base 53) (Q rows base 54)=true := by
    simpa only [before] using edge53
  have clockA : clock (base+54-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+54-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 55)
      (scalarCarry ((base+54+1)%240)) 8=1 := by
    simpa only [next54] using cut55
  exact ShiftedColumnTrap.shifted_no_trap width (base+54)
    (Q rows base 53) (Q rows base 54) (Q rows base 55)
    edgeA edge54 clockA advanceA clockB advanceB 8 (by decide)
    hw low8 cut54 target previous

structure EarlierEighthTrace (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x p y R : Fin 19) (K eta kappa : Fin 2) (X : Nat) : Prop where
  prior : Terminal61EightElevenFifteenFifthEightPredecessor.EarlierTrace
    rows base j x p y R K eta
  Xval : X=(Q rows base 54).getD 7 0
  kappa_cut : kappa.val=H rows base 54 8
  q54 : (Q rows base 54).take 8=source54 j x.val p.val y.val ++ [R.val,X]
  forward54 : (Q rows base 55).take 8=
    (step 54 (source54 j x.val p.val y.val ++ [R.val,X]) kappa.val).take 8
  same54 : eta.val=(X+kappa.val)/10
  selected54 : (R.val=2 ∧ K.val=0) ∨ (R.val=11 ∧ K.val=1)
  eighth55 : (Q rows base 55).getD 7 0=
    (X+(R.val+(y.val+(p.val+(x.val+low3 j)/10)/10)/10)/10)%10+
      (R.val+eta.val)%10

structure ColumnTrace (rows : List (List Nat)) (base : Nat)
    (w S t U V W X : Nat) (delta beta a b c d E : Fin 2) : Prop where
  wval : w=(Q rows base 55).getD 7 0
  Sval : S=(Q rows base 56).getD 7 0
  tval : t=(Q rows base 57).getD 6 0
  Uval : U=(Q rows base 58).getD 6 0
  Vval : V=(Q rows base 59).getD 6 0
  Wval : W=(Q rows base 60).getD 6 0
  Xval : X=(Q rows base 61).getD 5 0
  delta_cut : delta.val=H rows base 55 8
  beta_cut : beta.val=H rows base 56 8
  a_cut : a.val=H rows base 57 7
  b_cut : b.val=H rows base 58 7
  c_cut : c.val=H rows base 59 7
  d_cut : d.val=H rows base 60 7
  E_cut : E.val=H rows base 61 6
  q55 : (Q rows base 55).take 8=[7,6,7,14,11,5,4,w]
  q56 : (Q rows base 56).take 8=[14,12,15,9,3,11,9,S]
  q57 : (Q rows base 57).take 7=[8,9,5,13,5,1,t]
  q58 : (Q rows base 58).take 7=[16,18,11,6,11,3,U]
  q59 : (Q rows base 59).take 7=[15,16,11,8,8,5,V]
  q60 : (Q rows base 60).take 7=[11,14,3,17,16,10,W]
  q61 : (Q rows base 61).take 6=[7,8,11,15,8,X]
  forward55 : (Q rows base 56).take 8=
    (step 55 ((Q rows base 55).take 8) delta.val).take 8
  forward56 : (Q rows base 57).take 7=
    (step 56 ((Q rows base 56).take 8) beta.val).take 7
  forward57 : (Q rows base 58).take 7=
    (step 57 ((Q rows base 57).take 7) a.val).take 7
  forward58 : (Q rows base 59).take 7=
    (step 58 ((Q rows base 58).take 7) b.val).take 7
  forward59 : (Q rows base 60).take 7=
    (step 59 ((Q rows base 59).take 7) c.val).take 7
  forward60 : (Q rows base 61).take 6=
    (step 60 ((Q rows base 60).take 7) d.val).take 6
  same55 : H rows base 55 7=(w+delta.val)/10
  same56 : H rows base 56 7=(S+beta.val)/10
  same57 : H rows base 57 6=(t+a.val)/10
  same59 : H rows base 59 6=(V+c.val)/10
  same61 : H rows base 61 5=(X+E.val)/10
  image56 : S=w%10+(w+delta.val)%10
  image57 : t=9+(S+1)%10
  image58 : U=t%10+(t+a.val)%10
  image59 : V=U%10+3+(U+b.val)/10
  image60 : W=2*V+c.val
  image61 : X=(W+1)%10+(W+d.val)/10

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61EightElevenFifteenFifthEightPredecessor.ActualProfile width rows base
  seventh55 : (Q rows base 55).getD 6 0=4
  earlier54 : ∃ j : Fin 3, ∃ x p y R : Fin 19, ∃ K eta kappa : Fin 2,
    ∃ X : Nat, EarlierEighthTrace rows base j x p y R K eta kappa X
  trace : ∃ w S t U V W X : Nat, ∃ delta beta a b c d E : Fin 2,
    ColumnTrace rows base w S t U V W X delta beta a b c d E
  width_nine : 9≤width
  selected : Selected ((Q rows base 55).getD 7 0) (H rows base 55 8)
    ((Q rows base 57).getD 6 0)

theorem caps_phase57_thirteen_eleven_four_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hFour : (Q rows base 55).getD 6 0=4) :
    ActualProfile width rows base := by
  have prior := Terminal61EightElevenFifteenFifthEightPredecessor.
    caps_phase57_thirteen_eleven_predecessor_profile
      width rows hc base hb hfive hthirteen heleven
  have hw8 := prior.prior.width_eight
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have chosen := prior.selected
  simp only [Terminal61EightElevenFifteenFifthEightPredecessor.Selected] at chosen
  have mFourteen : (Q rows base 55).getD 3 0=14 := by omega
  have rFour : (Q rows base 55).getD 6 0=4 := hFour
  have zFive : (Q rows base 55).getD 5 0=5 := by omega
  have cut55seven : H rows base 55 7=1 := by omega
  have uEleven : (Q rows base 56).getD 5 0=11 := by omega
  have sNine : (Q rows base 56).getD 6 0=9 := by omega
  have kOne : (Q rows base 57).getD 5 0=1 := by omega
  have cut56seven : H rows base 56 7=0 := by
    rcases prior.prior.incoming56_seventh with h | h
    · exact h.2.2.2.2
    · omega
  have cut57six : H rows base 57 6=1 := by
    rcases prior.prior.branches57 with h | h
    · exact h.2.1
    · omega
  have r58Three : (Q rows base 58).getD 5 0=3 := by
    rcases prior.prior.branches57 with h | h
    · exact h.2.2.1
    · omega
  obtain ⟨B61,C63,D64,E65,old61⟩ := prior.prior.prior
  obtain ⟨m,Y,v,z,u,r,s,k,A,B,a55,b56,e57,alpha,beta7,gamma,joined⟩ := prior.incoming55
  let seven := joined.prior
  let six := seven.prior.prior
  have mval : m.val=14 := six.prior.mval.trans mFourteen
  have Yval : Y.val=11 := six.prior.yval.trans prior.fifth55
  have zval : z.val=5 := six.zval.trans zFive
  have uval : u.val=11 := six.uval.trans uEleven
  have rval : r.val=4 := seven.rval.trans rFour
  have sval : s.val=9 := seven.sval.trans sNine
  have vval : v.val=3 := by
    have value := six.fourth_val
    rw [hthirteen] at value
    omega
  have q55seven : (Q rows base 55).take 7=[7,6,7,14,11,5,4] := by
    simpa only [mval,Yval,zval,rval] using seven.q55
  have q56seven : (Q rows base 56).take 7=[14,12,15,9,3,11,9] := by
    simpa only [vval,uval,sval] using seven.q56
  obtain ⟨j,x,p,y,R,K,eta,earlier⟩ := prior.earlier54
  have imageFour : (image55 j x.val p.val y.val K.val).getD 3 0=14 :=
    (take_value _ _ 6 3 (by decide) earlier.prior.q55).symm.trans mFourteen
  have imageFive : (image55 j x.val p.val y.val K.val).getD 4 0=11 :=
    (take_value _ _ 6 4 (by decide) earlier.prior.q55).symm.trans prior.fifth55
  have imageSix : (image55 j x.val p.val y.val K.val).getD 5 0=5 :=
    (take_value _ _ 6 5 (by decide) earlier.prior.q55).symm.trans zFive
  have fibers := Terminal61EightElevenFifteenFifthEightPredecessor.incoming54_fibers
    j x.val p.val y.val K.val 14 (by omega) (by omega) (by omega) (by omega)
    (Or.inr rfl) imageFour imageFive
  have pValues : p.val=3 ∨ p.val=12 := by
    rcases fibers with h | h
    · omega
    · exact h.2.2
  have low3Le : low3 j≤1 := by have h := low3_bound j; omega
  have low4Le : (x.val+low3 j)/10≤1 := by omega
  have low5Le : (p.val+(x.val+low3 j)/10)/10≤1 := by omega
  have yValues := Terminal61EightElevenFifteenFifthEightPredecessor.earlier_sixth_fourteen
    y.val K.val p.val ((x.val+low3 j)/10) (by omega) (by omega)
    low4Le pValues
    ((image55_coordinates j x.val p.val y.val K.val).2.2.symm.trans imageSix)
  have RValues := four_seventh_preimage y.val K.val R.val eta.val
    ((p.val+(x.val+low3 j)/10)/10) yValues (by omega) (by omega)
    (by omega) low5Le earlier.same54 (rFour.symm.trans earlier.seventh55)
  let X54 := (Q rows base 54).getD 7 0
  have q54eight : (Q rows base 54).take 8=
      source54 j x.val p.val y.val ++ [R.val,X54] := by
    have extended := append_actual width rows hc base hb 54 7 (by decide) hw8 _ earlier.q54
    simpa only [List.append_assoc] using extended.1
  obtain ⟨kappa,kappaCut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  change (Q rows base 55).take 8=
    (step 54 ((Q rows base 54).take 8) kappa.val).take 8 at out54
  rw [q54eight] at out54
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have rec54 := highCarryAt_eq (Q rows base 54) (scalarCarry (base+54)) 7
    (by rw [ports54.1]; omega)
  change H rows base 54 7=(X54+H rows base 54 8)/10 at rec54
  have same54 : eta.val=(X54+kappa.val)/10 := by
    simpa only [←kappaCut] using earlier.eta_cut.trans rec54
  have wImage : (Q rows base 55).getD 7 0=
      (X54+(R.val+(y.val+(p.val+(x.val+low3 j)/10)/10)/10)/10)%10+
        (R.val+eta.val)%10 := by
    have value := (take_value _ _ 8 7 (by decide) out54).trans
      (Terminal61EightElevenFifteenFifteenEighth.eighth54_image
        j x.val p.val y.val R.val X54 kappa.val)
    rw [←same54] at value
    exact value
  have Xbound : X54≤18 := ports54.2.2.1 X54
    (List.mem_of_mem_take (by rw [q54eight]; simp))
  have low6Le : (y.val+(p.val+(x.val+low3 j)/10)/10)/10≤1 := by omega
  have wSimple := eighth_image_reduce R.val
    ((y.val+(p.val+(x.val+low3 j)/10)/10)/10) X54 eta.val
    ((Q rows base 55).getD 7 0) (by omega) low6Le wImage
  have wUpper := eighth_upper R.val X54 eta.val
    ((Q rows base 55).getD 7 0) (by omega) (by omega) wSimple
  have corner : (Q rows base 55).getD 7 0=12 →
      H rows base 55 8=1 → False := by
    intro twelve high55
    have forced := eighth_twelve_corner R.val X54 eta.val kappa.val
      (by omega) Xbound (by omega) (by omega) same54 (twelve.symm.trans wSimple)
    have actualR : (Q rows base 54).getD 6 0=2 :=
      earlier.Rval.symm.trans forced.1
    have actualX : (Q rows base 54).getD 7 0=9 := forced.2.1
    have high54 : H rows base 54 8=1 := kappaCut.symm.trans forced.2.2.2
    exact caps_phase54_two_nine_high_excluded
      width rows hc base hb hw8 actualR actualX high54 high55
  let w := (Q rows base 55).getD 7 0
  let S := (Q rows base 56).getD 7 0
  let t := (Q rows base 57).getD 6 0
  let U := (Q rows base 58).getD 6 0
  let V := (Q rows base 59).getD 6 0
  let W := (Q rows base 60).getD 6 0
  let X := (Q rows base 61).getD 5 0
  have wide55 := append_actual width rows hc base hb 55 7 (by decide) hw8 _ q55seven
  have wide56 := append_actual width rows hc base hb 56 7 (by decide) hw8 _ q56seven
  have q57six : (Q rows base 57).take 6=[8,9,5,13,5,1] := by
    have wide := append_actual width rows hc base hb 57 5 (by decide) hw6 _ prior.prior.q57
    simpa only [kOne] using wide.1
  have q58six : (Q rows base 58).take 6=[16,18,11,6,11,3] := by
    have wide := append_actual width rows hc base hb 58 5 (by decide) hw6 _ prior.prior.q58
    simpa only [r58Three] using wide.1
  have wide57 := append_actual width rows hc base hb 57 6 (by decide) hw7 _ q57six
  have wide58 := append_actual width rows hc base hb 58 6 (by decide) hw7 _ q58six
  have wide59 := append_actual width rows hc base hb 59 6 (by decide) hw7 _ prior.prior.q59
  have wide60 := append_actual width rows hc base hb 60 6 (by decide) hw7 _ prior.prior.q60
  have wide61 := append_actual width rows hc base hb 61 5 (by decide) hw6 _ old61.q61
  have q55 : (Q rows base 55).take 8=[7,6,7,14,11,5,4,w] := wide55.1
  have q56 : (Q rows base 56).take 8=[14,12,15,9,3,11,9,S] := wide56.1
  have q57 : (Q rows base 57).take 7=[8,9,5,13,5,1,t] := wide57.1
  have q58 : (Q rows base 58).take 7=[16,18,11,6,11,3,U] := wide58.1
  have q59 : (Q rows base 59).take 7=[15,16,11,8,8,5,V] := wide59.1
  have q60 : (Q rows base 60).take 7=[11,14,3,17,16,10,W] := wide60.1
  have q61 : (Q rows base 61).take 6=[7,8,11,15,8,X] := wide61.1
  obtain ⟨delta,deltaCut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨beta,betaCut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨a,aCut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨b,bCut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨c,cCut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨d,dCut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (Q rows base 56).take 8=(step 55 ((Q rows base 55).take 8) delta.val).take 8 at out55
  change (Q rows base 57).take 7=(step 56 ((Q rows base 56).take 8) beta.val).take 7 at out56
  change (Q rows base 58).take 7=(step 57 ((Q rows base 57).take 7) a.val).take 7 at out57
  change (Q rows base 59).take 7=(step 58 ((Q rows base 58).take 7) b.val).take 7 at out58
  change (Q rows base 60).take 7=(step 59 ((Q rows base 59).take 7) c.val).take 7 at out59
  change (Q rows base 61).take 6=(step 60 ((Q rows base 60).take 7) d.val).take 6 at out60
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  let E : Fin 2 := ⟨H rows base 61 6,Nat.lt_succ_of_le (ports61.2.2.2.2.1 6)⟩
  have Ecut : E.val=H rows base 61 6 := rfl
  have rec55 := actual_cut width rows hc (base+55) (by omega) 7 hw8 _ q55 delta deltaCut
  have rec56 := actual_cut width rows hc (base+56) (by omega) 7 hw8 _ q56 beta betaCut
  have rec57 := actual_cut width rows hc (base+57) (by omega) 6 hw7 _ q57 a aCut
  have rec59 := actual_cut width rows hc (base+59) (by omega) 6 hw7 _ q59 c cCut
  have rec61 := actual_cut width rows hc (base+61) (by omega) 5 hw6 _ q61 E Ecut
  change H rows base 55 7=(w+delta.val)/10 at rec55
  change H rows base 56 7=(S+beta.val)/10 at rec56
  change H rows base 57 6=(t+a.val)/10 at rec57
  change H rows base 59 6=(V+c.val)/10 at rec59
  change H rows base 61 5=(X+E.val)/10 at rec61
  have one55 : (w+delta.val)/10=1 := rec55.symm.trans cut55seven
  have zero56 : (S+beta.val)/10=0 := rec56.symm.trans cut56seven
  have one57 : (t+a.val)/10=1 := rec57.symm.trans cut57six
  have zero59 : (V+c.val)/10=0 := rec59.symm.trans prior.prior.cut59_six
  have zero61 : (X+E.val)/10=0 := rec61.symm.trans old61.cut61_five
  have first : S=w%10+(w+delta.val)%10 := by
    have row := out55
    rw [q55] at row
    exact (take_value _ _ 8 7 (by decide) row).trans (image56 w delta.val)
  have second : t=9+(S+1)%10 := by
    have row := out56
    rw [q56] at row
    have value := (take_value _ _ 7 6 (by decide) row).trans (Terminal61EightElevenFifteenFifteenEighth.image57 S beta.val)
    rw [zero56] at value
    change t=(S+1)%10+9 at value
    omega
  have third : U=t%10+(t+a.val)%10 := by
    have row := out57
    rw [q57] at row
    exact (take_value _ _ 7 6 (by decide) row).trans (Terminal61EightElevenFifteenFifteenEighth.image58 t a.val)
  have fourth : V=U%10+3+(U+b.val)/10 := by
    have row := out58
    rw [q58] at row
    have value := (take_value _ _ 7 6 (by decide) row).trans (Terminal61EightElevenFifteenFifteenEighth.image59 U b.val)
    have Ubound : U≤18 := wide58.2
    have quotient : (U+b.val)/10≤1 := by omega
    have digit : (3+(U+b.val)/10)%10=3+(U+b.val)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [digit] at value
    omega
  have fifth : W=2*V+c.val := by
    have row := out59
    rw [q59] at row
    have value := (take_value _ _ 7 6 (by decide) row).trans (Terminal61EightElevenFifteenFifteenEighth.image60 V c.val)
    have sumSmall : V+c.val<10 := by omega
    have Vsmall : V<10 := by omega
    rw [Nat.mod_eq_of_lt Vsmall,Nat.mod_eq_of_lt sumSmall] at value
    omega
  have sixth : X=(W+1)%10+(W+d.val)/10 := by
    have row := out60
    rw [q60] at row
    have value := (take_value _ _ 6 5 (by decide) row).trans (Terminal61EightElevenFifteenFifteenEighth.image61 W d.val)
    have Wbound : W≤18 := wide60.2
    have quotient : (W+d.val)/10≤1 := by omega
    have digit : (10+(W+d.val)/10)%10=(W+d.val)/10 := by omega
    simpa only [digit] using value
  have Vbound := Terminal61EightElevenFifteenFifteenEighth.late_middle_bound V c.val W d.val X E.val
    (by omega) (by omega) (by omega) (by omega) fifth sixth (by omega)
  have late := Terminal61EightElevenFifteenFifteenEighth.late_seventh_values t a.val U b.val V
    (by omega) wide57.2 (by omega) (by omega) one57 third fourth Vbound
  have selected := incoming_eighth_selected w delta.val S beta.val t
    wUpper (by omega) (by omega) one55 first (by omega) second late.1
    (fun twelve high => corner twelve (deltaCut.symm.trans high))
  have wValues : w=10 ∨ w=11 := by
    simp only [Selected] at selected
    omega
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have fixed : width=8 := by omega
      have tail := caps_scalar_tail width rows hc (base+55) (by omega)
      rw [fixed] at tail
      change w=scalar (base+55) at tail
      rcases hb with rfl | rfl | rfl
      · change w=16 at tail
        omega
      · change w=10 at tail
        have Xvalues := eighth_ten_source R.val X54 eta.val kappa.val
          (by omega) Xbound (by omega) (by omega) same54 (tail.symm.trans wSimple)
        have tail54 := caps_scalar_tail width rows hc (80+54) (by decide)
        rw [fixed] at tail54
        change X54=14 at tail54
        omega
      · change w=4 at tail
        omega
  refine {
    prior := prior
    seventh55 := hFour
    earlier54 := ⟨j,x,p,y,R,K,eta,kappa,X54,{
      prior := earlier,Xval := rfl,kappa_cut := kappaCut,q54 := q54eight
      forward54 := out54,same54 := same54,selected54 := RValues,eighth55 := wImage }⟩
    trace := ⟨w,S,t,U,V,W,X,delta,beta,a,b,c,d,E,{
      wval := rfl,Sval := rfl,tval := rfl,Uval := rfl,Vval := rfl,Wval := rfl,Xval := rfl
      delta_cut := deltaCut,beta_cut := betaCut,a_cut := aCut,b_cut := bCut
      c_cut := cCut,d_cut := dCut,E_cut := Ecut
      q55 := q55,q56 := q56,q57 := q57,q58 := q58,q59 := q59,q60 := q60,q61 := q61
      forward55 := out55,forward56 := out56,forward57 := out57
      forward58 := out58,forward59 := out59,forward60 := out60
      same55 := rec55,same56 := rec56,same57 := rec57,same59 := rec59,same61 := rec61
      image56 := first,image57 := second,image58 := third
      image59 := fourth,image60 := fifth,image61 := sixth }⟩
    width_nine := hw9
    selected := ?_ }
  simpa only [deltaCut,aCut] using selected

theorem caps_phase57_thirteen_eleven_four_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hFour : (Q rows base 55).getD 6 0=4) :
    (Q rows base 55).getD 7 0∈[10,11] := by
  have p := caps_phase57_thirteen_eleven_four_eighth_profile
    width rows hc base hb hfive hthirteen heleven hFour
  have selected := p.selected
  simp only [Selected] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem caps_phase57_thirteen_eleven_four_seventh57_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hFour : (Q rows base 55).getD 6 0=4) :
    (Q rows base 57).getD 6 0∈[10,11,12] := by
  have p := caps_phase57_thirteen_eleven_four_eighth_profile
    width rows hc base hb hfive hthirteen heleven hFour
  have selected := p.selected
  simp only [Selected] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem caps_phase57_thirteen_eleven_four_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hFour : (Q rows base 55).getD 6 0=4) : 9≤width := by
  exact (caps_phase57_thirteen_eleven_four_eighth_profile
    width rows hc base hb hfive hthirteen heleven hFour).width_nine

theorem caps_phase57_thirteen_eleven_four_eighth_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hFour : (Q rows base 55).getD 6 0=4)
    (hTwelve : (Q rows base 55).getD 7 0=12) : False := by
  have values := caps_phase57_thirteen_eleven_four_eighth_values
    width rows hc base hb hfive hthirteen heleven hFour
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

#print axioms caps_phase54_two_nine_high_excluded
#print axioms caps_phase57_thirteen_eleven_four_eighth_profile
#print axioms caps_phase57_thirteen_eleven_four_eighth_values
#print axioms caps_phase57_thirteen_eleven_four_seventh57_values
#print axioms caps_phase57_thirteen_eleven_four_width_nine
#print axioms caps_phase57_thirteen_eleven_four_eighth_twelve_excluded
end W20ScalarT240.Terminal61EightElevenFifteenFourEighth
