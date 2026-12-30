import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFiveAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenthActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixPortsActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFive
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwoSevenEdge
private abbrev phase_lt := p196TwoSevenPhase
private abbrev actual_forward := p196TwoSevenForward
private abbrev take_value := p196TwoSevenValue
private abbrev actual_cut := p196TwoSevenCut
elab "p196TwoSevenSixtyFiveExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncomingActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncoming.extend_observed)
private abbrev extend_observed := p196TwoSevenSixtyFiveExtend

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private theorem retained_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoSevenTenth.OriginalProfile width rows base) :
    (Q rows base 64).take 6=[15,9,3,14,14,10] ∧
      (Q rows base 65).take 5=[5,13,8,10,6] := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,p⟩ := prior.prior.columns
  obtain ⟨w,x,a0,b0,c0,d0,k0,u,r,s,t,D,A,B,C,six⟩ :=
    prior.prior.prior.prior.prior.sixth
  have value63 : X rows base 63 5=14 := by
    have value := take_value _ _ 6 5 (by decide) p.prior.q63
    exact value
  have tFourteen : t.val=14 := six.tval.trans value63
  have cOne : C.val=1 := six.Ccut.trans p.prior.cut63_six
  have uTen : u.val=10 := by
    simpa only [tFourteen,cOne] using six.sixth64
  have q64 : (Q rows base 64).take 6=[15,9,3,14,14,10] := by
    simpa only [uTen] using six.prior.q64
  have seven : X rows base 61 5=7 := by
    have value := take_value _ _ 6 5 (by decide) p.prior.q61
    exact value
  have selected := prior.prior.prior.joint
  change Terminal56SixSixteenSixteenTwoJoint.Joint (X rows base 61 5)
    (H rows base 61 6) (H rows base 63 6) (X rows base 65 4) at selected
  rw [seven] at selected
  simp only [Terminal56SixSixteenSixteenTwoJoint.Joint,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  have fifth65 : X rows base 65 4=6 := by omega
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤11) prior.width_eleven
  have q65 := extend_observed width rows hc base hb 65 4 (by decide) hw5
    [5,13,8,10] six.prior.q65four
  have entry65 : (Q rows base 65).take 5=[5,13,8,10,6] := by
    simpa only [fifth65] using q65
  exact ⟨q64,entry65⟩

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h i j k l m : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSevenTenth.OriginalProfile width rows base
  columns : Terminal56SixSixteenSixteenTwoSevenIncoming.ColumnProfile
    width rows base a b c d e f g h i j k
  shared65 : Terminal65ThirteenEightTenSixPorts.RefinedProfile width rows base
  lcut : l.val=H rows base 64 7
  mcut : m.val=H rows base 65 6
  q64 : (Q rows base 64).take 7=[15,9,3,14,14,10,X rows base 64 6]
  image64 : (Q rows base 65).take 6=
    (step 64 [15,9,3,14,14,10,X rows base 64 6] l.val).take 6
  q65 : (Q rows base 65).take 6=[5,13,8,10,6,X rows base 65 5]
  formula64 : X rows base 64 6=seventh64 (X rows base 63 6) k.val
  formula65 : X rows base 65 5=sixth65 (X rows base 64 6) l.val
  gate65 : (X rows base 65 5+m.val)/10=H rows base 65 5

private theorem caps_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoSevenTenth.OriginalProfile width rows base) :
    ∃ a b c d e f g h i j k l m : Fin 2,
      ColumnProfile width rows base a b c d e f g h i j k l m := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,p⟩ := prior.prior.columns
  obtain ⟨old64,entry65⟩ := retained_prefixes width rows hc base hb prior
  have shared := Terminal65ThirteenEightTenSixPorts.caps_phase65_thirteen_eight_ten_six_refined_profile
    width rows hc base hb entry65
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤11) prior.width_eleven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have raw64 := extend_observed width rows hc base hb 64 6 (by decide) hw7
    [15,9,3,14,14,10] old64
  have q64 : (Q rows base 64).take 7=[15,9,3,14,14,10,X rows base 64 6] := by
    exact raw64
  have formula64 : X rows base 64 6=seventh64 (X rows base 63 6) k.val := by
    have value := take_value _ _ 7 6 (by decide) p.image63
    exact value.trans (seventh64_image _ _)
  obtain ⟨l,lcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  have image64 : (Q rows base 65).take 6=
      (step 64 [15,9,3,14,14,10,X rows base 64 6] l.val).take 6 := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q64] using out64
  have formula65 : X rows base 65 5=sixth65 (X rows base 64 6) l.val := by
    have value := take_value _ _ 6 5 (by decide) image64
    exact value.trans (sixth65_image _ _)
  have raw65 := extend_observed width rows hc base hb 65 5 (by decide) hw6
    [5,13,8,10,6] entry65
  have q65 : (Q rows base 65).take 6=[5,13,8,10,6,X rows base 65 5] := by
    exact raw65
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let m : Fin 2 := ⟨H rows base 65 6,
    Nat.lt_succ_of_le (ports65.2.2.2.2.1 6)⟩
  have mcut : m.val=H rows base 65 6 := rfl
  have cut65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6
    [5,13,8,10,6,X rows base 65 5] q65 m mcut
  have gate65 : (X rows base 65 5+m.val)/10=H rows base 65 5 := cut65.symm
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,{
    prior := prior
    columns := p
    shared65 := shared
    lcut := lcut
    mcut := mcut
    q64 := q64
    image64 := image64
    q65 := q65
    formula64 := formula64
    formula65 := formula65
    gate65 := gate65 }⟩

structure HighPorts (rows : List (List Nat)) (base : Nat) : Prop where
  sixth65 : X rows base 65 5=9
  cut65_six : H rows base 65 6=1
  cut57_eight : H rows base 57 8=1
  cut59_eight : H rows base 59 8=0
  cut61_seven : H rows base 61 7=1
  cut63_seven : H rows base 63 7=1
  seventh61 : X rows base 61 6=13
  seventh62 : X rows base 62 6=7
  seventh63 : X rows base 63 6=13
  seventh64 : X rows base 64 6=8
  q65 : (Q rows base 65).take 6=[5,13,8,10,6,9]

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSevenTenth.OriginalProfile width rows base
  columns : ∃ a b c d e f g h i j k l m : Fin 2,
    ColumnProfile width rows base a b c d e f g h i j k l m
  shared65 : Terminal65ThirteenEightTenSixPorts.RefinedProfile width rows base
  upper65 : X rows base 65 5≤9
  high65 : H rows base 65 5=1 → HighPorts rows base

theorem caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoSevenTenth.caps_phase56_six_sixteen_sixteen_two_seven_tenth_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,p⟩ :=
    caps_column_profile width rows hc base hb prior
  have source : X rows base 61 6=11+2*e.val+g.val := by
    simpa only [p.columns.ecut,p.columns.gcut] using prior.prior.seventh61
  have selected := late_profile e.val g.val i.val j.val k.val l.val
    (X rows base 61 6) (X rows base 62 6) (X rows base 63 6)
    (X rows base 64 6) (X rows base 65 5)
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ g.isLt)
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ l.isLt)
    source p.columns.formula62 p.columns.formula63 p.formula64 p.formula65 p.columns.cut63
  have high : H rows base 65 5=1 → HighPorts rows base := by
    intro high65
    have gate : (X rows base 65 5+m.val)/10=1 := p.gate65.trans high65
    obtain ⟨nine,mOne⟩ := high_source _ _ selected.1 (Nat.le_of_lt_succ m.isLt) gate
    obtain ⟨eOne,gZero,iOne,kOne,x13,u7,v13,w8⟩ := selected.2 nine
    exact {
      sixth65 := nine
      cut65_six := p.mcut.symm.trans mOne
      cut57_eight := p.columns.ecut.symm.trans eOne
      cut59_eight := p.columns.gcut.symm.trans gZero
      cut61_seven := p.columns.icut.symm.trans iOne
      cut63_seven := p.columns.kcut.symm.trans kOne
      seventh61 := x13
      seventh62 := u7
      seventh63 := v13
      seventh64 := w8
      q65 := by simpa only [nine] using p.q65 }
  exact {
    prior := prior
    columns := ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,p⟩
    shared65 := p.shared65
    upper65 := selected.1
    high65 := high }

theorem caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    X rows base 65 5≤9 := by
  exact (caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven).upper65

theorem caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_high_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7)
    (high65 : H rows base 65 5=1) : HighPorts rows base := by
  exact (caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven).high65 high65

#print axioms caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_upper
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_high_ports
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFive
