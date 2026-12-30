import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncomingAlgebra
import P196.W20ScalarT240.Terminal53SixFourTenNinthSourceActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoSevenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_edge)
private abbrev actual_edge := p196TwoSevenEdge

elab "p196TwoSevenPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.phase_lt)
private abbrev phase_lt := p196TwoSevenPhase

elab "p196TwoSevenFacts" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.phase_facts)
private abbrev phase_facts := p196TwoSevenFacts

elab "p196TwoSevenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_forward)
private abbrev actual_forward := p196TwoSevenForward

elab "p196TwoSevenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.take_value)
private abbrev take_value := p196TwoSevenValue

elab "p196TwoSevenCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_cut)
private abbrev actual_cut := p196TwoSevenCut

elab "p196TwoSevenBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.getD_bound)
private abbrev getD_bound := p196TwoSevenBound

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i
abbrev L (rows : List (List Nat)) (base s i : Nat) : Nat :=
  lowCarryAt (Q rows base s) (leftLow (base+s) (cut (base+s))) i

private theorem extend_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤69) (hw : n+1≤width)
    (p : List Nat) (hp : (Q rows base s).take n=p) :
    (Q rows base s).take (n+1)=p ++ [X rows base s n] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : n<(Q rows base s).length := by rw [ports.1]; omega
  rw [take_succ_getD _ n index,hp]

private theorem width_ten_of_cut55
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (q55 : (Q rows base 55).take 8=[7,6,3,5,8,8,2,10])
    (cut55 : H rows base 55 8=0) : 10≤width := by
  have facts55 := phase_facts base 55 hb (by decide)
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ facts55.1)
  have index7 : 7<(Q rows base 55).length := by rw [ports55.1]; omega
  have value55 : X rows base 55 7=10 :=
    take_value _ _ 8 7 (by decide) q55
  have low8 : L rows base 55 8=1 := by
    rw [lowCarryAt_succ _ _ 7 index7,value55]
    have bound := ports55.2.2.2.1 7
    omega
  by_cases wide : 10≤width
  · exact wide
  · have widthNine : width=9 := by omega
    subst width
    have index8 : 8<(Q rows base 55).length := by rw [ports55.1]; decide
    have full : H rows base 55 9=scalarCarry (base+55) := by
      simpa only [ports55.1] using
        highCarryAt_length (Q rows base 55) (scalarCarry (base+55))
    have tail55 : X rows base 55 8=scalar (base+55) := by
      simpa only [tailDigit] using caps_scalar_tail 9 rows hc (base+55) facts55.1
    have link := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55)) 8 index8
    change H rows base 55 8=(X rows base 55 8+H rows base 55 9)/10 at link
    rw [tail55,full] at link
    have scalarZero : scalarCarry (base+55)=0 :=
      (scalar_facts_all (base+55)).2.2.1.symm.trans (link.symm.trans cut55)
    have odd : (base+55)%2=1 := by rcases hb with rfl | rfl | rfl <;> decide
    have boundary := caps_odd_tail_carry 9 rows hc (base+55) facts55.1 odd
    change L rows base 55 8=scalarCarry (base+55) at boundary
    exact False.elim (by omega)

structure BaseProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoJoint.OriginalProfile width rows base
  width_ten : 10≤width
  q53 : (Q rows base 53).take 8=[12,10,5,6,7,6,4,10]
  q54 : (Q rows base 54).take 8=[5,1,11,12,14,12,9,0]
  q55 : (Q rows base 55).take 8=[7,6,3,5,8,8,2,10]
  q56 : (Q rows base 56).take 8=[14,12,6,10,16,16,5,0]
  q57 : (Q rows base 57).take 7=[8,9,7,8,14,12,5]
  q58 : (Q rows base 58).take 7=[16,18,14,17,9,5,11]
  q59 : (Q rows base 59).take 7=[15,16,14,13,7,15,7]
  q60 : (Q rows base 60).take 7=[11,14,10,7,16,10,15]
  q61 : (Q rows base 61).take 6=[7,6,8,14,8,7]
  q62 : (Q rows base 62).take 6=[15,12,17,8,17,15]
  q63 : (Q rows base 63).take 6=[7,9,11,16,16,14]
  cut53_eight : H rows base 53 8=0
  cut55_eight : H rows base 55 8=0
  cut57_seven : H rows base 57 7=0
  cut59_seven : H rows base 59 7=0
  cut61_six : H rows base 61 6=1
  cut63_six : H rows base 63 6=1

theorem caps_phase56_six_sixteen_sixteen_two_seven_base_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    BaseProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoJoint.caps_phase56_six_sixteen_sixteen_two_joint_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  have cuts : H rows base 61 6=1 ∧ H rows base 63 6=1 := by
    have chosen := prior.joint
    rw [hSeven] at chosen
    simp only [Terminal56SixSixteenSixteenTwoJoint.Joint,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at chosen
    omega
  obtain ⟨r1,t1,l1,m1,n1,s1,a1,b1,c1,d1,e1,f1,late⟩ :=
    prior.prior.prior.late
  have picked : Terminal56SixSixteenSixteenTwoSixth.TailPorts
      a1.val c1.val e1.val f1.val 7 := by
    simpa only [hSeven] using late.selected
  obtain ⟨aZero,cZero,eZero⟩ := tail_seven a1.val c1.val e1.val f1.val
    (Nat.le_of_lt_succ a1.isLt) (Nat.le_of_lt_succ c1.isLt)
    (Nat.le_of_lt_succ e1.isLt) picked
  obtain ⟨tZero,lFive,mEleven,nSeven,sFifteen⟩ :=
    tail_seven_rows b1.val d1.val (Nat.le_of_lt_succ b1.isLt)
      (Nat.le_of_lt_succ d1.isLt) t1.val l1.val m1.val n1.val s1.val
      (by simpa only [late.source_ten,aZero] using late.prior.image56)
      late.prior.image57
      (by simpa only [cZero] using late.prior.image58)
      late.prior.image59
      (by simpa only [eZero] using late.seventh60)
  have q55 : (Q rows base 55).take 8=[7,6,3,5,8,8,2,10] := by
    simpa only [late.source_ten] using late.prior.q55
  have cut55 : H rows base 55 8=0 := late.prior.acut.symm.trans aZero
  have width10 := width_ten_of_cut55 width rows hc base hb
    prior.prior.prior.incoming.width_nine q55 cut55
  obtain ⟨j,x,y,u,t,p,s,k,r,T,l,m,n,z,R,
    a,b,c,A,B,C,D,E,F,G,H0,aa,bb,cc,dd,ee,mu,nu,old⟩ :=
    prior.prior.prior.incoming.prior
  have eqj : j=(1 : Fin 3) := Fin.ext old.middle.1
  have zTen : z.val=10 := old.earlier.zval.trans
    (take_value _ _ 8 7 (by decide) prior.prior.prior.incoming.q53)
  have Rzero : R.val=0 := by
    rcases old.eighth with h | h
    · exact h.2.2
    · have impossible : (12 : Nat)=10 := h.1.symm.trans zTen
      omega
  have q54 : (Q rows base 54).take 8=[5,1,11,12,14,12,9,0] := by
    simpa only [eqj,Terminal56SixSixteenSixthSource.source54,
      old.earlier.uTwelve,old.earlier.tNine,Rzero] using old.earlier.q54
  obtain ⟨w0,x0,a0,b0,c0,d0,k0,u0,r0,s0,t0,D0,A0,B0,C0,six⟩ :=
    prior.prior.prior.sixth
  have rSeven : r0.val=7 := six.rval.trans hSeven
  have Aone : A0.val=1 := six.Acut.trans cuts.1
  have sFifteen0 : s0.val=15 := by
    simpa only [rSeven,Aone] using six.sixth62
  have quotient62 : (15+B0.val)/10=1 := by
    have bound := Nat.le_of_lt_succ B0.isLt
    omega
  have tFourteen : t0.val=14 := by
    simpa only [sFifteen0,quotient62] using six.sixth63
  exact {
    prior := prior
    width_ten := width10
    q53 := prior.prior.prior.incoming.q53
    q54 := q54
    q55 := q55
    q56 := by simpa only [tZero] using late.prior.q56
    q57 := by simpa only [lFive] using late.prior.q57
    q58 := by simpa only [mEleven] using late.prior.q58
    q59 := by simpa only [nSeven] using late.prior.q59
    q60 := by simpa only [sFifteen] using late.q60
    q61 := by simpa only [rSeven] using six.q61
    q62 := by simpa only [sFifteen0] using six.q62
    q63 := by simpa only [tFourteen] using six.q63
    cut53_eight := prior.prior.prior.incoming.cut53_eight
    cut55_eight := cut55
    cut57_seven := late.prior.ccut.symm.trans cZero
    cut59_seven := late.prior.ecut.symm.trans eZero
    cut61_six := cuts.1
    cut63_six := cuts.2 }

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h i j k : Fin 2) : Prop where
  prior : BaseProfile width rows base
  incoming52 : Terminal53SixFourTenNinthSource.ActualProfile width rows base
  acut : a.val=H rows base 53 9
  q53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,X rows base 53 8]
  image53 : (Q rows base 54).take 9=(step 53 [12,10,5,6,7,6,4,10,X rows base 53 8] a.val).take 9
  bcut : b.val=H rows base 54 9
  q54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,X rows base 54 8]
  image54 : (Q rows base 55).take 9=(step 54 [5,1,11,12,14,12,9,0,X rows base 54 8] b.val).take 9
  ccut : c.val=H rows base 55 9
  q55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,X rows base 55 8]
  image55 : (Q rows base 56).take 9=(step 55 [7,6,3,5,8,8,2,10,X rows base 55 8] c.val).take 9
  dcut : d.val=H rows base 56 9
  q56 : (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,X rows base 56 8]
  image56 : (Q rows base 57).take 8=(step 56 [14,12,6,10,16,16,5,0,X rows base 56 8] d.val).take 8
  ecut : e.val=H rows base 57 8
  q57 : (Q rows base 57).take 8=[8,9,7,8,14,12,5,X rows base 57 7]
  image57 : (Q rows base 58).take 8=(step 57 [8,9,7,8,14,12,5,X rows base 57 7] e.val).take 8
  fcut : f.val=H rows base 58 8
  q58 : (Q rows base 58).take 8=[16,18,14,17,9,5,11,X rows base 58 7]
  image58 : (Q rows base 59).take 8=(step 58 [16,18,14,17,9,5,11,X rows base 58 7] f.val).take 8
  gcut : g.val=H rows base 59 8
  q59 : (Q rows base 59).take 8=[15,16,14,13,7,15,7,X rows base 59 7]
  image59 : (Q rows base 60).take 8=(step 59 [15,16,14,13,7,15,7,X rows base 59 7] g.val).take 8
  hcut : h.val=H rows base 60 8
  q60 : (Q rows base 60).take 8=[11,14,10,7,16,10,15,X rows base 60 7]
  image60 : (Q rows base 61).take 7=(step 60 [11,14,10,7,16,10,15,X rows base 60 7] h.val).take 7
  icut : i.val=H rows base 61 7
  q61 : (Q rows base 61).take 7=[7,6,8,14,8,7,X rows base 61 6]
  image61 : (Q rows base 62).take 7=(step 61 [7,6,8,14,8,7,X rows base 61 6] i.val).take 7
  jcut : j.val=H rows base 62 7
  q62 : (Q rows base 62).take 7=[15,12,17,8,17,15,X rows base 62 6]
  image62 : (Q rows base 63).take 7=(step 62 [15,12,17,8,17,15,X rows base 62 6] j.val).take 7
  kcut : k.val=H rows base 63 7
  q63 : (Q rows base 63).take 7=[7,9,11,16,16,14,X rows base 63 6]
  image63 : (Q rows base 64).take 7=(step 63 [7,9,11,16,16,14,X rows base 63 6] k.val).take 7
  formula54 : X rows base 54 8=ninth54 (X rows base 53 8) a.val
  formula55 : X rows base 55 8=ninth55 (X rows base 54 8) b.val
  formula56 : X rows base 56 8=ninth56 (X rows base 55 8) c.val
  formula57 : X rows base 57 7=eighth57 (X rows base 56 8) d.val
  formula58 : X rows base 58 7=eighth58 (X rows base 57 7) e.val
  formula59 : X rows base 59 7=eighth59 (X rows base 58 7) f.val
  formula60 : X rows base 60 7=eighth60 (X rows base 59 7) g.val
  formula61 : X rows base 61 6=seventh61 (X rows base 60 7) h.val
  formula62 : X rows base 62 6=seventh62 (X rows base 61 6) i.val
  formula63 : X rows base 63 6=seventh63 (X rows base 62 6) j.val
  cut53 : (X rows base 53 8+a.val)/10=0
  cut55 : (X rows base 55 8+c.val)/10=0
  cut57 : (X rows base 57 7+e.val)/10=0
  cut59 : (X rows base 59 7+g.val)/10=0
  cut61 : (X rows base 61 6+i.val)/10=1
  cut63 : (X rows base 63 6+k.val)/10=1

private theorem caps_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : BaseProfile width rows base) :
    ∃ (a b c d e f g h i j k : Fin 2), ColumnProfile width rows base a b c d e f g h i j k := by
  have shared := Terminal53SixFourTenNinthSource.caps_phase53_six_four_ten_ninth_source_profile
    width rows hc base hb prior.width_ten prior.prior.prior.prior.incoming.incoming prior.q53
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) prior.width_ten
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤10) prior.width_ten
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤10) prior.width_ten
  have q53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,X rows base 53 8] := by
    simpa only using extend_observed width rows hc base hb 53 8 (by decide) hw9 _ prior.q53
  have q54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,X rows base 54 8] := by
    simpa only using extend_observed width rows hc base hb 54 8 (by decide) hw9 _ prior.q54
  have q55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,X rows base 55 8] := by
    simpa only using extend_observed width rows hc base hb 55 8 (by decide) hw9 _ prior.q55
  have q56 : (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,X rows base 56 8] := by
    simpa only using extend_observed width rows hc base hb 56 8 (by decide) hw9 _ prior.q56
  have q57 : (Q rows base 57).take 8=[8,9,7,8,14,12,5,X rows base 57 7] := by
    simpa only using extend_observed width rows hc base hb 57 7 (by decide) hw8 _ prior.q57
  have q58 : (Q rows base 58).take 8=[16,18,14,17,9,5,11,X rows base 58 7] := by
    simpa only using extend_observed width rows hc base hb 58 7 (by decide) hw8 _ prior.q58
  have q59 : (Q rows base 59).take 8=[15,16,14,13,7,15,7,X rows base 59 7] := by
    simpa only using extend_observed width rows hc base hb 59 7 (by decide) hw8 _ prior.q59
  have q60 : (Q rows base 60).take 8=[11,14,10,7,16,10,15,X rows base 60 7] := by
    simpa only using extend_observed width rows hc base hb 60 7 (by decide) hw8 _ prior.q60
  have q61 : (Q rows base 61).take 7=[7,6,8,14,8,7,X rows base 61 6] := by
    simpa only using extend_observed width rows hc base hb 61 6 (by decide) hw7 _ prior.q61
  have q62 : (Q rows base 62).take 7=[15,12,17,8,17,15,X rows base 62 6] := by
    simpa only using extend_observed width rows hc base hb 62 6 (by decide) hw7 _ prior.q62
  have q63 : (Q rows base 63).take 7=[7,9,11,16,16,14,X rows base 63 6] := by
    simpa only using extend_observed width rows hc base hb 63 6 (by decide) hw7 _ prior.q63
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 9 (by decide) hw9 9 (by decide)
  have image53 : (Q rows base 54).take 9=
      (step 53 [12,10,5,6,7,6,4,10,X rows base 53 8] a.val).take 9 := by
    simpa only [forwardPrefix,q53] using out53
  have formula54 : X rows base 54 8=ninth54 (X rows base 53 8) a.val :=
    (take_value _ _ 9 8 (by decide) image53).trans
      (ninth54_image (X rows base 53 8) a.val)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 9 (by decide) hw9 9 (by decide)
  have image54 : (Q rows base 55).take 9=
      (step 54 [5,1,11,12,14,12,9,0,X rows base 54 8] b.val).take 9 := by
    simpa only [forwardPrefix,q54] using out54
  have formula55 : X rows base 55 8=ninth55 (X rows base 54 8) b.val :=
    (take_value _ _ 9 8 (by decide) image54).trans
      (ninth55_image (X rows base 54 8) b.val)
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  have image55 : (Q rows base 56).take 9=
      (step 55 [7,6,3,5,8,8,2,10,X rows base 55 8] c.val).take 9 := by
    simpa only [forwardPrefix,q55] using out55
  have formula56 : X rows base 56 8=ninth56 (X rows base 55 8) c.val :=
    (take_value _ _ 9 8 (by decide) image55).trans
      (ninth56_image (X rows base 55 8) c.val)
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  have image56 : (Q rows base 57).take 8=
      (step 56 [14,12,6,10,16,16,5,0,X rows base 56 8] d.val).take 8 := by
    simpa only [forwardPrefix,q56] using out56
  have formula57 : X rows base 57 7=eighth57 (X rows base 56 8) d.val :=
    (take_value _ _ 8 7 (by decide) image56).trans
      (eighth57_image (X rows base 56 8) d.val)
  obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 8 (by decide) hw8 8 (by decide)
  have image57 : (Q rows base 58).take 8=
      (step 57 [8,9,7,8,14,12,5,X rows base 57 7] e.val).take 8 := by
    simpa only [forwardPrefix,q57] using out57
  have formula58 : X rows base 58 7=eighth58 (X rows base 57 7) e.val :=
    (take_value _ _ 8 7 (by decide) image57).trans
      (eighth58_image (X rows base 57 7) e.val)
  obtain ⟨f,fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 8 (by decide) hw8 8 (by decide)
  have image58 : (Q rows base 59).take 8=
      (step 58 [16,18,14,17,9,5,11,X rows base 58 7] f.val).take 8 := by
    simpa only [forwardPrefix,q58] using out58
  have formula59 : X rows base 59 7=eighth59 (X rows base 58 7) f.val :=
    (take_value _ _ 8 7 (by decide) image58).trans
      (eighth59_image (X rows base 58 7) f.val)
  obtain ⟨g,gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 8 (by decide) hw8 8 (by decide)
  have image59 : (Q rows base 60).take 8=
      (step 59 [15,16,14,13,7,15,7,X rows base 59 7] g.val).take 8 := by
    simpa only [forwardPrefix,q59] using out59
  have formula60 : X rows base 60 7=eighth60 (X rows base 59 7) g.val :=
    (take_value _ _ 8 7 (by decide) image59).trans
      (eighth60_image (X rows base 59 7) g.val)
  obtain ⟨h,hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  have image60 : (Q rows base 61).take 7=
      (step 60 [11,14,10,7,16,10,15,X rows base 60 7] h.val).take 7 := by
    simpa only [forwardPrefix,q60] using out60
  have formula61 : X rows base 61 6=seventh61 (X rows base 60 7) h.val :=
    (take_value _ _ 7 6 (by decide) image60).trans
      (seventh61_image (X rows base 60 7) h.val)
  obtain ⟨i,icut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 7 (by decide) hw7 7 (by decide)
  have image61 : (Q rows base 62).take 7=
      (step 61 [7,6,8,14,8,7,X rows base 61 6] i.val).take 7 := by
    simpa only [forwardPrefix,q61] using out61
  have formula62 : X rows base 62 6=seventh62 (X rows base 61 6) i.val :=
    (take_value _ _ 7 6 (by decide) image61).trans
      (seventh62_image (X rows base 61 6) i.val)
  obtain ⟨j,jcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  have image62 : (Q rows base 63).take 7=
      (step 62 [15,12,17,8,17,15,X rows base 62 6] j.val).take 7 := by
    simpa only [forwardPrefix,q62] using out62
  have formula63 : X rows base 63 6=seventh63 (X rows base 62 6) j.val :=
    (take_value _ _ 7 6 (by decide) image62).trans
      (seventh63_image (X rows base 62 6) j.val)
  obtain ⟨k,kcut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  have image63 : (Q rows base 64).take 7=
      (step 63 [7,9,11,16,16,14,X rows base 63 6] k.val).take 7 := by
    simpa only [forwardPrefix,q63] using out63
  have cut53 : (X rows base 53 8+a.val)/10=0 :=
    (actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
      8 hw9 _ q53 a acut).symm.trans prior.cut53_eight
  have cut55 : (X rows base 55 8+c.val)/10=0 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      8 hw9 _ q55 c ccut).symm.trans prior.cut55_eight
  have cut57 : (X rows base 57 7+e.val)/10=0 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      7 hw8 _ q57 e ecut).symm.trans prior.cut57_seven
  have cut59 : (X rows base 59 7+g.val)/10=0 :=
    (actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      7 hw8 _ q59 g gcut).symm.trans prior.cut59_seven
  have cut61 : (X rows base 61 6+i.val)/10=1 :=
    (actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
      6 hw7 _ q61 i icut).symm.trans prior.cut61_six
  have cut63 : (X rows base 63 6+k.val)/10=1 :=
    (actual_cut width rows hc (base+63) (phase_lt base 63 hb (by decide))
      6 hw7 _ q63 k kcut).symm.trans prior.cut63_six
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,{
    prior := prior
    incoming52 := shared
    acut := acut
    q53 := q53
    image53 := image53
    bcut := bcut
    q54 := q54
    image54 := image54
    ccut := ccut
    q55 := q55
    image55 := image55
    dcut := dcut
    q56 := q56
    image56 := image56
    ecut := ecut
    q57 := q57
    image57 := image57
    fcut := fcut
    q58 := q58
    image58 := image58
    gcut := gcut
    q59 := q59
    image59 := image59
    hcut := hcut
    q60 := q60
    image60 := image60
    icut := icut
    q61 := q61
    image61 := image61
    jcut := jcut
    q62 := q62
    image62 := image62
    kcut := kcut
    q63 := q63
    image63 := image63
    formula54 := formula54
    formula55 := formula55
    formula56 := formula56
    formula57 := formula57
    formula58 := formula58
    formula59 := formula59
    formula60 := formula60
    formula61 := formula61
    formula62 := formula62
    formula63 := formula63
    cut53 := cut53
    cut55 := cut55
    cut57 := cut57
    cut59 := cut59
    cut61 := cut61
    cut63 := cut63
  }⟩

theorem profile_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d e f g h i j k : Fin 2)
    (p : ColumnProfile width rows base a b c d e f g h i j k)
    (hy : X rows base 53 8=9) : False := by
  have source : (9+a.val)/10=0 := by simpa only [hy] using p.cut53
  have target := p.cut55
  rw [p.formula55,p.formula54,hy] at target
  obtain ⟨azero,bzero,czero,first,second⟩ :=
    nine_ports a.val b.val c.val (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) source target
  have y54 : X rows base 54 8=9 := by
    have eq := p.formula54
    rw [hy] at eq
    exact eq.trans first
  have cut53 : H rows base 53 9=0 := p.acut.symm.trans azero
  have cut54 : H rows base 54 9=0 := p.bcut.symm.trans bzero
  have cut55 : H rows base 55 9=0 := p.ccut.symm.trans czero
  have facts53 := phase_facts base 53 hb (by decide)
  have facts54 := phase_facts base 54 hb (by decide)
  have edge54 : edgeB width (base+54) (Q rows base 54) (Q rows base 55)=true := by
    simpa only [facts54.2.1] using actual_edge width rows hc (base+54) facts54.1
  have edge53 : edgeB width (base+54-1) (Q rows base 53) (Q rows base 54)=true := by
    have time : base+54-1=base+53 := by omega
    rw [time]
    simpa only [facts53.2.1] using actual_edge width rows hc (base+53) facts53.1
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) facts53.1)
  have ports54 := edge_ports width (base+54) _ _ edge54
  have index53eight : 8<(Q rows base 53).length := by
    rw [ports53.1]; have wide := p.prior.width_ten; omega
  have index53seven : 7<(Q rows base 53).length := by omega
  have index54eight : 8<(Q rows base 54).length := by
    rw [ports54.1]; have wide := p.prior.width_ten; omega
  have index54seven : 7<(Q rows base 54).length := by omega
  have value53 : X rows base 53 7=10 :=
    take_value _ _ 8 7 (by decide) p.prior.q53
  have value54 : X rows base 54 7=0 :=
    take_value _ _ 8 7 (by decide) p.prior.q54
  have low53eight : L rows base 53 8=1 := by
    rw [lowCarryAt_succ _ _ 7 index53seven,value53]
    have bound := ports53.2.2.2.1 7
    omega
  have low53nine : L rows base 53 9=1 := by
    rw [lowCarryAt_succ _ _ 8 index53eight,hy,low53eight]
  have low54eight : L rows base 54 8=0 := by
    rw [lowCarryAt_succ _ _ 7 index54seven,value54]
    have bound := ports54.2.2.2.1 7
    omega
  have low54nine : L rows base 54 9=0 := by
    rw [lowCarryAt_succ _ _ 8 index54eight,y54,low54eight]
  have previous : highDigitAt (Q rows base 54) (scalarCarry (base+54)) 8=9 := by
    rw [highDigitAt_eq _ _ 8 index54eight,y54,cut54]
  have clock53 : clock (base+54-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance53 : advance (base+54-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock54 : clock (base+54)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance54 : advance (base+54)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have time : base+54-1=base+53 := by omega
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+54)
    (Q rows base 53) (Q rows base 54) (Q rows base 55)
    edge53 edge54 clock53 advance53 clock54 advance54 9 (by decide)
    (Nat.le_trans (by decide : 9≤10) p.prior.width_ten)
    (by simpa only [time] using low53nine)
    (by simpa only [time] using cut53)
    low54nine cut54 (by simpa only [facts54.2.1] using cut55) previous

theorem profile_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d e f g h i j k : Fin 2)
    (p : ColumnProfile width rows base a b c d e f g h i j k)
    (hy : X rows base 53 8=8) : False := by
  have first : X rows base 54 8=ninth54 8 a.val := by
    simpa only [hy] using p.formula54
  obtain ⟨_,_,_,_,fifteen⟩ := eight_ports a b c d e f g h
    (X rows base 54 8) (X rows base 55 8) (X rows base 56 8)
    (X rows base 57 7) (X rows base 58 7) (X rows base 59 7)
    (X rows base 60 7) (X rows base 61 6)
    first p.formula55 p.formula56 p.formula57 p.formula58 p.formula59
    p.formula60 p.formula61 p.cut55 p.cut57 p.cut59
  have value63 : X rows base 63 6=7+i.val := by
    rw [p.formula63,p.formula62,fifteen]
    exact fifteen_later i j
  have quotient := p.cut63
  rw [value63] at quotient
  have bi := Nat.le_of_lt_succ i.isLt
  have bk := Nat.le_of_lt_succ k.isLt
  omega

structure IncomingSevenProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal53SixFourTenNinthSource.ActualProfile width rows base
  ninth53 : X rows base 53 8=7
  ninth52 : X rows base 52 8=17
  tenth52 : X rows base 52 9=9
  cut52_nine : H rows base 52 9=0
  cut52_ten : H rows base 52 10=0
  cut53_nine : H rows base 53 9=1

theorem caps_phase53_six_four_ten_seven_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal53SixFourTenNinthSource.ActualProfile width rows base)
    (hy : X rows base 53 8=7) : IncomingSevenProfile width rows base := by
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have facts53 := phase_facts base 53 hb (by decide)
  have edge52 : edgeB width (base+52) (Q rows base 52) (Q rows base 53)=true := by
    simpa only [facts52.2.1] using actual_edge width rows hc (base+52) facts52.1
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index9 : 9<(Q rows base 52).length := by
    rw [ports52.1]; have wide := prior.width_ten; omega
  have index8 : 8<(Q rows base 52).length := by omega
  have image := prior.image_ninth.symm.trans hy
  rw [lowDigitAt_eq _ _ 9 index9,highDigitAt_eq _ _ 8 index8,
    lowCarryAt_succ _ _ 8 index8] at image
  change (X rows base 52 9+(X rows base 52 8+L rows base 52 8)/10)%10+
    (X rows base 52 8+H rows base 52 9)%10=7 at image
  obtain ⟨n17,m9,dzero,ezero⟩ :=
    seven_preimage (X rows base 52 8) (X rows base 52 9)
      (H rows base 52 9) (H rows base 52 10) (L rows base 52 8)
      prior.ninth52 (getD_bound _ 9 ports52.2.2.1)
      (ports52.2.2.2.2.1 9) (ports52.2.2.2.2.1 10)
      (ports52.2.2.2.1 8) prior.cut52nine image
  have low9 : L rows base 52 9=1 := by
    rw [lowCarryAt_succ _ _ 8 index8,n17]
    have bound := ports52.2.2.2.1 8
    omega
  have low10 : L rows base 52 10=1 := by
    rw [lowCarryAt_succ _ _ 9 index9,m9,low9]
  have previous : highDigitAt (Q rows base 52) (scalarCarry (base+52)) 9=9 := by
    rw [highDigitAt_eq _ _ 9 index9,m9,ezero]
  have edge51 : edgeB width (base+52-1) (Q rows base 51) (Q rows base 52)=true := by
    have time : base+52-1=base+51 := by omega
    rw [time]
    simpa only [facts51.2.1] using actual_edge width rows hc (base+51) facts51.1
  have clock51 : clock (base+52-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance51 : advance (base+52-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have cut53one : H rows base 53 9=1 := by
    have ports53 := edge_ports width (base+53) _ _
      (actual_edge width rows hc (base+53) facts53.1)
    have bound : H rows base 53 9≤1 := ports53.2.2.2.2.1 9
    by_cases zero : H rows base 53 9=0
    · exact False.elim (MovingColumnDualTrap.moving_no_dual_trap width (base+52)
        (Q rows base 51) (Q rows base 52) (Q rows base 53)
        edge51 edge52 clock51 advance51 clock52 advance52 10 (by decide)
        prior.width_ten low10 ezero
        (by simpa only [facts52.2.1] using zero) previous)
    · omega
  exact {
    prior := prior
    ninth53 := hy
    ninth52 := n17
    tenth52 := m9
    cut52_nine := dzero
    cut52_ten := ezero
    cut53_nine := cut53one }

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoJoint.OriginalProfile width rows base
  columns : ∃ (a b c d e f g h i j k : Fin 2),
    ColumnProfile width rows base a b c d e f g h i j k
  incoming : IncomingSevenProfile width rows base
  width_ten : 10≤width
  ninth53 : X rows base 53 8=7
  cut53_nine : H rows base 53 9=1
  ninth54 : X rows base 54 8=16
  ninth55 : X rows base 55 8=7
  cut55_nine : H rows base 55 9=1
  ninth56 : X rows base 56 8=16
  eighth57 : X rows base 57 7=7
  eighth58 : X rows base 58 7=14+H rows base 57 8
  eighth59 : X rows base 59 7=7+H rows base 57 8
  eighth60 : X rows base 60 7=14+2*H rows base 57 8+H rows base 59 8
  seventh61 : X rows base 61 6=11+2*H rows base 57 8+H rows base 59 8
  selected : Selection (H rows base 57 8) (H rows base 59 8)
    (H rows base 61 7) (H rows base 63 7)

theorem caps_phase56_six_sixteen_sixteen_two_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    OriginalProfile width rows base := by
  have initial := caps_phase56_six_sixteen_sixteen_two_seven_base_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,p⟩ :=
    caps_column_profile width rows hc base hb initial
  have lower := p.incoming52.lower53
  have upper : X rows base 53 8≤9 := by
    have bound := p.cut53
    omega
  have choices : X rows base 53 8=7 ∨ X rows base 53 8=8 ∨ X rows base 53 8=9 := by
    omega
  have seven : X rows base 53 8=7 := by
    rcases choices with h7 | h8 | h9
    · exact h7
    · exact False.elim (profile_eight_excluded width rows hc base hb a b c d e f g h i j k p h8)
    · exact False.elim (profile_nine_excluded width rows hc base hb a b c d e f g h i j k p h9)
  have incoming := caps_phase53_six_four_ten_seven_incoming
    width rows hc base hb p.incoming52 seven
  have aOne : a.val=1 := p.acut.trans incoming.cut53_nine
  have first : X rows base 54 8=ninth54 7 1 := by
    simpa only [seven,aOne] using p.formula54
  obtain ⟨q54,q55,q56,q57,q58,q59,q60,q61⟩ :=
    seven_rows b c d e f g h
      (X rows base 54 8) (X rows base 55 8) (X rows base 56 8)
      (X rows base 57 7) (X rows base 58 7) (X rows base 59 7)
      (X rows base 60 7) (X rows base 61 6)
      first p.formula55 p.formula56 p.formula57 p.formula58 p.formula59
      p.formula60 p.formula61
  obtain ⟨cOne,selected⟩ := seven_late_ports c e g i j k
    (X rows base 61 6) (X rows base 62 6) (X rows base 63 6)
    q61 p.formula62 p.formula63 p.cut61 p.cut63
  exact {
    prior := initial.prior
    columns := ⟨a,b,c,d,e,f,g,h,i,j,k,p⟩
    incoming := incoming
    width_ten := initial.width_ten
    ninth53 := seven
    cut53_nine := incoming.cut53_nine
    ninth54 := q54
    ninth55 := q55
    cut55_nine := p.ccut.symm.trans cOne
    ninth56 := by simpa only [cOne] using q56
    eighth57 := by simpa only [cOne] using q57
    eighth58 := by simpa only [cOne,p.ecut] using q58
    eighth59 := by simpa only [cOne,p.ecut] using q59
    eighth60 := by simpa only [cOne,p.ecut,p.gcut] using q60
    seventh61 := by simpa only [cOne,p.ecut,p.gcut] using q61
    selected := by simpa only [p.ecut,p.gcut,p.icut,p.kcut] using selected }

theorem caps_phase56_six_sixteen_sixteen_two_seven_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,7] ∧
    (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,16] ∧
    (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,7] ∧
    (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,16] ∧
    (Q rows base 57).take 8=[8,9,7,8,14,12,5,7] ∧
    H rows base 53 9=1 ∧ H rows base 55 9=1 := by
  have p := caps_phase56_six_sixteen_sixteen_two_seven_incoming_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,columns⟩ := p.columns
  exact ⟨by simpa only [p.ninth53] using columns.q53,
    by simpa only [p.ninth54] using columns.q54,
    by simpa only [p.ninth55] using columns.q55,
    by simpa only [p.ninth56] using columns.q56,
    by simpa only [p.eighth57] using columns.q57,
    p.cut53_nine,p.cut55_nine⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_seven_base_profile
#print axioms profile_nine_excluded
#print axioms profile_eight_excluded
#print axioms caps_phase53_six_four_ten_seven_incoming
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_incoming_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_rows

end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncoming
