import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointActual
import P196.W20ScalarT240.Terminal53SixFourTenNinthSourceActual
import P196.W20ScalarT240.Terminal61EightSixteenFifteenSixthActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoOneNinthForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196TwoOneNinthCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
elab "p196TwoOneNinthExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightSixteenFifteenSixthActual
    `W20ScalarT240.Terminal61EightSixteenFifteenSixth.actual_extend)

private abbrev actual_edge := p196SixFourTenEdge
private abbrev getD_bound := p196SixFourTenBound
private abbrev take_value := p196SixFourTenTakeValue
private abbrev actual_forward := p196TwoOneNinthForward
private abbrev actual_cut := p196TwoOneNinthCut
private abbrev actual_extend := p196TwoOneNinthExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z v : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoJoint.OriginalProfile width rows base
  incoming : Terminal53SixFourTenNinthSource.ActualProfile width rows base
  source_one : (rows.getD (base+61) []).getD 5 0=1
  width_ten : 10≤width
  zval : z.val=(rows.getD (base+53) []).getD 8 0
  vval : v.val=(rows.getD (base+55) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 9
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9
  ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8
  fcut : f.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 8
  gcut : g.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8
  hcut : h.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 8
  cut55eight : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=1
  cut59seven : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=0
  cut60seven : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1
  q53 : (rows.getD (base+53) []).take 9=[12,10,5,6,7,6,4,10,z.val]
  q54 : (rows.getD (base+54) []).take 9=row54 z a
  q55 : (rows.getD (base+55) []).take 9=row55 z a b
  literal55 : (rows.getD (base+55) []).take 9=[7,6,3,5,8,8,2,10,v.val]
  q56 : (rows.getD (base+56) []).take 9=row56 v c
  q57 : (rows.getD (base+57) []).take 8=row57 v c d
  q58 : (rows.getD (base+58) []).take 8=row58 v c d e
  q59 : (rows.getD (base+59) []).take 8=row59 v c d e f
  q60 : (rows.getD (base+60) []).take 8=row60 v c d e f g
  q61 : (rows.getD (base+61) []).take 7=row61 v c d e f g h
  early : Early z a b c
  late : Late v c d e f g h
  selected53 : z.val=8 ∨ z.val=9
  selected55 : (v.val=9 ∧ c.val=1) ∨ (v.val=10 ∧ c.val=0)
  seventh61 : (rows.getD (base+61) []).getD 6 0∈[0,4,5,6,7,8,9]

theorem caps_phase56_six_sixteen_sixteen_two_one_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    ∃ (z v : Fin 19) (a b c d e f g h : Fin 2),
      ActualProfile width rows base z v a b c d e f g h := by
  have prior := Terminal56SixSixteenSixteenTwoJoint.caps_phase56_six_sixteen_sixteen_two_joint_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  have source := prior.prior.prior.incoming
  have hw9 : 9≤width := source.width_nine
  obtain ⟨r0,t0,l0,m0,n0,s0,a0,b0,c0,d0,e0,f0,oldLate⟩ := prior.prior.prior.late
  have picked : Terminal56SixSixteenSixteenTwoSixth.TailPorts
      a0.val c0.val e0.val f0.val 1 := by
    simpa only [hOne] using oldLate.selected
  have oldCuts : a0.val=1 ∧ c0.val=0 ∧ e0.val=0 ∧ f0.val=1 := by
    rcases picked with ⟨hc0,hleft | hright⟩
    · have ebit := e0.isLt
      omega
    · exact ⟨hright.1,hc0,hright.2.1,hright.2.2.1⟩
  have cut55eight : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=1 :=
    oldLate.prior.acut.symm.trans oldCuts.1
  have cut59seven : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=0 :=
    oldLate.prior.ecut.symm.trans oldCuts.2.2.1
  have cut60seven : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1 :=
    oldLate.fcut.symm.trans oldCuts.2.2.2
  obtain ⟨z,zval,q53⟩ := actual_extend width rows hc (base+53) (by omega) 8 hw9
    [12,10,5,6,7,6,4,10] source.q53
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 9 (by decide) hw9 9 (by decide)
  have q54 : (rows.getD (base+54) []).take 9=row54 z a := by
    change (rows.getD (base+54) []).take 9=
      (step 53 ((rows.getD (base+53) []).take 9) a.val).take 9 at out53
    rw [q53] at out53
    exact out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 9 (by decide) hw9 9 (by decide)
  have q55 : (rows.getD (base+55) []).take 9=row55 z a b := by
    change (rows.getD (base+55) []).take 9=
      (step 54 ((rows.getD (base+54) []).take 9) b.val).take 9 at out54
    rw [q54] at out54
    exact out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  have gate53 : (z.val+a.val)/10=0 := by
    have h := actual_cut width rows hc (base+53) (by omega) 8 hw9 _ q53 a acut
    rw [source.cut53_eight] at h
    exact h.symm
  have gate55 : ((row55 z a b).getD 8 0+c.val)/10=1 := by
    have h := actual_cut width rows hc (base+55) (by omega) 8 hw9 _ q55 c ccut
    rw [cut55eight] at h
    exact h.symm
  have early := early_profile z a b c gate53 gate55
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  let v : Fin 19 := ⟨(rows.getD (base+55) []).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports55.2.2.1)⟩
  have vval : v.val=(rows.getD (base+55) []).getD 8 0 := rfl
  have vModel : v.val=(row55 z a b).getD 8 0 :=
    take_value _ _ 9 8 (by decide) q55
  have literal55 : (rows.getD (base+55) []).take 9=[7,6,3,5,8,8,2,10,v.val] := by
    rw [q55]
    simpa only [vModel] using early.2.1
  have vCases : v.val=9 ∨ v.val=10 := by
    have h := early.2.2.2
    rw [←vModel] at h
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  have q56 : (rows.getD (base+56) []).take 9=row56 v c := by
    change (rows.getD (base+56) []).take 9=
      (step 55 ((rows.getD (base+55) []).take 9) c.val).take 9 at out55
    rw [literal55] at out55
    exact out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) (by omega) 8 (by decide)
  have q57 : (rows.getD (base+57) []).take 8=row57 v c d := by
    change (rows.getD (base+57) []).take 8=
      (step 56 ((rows.getD (base+56) []).take 9) d.val).take 8 at out56
    rw [q56] at out56
    exact out56
  obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 8 (by decide) (by omega) 8 (by decide)
  have q58 : (rows.getD (base+58) []).take 8=row58 v c d e := by
    change (rows.getD (base+58) []).take 8=
      (step 57 ((rows.getD (base+57) []).take 8) e.val).take 8 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨f,fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 8 (by decide) (by omega) 8 (by decide)
  have q59 : (rows.getD (base+59) []).take 8=row59 v c d e f := by
    change (rows.getD (base+59) []).take 8=
      (step 58 ((rows.getD (base+58) []).take 8) f.val).take 8 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨g,gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 8 (by decide) (by omega) 8 (by decide)
  have q60 : (rows.getD (base+60) []).take 8=row60 v c d e f g := by
    change (rows.getD (base+60) []).take 8=
      (step 59 ((rows.getD (base+59) []).take 8) g.val).take 8 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨h,hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) (by omega) 7 (by decide)
  have q61 : (rows.getD (base+61) []).take 7=row61 v c d e f g h := by
    change (rows.getD (base+61) []).take 7=
      (step 60 ((rows.getD (base+60) []).take 8) h.val).take 7 at out60
    rw [q60] at out60
    exact out60
  have gate59 : ((row59 v c d e f).getD 7 0+g.val)/10=0 := by
    have h := actual_cut width rows hc (base+59) (by omega) 7 (by omega) _ q59 g gcut
    rw [cut59seven] at h
    exact h.symm
  have gate60 : ((row60 v c d e f g).getD 7 0+h.val)/10=1 := by
    have hh := actual_cut width rows hc (base+60) (by omega) 7 (by omega) _ q60 h hcut
    rw [cut60seven] at hh
    exact hh.symm
  have gate : LateGate v c d e f g h :=
    ⟨by simpa only [vModel] using gate55,gate59,gate60⟩
  have late := late_profile v c d e f g h vCases gate
  have hw10 : 10≤width := by
    by_cases hw10 : 10≤width
    · exact hw10
    · have hwEq : width=9 := by omega
      have tail55 : (rows.getD (base+55) []).getD 8 0=scalar (base+55) := by
        simpa only [hwEq,tailDigit] using
          caps_scalar_tail width rows hc (base+55) (by omega)
      have ending : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9=
          scalarCarry (base+55) := by
        simpa only [ports55.1,hwEq] using
          highCarryAt_length (rows.getD (base+55) []) (scalarCarry (base+55))
      exact False.elim (physical_nine base v.val c.val hb late.1
        (vval.trans tail55) (ccut.trans ending))
  have incoming := Terminal53SixFourTenNinthSource.caps_phase53_six_four_ten_ninth_source_profile
    width rows hc base hb hw10 source.incoming source.q53
  have zLower : 7≤z.val := by simpa only [zval] using incoming.lower53
  have chosen := source_ninth_values z.val early.2.2.1 zLower
  have seventh61 : (rows.getD (base+61) []).getD 6 0∈[0,4,5,6,7,8,9] := by
    rw [take_value _ _ 7 6 (by decide) q61]
    exact late.2.2.2.2.2.2.2
  exact ⟨z,v,a,b,c,d,e,f,g,h,{
    prior := prior
    incoming := incoming
    source_one := hOne
    width_ten := hw10
    zval := zval
    vval := vval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    cut55eight := cut55eight
    cut59seven := cut59seven
    cut60seven := cut60seven
    q53 := q53
    q54 := q54
    q55 := q55
    literal55 := literal55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    early := early
    late := late
    selected53 := chosen
    selected55 := late.1
    seventh61 := seventh61 }⟩

theorem caps_phase56_six_sixteen_sixteen_two_one_ninth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    10≤width ∧
    ((rows.getD (base+53) []).getD 8 0=8 ∨ (rows.getD (base+53) []).getD 8 0=9) ∧
    (rows.getD (base+61) []).getD 6 0∈[0,4,5,6,7,8,9] := by
  obtain ⟨z,v,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_sixteen_two_one_ninth_profile
      width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact ⟨p.width_ten,by simpa only [p.zval] using p.selected53,p.seventh61⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_one_ninth_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_ninth_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinth
