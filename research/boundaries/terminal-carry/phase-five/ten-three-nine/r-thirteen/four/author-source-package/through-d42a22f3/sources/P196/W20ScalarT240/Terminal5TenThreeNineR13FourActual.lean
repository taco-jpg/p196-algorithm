import P196.W20ScalarT240.Terminal5TenThreeNineR13FourAlgebra
import P196.W20ScalarT240.Terminal5TenThreeNineIncomingActual

namespace W20ScalarT240.Terminal5TenThreeNineR13Four
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal5TenThreeNineIncoming.Q
abbrev H := Terminal5TenThreeNineIncoming.H
private abbrev image_value := p196FiveThirteenImageValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

/-- The R13/x3=4 arm is impossible on the same retained history.
The five fresh cuts occur at depths7,6,6,6,6. -/
theorem profile_r13_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true) (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (r p z0 y1 : Nat)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A0 A1 : Fin 2) (n0 w1 : Nat) (K0 L1 : Fin 2)
    (z2 x3 y4 u5 : Nat) (I2 I3 I4 I5 : Fin 2)
    (B6 C7 D8 E9 F10 : Fin 2) (t6 t7 t8 t9 t10 t11 : Nat)
    (Af Bf Cf Df Ef Ff : Fin 2) (x5 u6 v7 w8 y9 z10 t11f : Nat)
    (old : Terminal5TenThreeNineFifth.ReturnFifthHistory width rows base r p z0 y1
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5 B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11
    Af Bf Cf Df Ef Ff x5 u6 v7 w8 y9 z10 t11f)
    (thirteen : r=13) (four : x3=4) : False := by
  have seed := old.prior.prior.seed
  have fwd := old.prior.prior.forward
  have chosen : p=4 ∧ z0=10 ∧ y1=2 ∧ (n0=1 ∨ n0=5 ∨ n0=9) := by
    rcases old.prior.prior.selected with first | second
    · rcases first with ⟨_r,p4,z10,y2,_a0,_a1,ns⟩
      exact ⟨p4,z10,y2,ns⟩
    · have other : r=14 := second.1
      omega
  obtain ⟨p4,z10,y2,ns⟩ := chosen
  have zbound : z2≤13 := by
    rcases old.prior.prior.phase2 with first | second
    · exact first.2.1
    · have other : p=13 := second.1
      omega
  have im2four : 4=Terminal2FifteenFifth.x3 4 z2 I2.val := by
    simpa only [four,p4] using fwd.image2
  have zzero := phase2_four_zero z2 I2.val zbound
    (Nat.le_of_lt_succ I2.isLt) im2four
  have im0 : w1=Terminal69FiveSeventhReturnSixth.firstFifth 10 n0 K0.val := by
    simpa only [z10] using seed.image0
  have im1 : 0=Terminal69FiveSeventhReturnSixth.secondFifth w1 L1.val := by
    simpa only [zzero] using fwd.image1
  obtain ⟨n9,kzero,wzero,lzero⟩ := zero_seed n0 K0.val w1 L1.val ns
    (Nat.le_of_lt_succ K0.isLt) (Nat.le_of_lt_succ L1.isLt) im0 im1
  have cuts : I3.val=0 ∧ I4.val=0 := by
    rcases old.incoming with first | second | third
    · exact ⟨first.2.1,first.2.2.1⟩
    · have other : x3=8 := second.1
      omega
    · have other : x3=9 := third.1
      omega
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) seed.width_nine
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hnext := nextBase_allowed base hb
  have q0old : (Q rows (nextBase base) 0).take 6=[17,3,6,1,10,9] := by
    simpa only [z10,n9] using seed.q0
  have q1old : (Q rows (nextBase base) 1).take 5=[11,9,7,2,0] := by
    simpa only [y2,wzero] using seed.q1
  have q2old : (Q rows (nextBase base) 2).take 5=[3,9,15,4,0] := by
    simpa only [p4,zzero] using fwd.q2
  have q3old : (Q rows (nextBase base) 3).take 5=[9,13,5,10,4] := by
    simpa only [four] using fwd.q3
  let s0 := (Q rows (nextBase base) 0).getD 6 0
  let s1 := (Q rows (nextBase base) 1).getD 5 0
  let s2 := (Q rows (nextBase base) 2).getD 5 0
  let s3 := (Q rows (nextBase base) 3).getD 5 0
  let s4 := (Q rows (nextBase base) 4).getD 5 0
  have ext0 := actual_extend width rows hc (nextBase base) hnext 0 6
    (by decide) hw7 [17,3,6,1,10,9] q0old
  have q0 : (Q rows (nextBase base) 0).take 7=[17,3,6,1,10,9,s0] := ext0.1
  have ext1 := actual_extend width rows hc (nextBase base) hnext 1 5
    (by decide) hw6 [11,9,7,2,0] q1old
  have q1 : (Q rows (nextBase base) 1).take 6=[11,9,7,2,0,s1] := ext1.1
  have ext2 := actual_extend width rows hc (nextBase base) hnext 2 5
    (by decide) hw6 [3,9,15,4,0] q2old
  have q2 : (Q rows (nextBase base) 2).take 6=[3,9,15,4,0,s2] := ext2.1
  have ext3 := actual_extend width rows hc (nextBase base) hnext 3 5
    (by decide) hw6 [9,13,5,10,4] q3old
  have q3 : (Q rows (nextBase base) 3).take 6=[9,13,5,10,4,s3] := ext3.1
  obtain ⟨J0,J0cut,out0⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hnext 0 (by decide) 7 (by decide) hw7 6 (by decide)
  change J0.val=H rows (nextBase base) 0 7 at J0cut
  change (Q rows (nextBase base) 1).take 6=
    (step 0 ((Q rows (nextBase base) 0).take 7) J0.val).take 6 at out0
  obtain ⟨J1,J1cut,out1⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hnext 1 (by decide) 6 (by decide) hw6 6 (by decide)
  change J1.val=H rows (nextBase base) 1 6 at J1cut
  change (Q rows (nextBase base) 2).take 6=
    (step 1 ((Q rows (nextBase base) 1).take 6) J1.val).take 6 at out1
  obtain ⟨J2,J2cut,out2⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hnext 2 (by decide) 6 (by decide) hw6 6 (by decide)
  change J2.val=H rows (nextBase base) 2 6 at J2cut
  change (Q rows (nextBase base) 3).take 6=
    (step 2 ((Q rows (nextBase base) 2).take 6) J2.val).take 6 at out2
  obtain ⟨J3,J3cut,out3⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hnext 3 (by decide) 6 (by decide) hw6 6 (by decide)
  change J3.val=H rows (nextBase base) 3 6 at J3cut
  change (Q rows (nextBase base) 4).take 6=
    (step 3 ((Q rows (nextBase base) 3).take 6) J3.val).take 6 at out3
  obtain ⟨J4,J4cut,_out4⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hnext 4 (by decide) 6 (by decide) hw6 5 (by decide)
  change J4.val=H rows (nextBase base) 4 6 at J4cut
  have rec0 := actual_link width rows hc (nextBase base) hnext 0 6 (by decide) hw7
  change H rows (nextBase base) 0 6=(s0+H rows (nextBase base) 0 7)/10 at rec0
  rw [←J0cut] at rec0
  have link0 : K0.val=(s0+J0.val)/10 := seed.K0cut.trans rec0
  have rec1 := actual_link width rows hc (nextBase base) hnext 1 5 (by decide) hw6
  change H rows (nextBase base) 1 5=(s1+H rows (nextBase base) 1 6)/10 at rec1
  rw [←J1cut] at rec1
  have link1 : L1.val=(s1+J1.val)/10 := seed.L1cut.trans rec1
  have rec3 := actual_link width rows hc (nextBase base) hnext 3 5 (by decide) hw6
  change H rows (nextBase base) 3 5=(s3+H rows (nextBase base) 3 6)/10 at rec3
  rw [←J3cut] at rec3
  have link3 : I3.val=(s3+J3.val)/10 := fwd.I3cut.trans rec3
  have rec4 := actual_link width rows hc (nextBase base) hnext 4 5 (by decide) hw6
  change H rows (nextBase base) 4 5=(s4+H rows (nextBase base) 4 6)/10 at rec4
  rw [←J4cut] at rec4
  have link4 : I4.val=(s4+J4.val)/10 := fwd.I4cut.trans rec4
  have image0 : s1=seventh0_to_sixth1 s0 J0.val := by
    have out := out0
    rw [q0] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image0_sixth s0 J0.val)
  have image1 : s2=normal_zero s1 J1.val := by
    have out := out1
    rw [q1] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image1_sixth s1 J1.val)
  have image2 : s3=source_zero s2 J2.val := by
    have out := out2
    rw [q2] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image2_sixth s2 J2.val)
  have image3 : s4=normal_zero s3 J3.val := by
    have out := out3
    rw [q3] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image3_sixth s3 J3.val)
  exact r13_four_impossible s0 J0.val s1 J1.val s2 J2.val s3 J3.val s4 J4.val
    (Nat.le_of_lt_succ J2.isLt) image0 image1 image2 image3
    (link0.symm.trans kzero) (link1.symm.trans lzero)
    (link3.symm.trans cuts.1) (link4.symm.trans cuts.2)

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_return_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (five : (Q rows base 69).getD 6 0=5)
    (thirteen : (Q rows base 69).getD 7 0=13) :
    (Q rows (nextBase base) 3).getD 4 0=8 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,full⟩ :=
    Terminal5TenThreeNineIncoming.caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_incoming_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,Af,Bf,Cf,Df,Ef,Ff,x5,u6,v7,w8,y9,z10,t11f,col⟩ := full.columns five
  have image : x3=(Q rows (nextBase base) 3).getD 4 0 :=
    col.prior.prior.prior.forward.xvalue
  rcases col.selected with first | second
  · exact False.elim (profile_r13_four_excluded
      width rows hc base hb ((Q rows base 69).getD 7 0) p2 z0 y1
      b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5
      B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11
      Af Bf Cf Df Ef Ff x5 u6 v7 w8 y9 z10 t11f col.prior thirteen first.1)
  · exact image.symm.trans second.1

#print axioms profile_r13_four_excluded
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_return_eight
end W20ScalarT240.Terminal5TenThreeNineR13Four
