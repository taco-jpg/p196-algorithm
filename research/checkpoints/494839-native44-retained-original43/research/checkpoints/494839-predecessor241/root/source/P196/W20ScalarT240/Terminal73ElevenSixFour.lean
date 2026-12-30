import P196.W20ScalarT240.Terminal73ElevenSixSixth

/-! Fifth6/sixth4 contradicts the incoming seventh upper bound on the SAME word. -/
namespace W20ScalarT240.Terminal73ElevenSixFour
open Terminal73WholeSuffix Terminal73ElevenSixSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem six_four_selection (h b v j c k w d t : Nat)
    (hb : h≤1) (jb : j≤1) (wb : w≤1)
    (eb : b=4+(4+h)%10) (ev : v=(b+j)/10)
    (ec : c=(b+1)%10+(12+v)%10) (ek : k=(c+w)/10)
    (ed : d=3+k) (et : t=(c+1)%10+(c+w)%10)
    (late3 : d=3 → t=8 ∨ t=9 ∨ t=17 ∨ t=18)
    (late4 : d=4 → t=0 ∨ t=1 ∨ t=10) :
    h=1 ∧ b=9 ∧ j=1 ∧ c=3 ∧ w=1 := by
  have hc : h=0 ∨ h=1 := by omega
  rcases hc with h0 | h1
  · have b8 : b=8 := by omega
    have v0 : v=0 := by omega
    have c11 : c=11 := by omega
    have k1 : k=1 := by omega
    have d4 : d=4 := by omega
    have tt : t=3+w := by omega
    have late := late4 d4
    omega
  · have b9 : b=9 := by omega
    have jc : j=0 ∨ j=1 := by omega
    rcases jc with j0 | j1
    · have v0 : v=0 := by omega
      have c2 : c=2 := by omega
      have k0 : k=0 := by omega
      have d3 : d=3 := by omega
      have tt : t=5+w := by omega
      have late := late3 d3
      omega
    · have v1 : v=1 := by omega
      have c3 : c=3 := by omega
      have k0 : k=0 := by omega
      have d3 : d=3 := by omega
      have tt : t=7+w := by omega
      have late := late3 d3
      exact ⟨h1,b9,j1,c3,by omega⟩

theorem six_four_seventh_arithmetic (a h b j c w : Nat)
    (ab : a≤13) (hb : h≤1) (jb : j≤1) (wb : w≤1)
    (ea : 1=(a+h)/10) (eb : b=a%10+(a+h)%10)
    (ej : 1=(b+j)/10) (ec : c=(b+1)%10)
    (ew : 1=(c+w)/10) : False := by
  have ac : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  rcases ac with a9 | a10 | a11 | a12 | a13
  · have h1 : h=1 := by omega
    have b9 : b=9 := by omega
    have c0 : c=0 := by omega
    omega
  · have bh : b=h := by omega
    omega
  · have bh : b=2+h := by omega
    omega
  · have bh : b=4+h := by omega
    omega
  · have bh : b=6+h := by omega
    omega

private theorem small_forward (n l : Nat) (hn : n≤6) (hl : l≤1) :
    (n+l)/10=0 := by omega
private theorem large_forward (n l : Nat) (hn : n=11 ∨ n=12) (hl : l≤1) :
    (n+l)/10=1 := by omega

theorem run_six_four_false
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 7≤width)
    (six : A.getD 4 0=6) (nextFour : A.getD 5 0=4)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (late3 : D.getD 4 0=3 →
      D.getD 5 0=8 ∨ D.getD 5 0=9 ∨ D.getD 5 0=17 ∨ D.getD 5 0=18)
    (late4 : D.getD 4 0=4 → D.getD 5 0=0 ∨ D.getD 5 0=1 ∨ D.getD 5 0=10)
    (upper : A.getD 6 0≤13) : False := by
  have sel := fifth_six_selection _ _ _ _ _ _ _ fp six
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (by omega)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (by omega)
  have col6 : Column (s 6) (s 7)
      (A.getD 6 0) (B.getD 6 0) (C.getD 6 0) (D.getD 6 0) :=
    columns 6 (by omega)
  rcases col4 with ⟨bd4,bd5,_a4,_b4,_c4,_d4,
    la4,_ha4,_ab4,lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    la5,_ha5,ab5,lb5,hb5,bc5,_lc5,hc5,cd5,_ld5,_hd5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,_b6,_c6,_d6,
    _la6,ha6,ab6,_lb6,hb6,bc6,_lc6,hc6,_cd6,_ld6,_hd6,_prev7⟩
  have lowA5 : (s 5).loA=0 :=
    la4.trans (small_forward (A.getD 4 0) (s 4).loA (by omega) bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (large_forward (B.getD 4 0) (s 4).loB (Or.inr sel.2.1) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (large_forward (C.getD 4 0) (s 4).loC (Or.inl sel.2.2.1) bd4.2.2.2.2.1)
  have eb : B.getD 5 0=4+(4+(s 6).hiA)%10 := by
    simpa only [lowA5,nextFour,Nat.add_zero,Nat.reduceMod] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(12+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,sel.2.1] using bc5
  have et : D.getD 5 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5] using cd5
  have chosen := six_four_selection (s 6).hiA (B.getD 5 0) (s 5).hiB
    (s 6).hiB (C.getD 5 0) (s 5).hiC (s 6).hiC (D.getD 4 0) (D.getD 5 0)
    bd6.2.1 bd6.2.2.2.1 bd6.2.2.2.2.2.1 eb hb5 ec hc5 sel.2.2.2 et late3 late4
  have lowA6 : (s 6).loA=0 :=
    la5.trans (small_forward (A.getD 5 0) (s 5).loA (by omega) bd5.1)
  have lowB6 : (s 6).loB=1 := by
    have b9 := chosen.2.1
    omega
  have previous6 : (s 6).prevB=0 := by
    have b9 := chosen.2.1
    have j1 := chosen.2.2.1
    omega
  have eA : 1=(A.getD 6 0+(s 7).hiA)/10 := by
    simpa only [chosen.1] using ha6
  have eB : B.getD 6 0=A.getD 6 0%10+(A.getD 6 0+(s 7).hiA)%10 := by
    simpa only [lowA6,Nat.add_zero] using ab6
  have eJ : 1=(B.getD 6 0+(s 7).hiB)/10 := by
    simpa only [chosen.2.2.1] using hb6
  have eC : C.getD 6 0=(B.getD 6 0+1)%10 := by
    simpa only [lowB6,previous6,Nat.add_zero] using bc6
  have eW : 1=(C.getD 6 0+(s 7).hiC)/10 := by
    simpa only [chosen.2.2.2.2] using hc6
  exact six_four_seventh_arithmetic (A.getD 6 0) (s 7).hiA (B.getD 6 0)
    (s 7).hiB (C.getD 6 0) (s 7).hiC upper bd7.2.1 bd7.2.2.2.1
    bd7.2.2.2.2.2.1 eA eB eJ eC eW

#print axioms six_four_selection
#print axioms six_four_seventh_arithmetic
#print axioms run_six_four_false
end W20ScalarT240.Terminal73ElevenSixFour
