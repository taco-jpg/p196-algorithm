import P196.W20ScalarT240.Terminal73ElevenSixZero

/-! The exact seventh-column profiles above the same D76 prefix120440. -/
namespace W20ScalarT240.Terminal73ElevenSixZeroSeventh
open Terminal73WholeSuffix Terminal73ElevenSixZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ZeroSeventhProfile (a6 a h b v c w t : Nat) : Prop :=
  c=14 ∧ w=0 ∧ t=9 ∧
  ((a6=3 ∧ a=4 ∧ h=0 ∧ b=8 ∧ v=0) ∨
   (a6=3 ∧ a=8 ∧ h=1 ∧ b=17 ∧ v=1) ∨
   (a6=7 ∧ a=14 ∧ h=0 ∧ b=8 ∧ v=0))

theorem zero_next_output_arithmetic (c w t : Nat)
    (cb : c≤16) (wb : w≤1)
    (hc : 1=(c+w)/10)
    (et : t=(c+1)%10+(c+w)%10) (late : t=9 ∨ t=18) :
    c=14 ∧ w=0 ∧ t=9 := by
  have cLow : 9≤c := by omega
  have cNot9 : c≠9 := by
    intro h
    have w1 : w=1 := by omega
    omega
  have cTen : 10≤c := by omega
  have linear : t+19=c+c+w := by omega
  rcases late with h9 | h18
  · exact ⟨by omega,by omega,h9⟩
  · omega

theorem zero_three_arithmetic (a h b v j : Nat)
    (hb : h≤1) (bb : b≤18) (vb : v≤1) (jb : j≤1)
    (upper : a+h≤9) (eb : b=a%10+(a+h)%10)
    (ev : v=(b+j)/10) (ec : 14=b%10+6+v) :
    (a=4 ∧ h=0 ∧ b=8 ∧ v=0) ∨ (a=8 ∧ h=1 ∧ b=17 ∧ v=1) := by
  have linear : b=a+a+h := by omega
  have vc : v=0 ∨ v=1 := by omega
  rcases vc with v0 | v1
  · have b8 : b=8 := by omega
    exact Or.inl ⟨by omega,by omega,b8,v0⟩
  · have b17 : b=17 := by omega
    exact Or.inr ⟨by omega,by omega,b17,v1⟩

theorem zero_seven_arithmetic (a h b v j : Nat)
    (hb : h≤1) (bb : b≤18) (vb : v≤1) (jb : j≤1)
    (upper : a≤16) (ea : 1=(a+h)/10)
    (eb : b=a%10+(a+h)%10)
    (ev : v=(b+j)/10) (ec : 14=(b+1)%10+5+v) :
    a=14 ∧ h=0 ∧ b=8 ∧ v=0 := by
  have vc : v=0 ∨ v=1 := by omega
  have bcases : (b=8 ∧ v=0) ∨ (b=17 ∧ v=1) := by
    rcases vc with v0 | v1
    · exact Or.inl ⟨by omega,v0⟩
    · exact Or.inr ⟨by omega,v1⟩
  have aLow : 9≤a := by omega
  have aNot9 : a≠9 := by
    intro a9
    have h1 : h=1 := by omega
    have b9 : b=9 := by omega
    rcases bcases with p8 | p17 <;> omega
  have aTen : 10≤a := by omega
  have linear : b+20=a+a+h := by omega
  rcases bcases with p8 | p17
  · exact ⟨by omega,by omega,p8.1,p8.2⟩
  · omega

private theorem small_forward (n l : Nat) (hn : n=3 ∨ n=7) (hl : l≤1) :
    (n+l)/10=0 := by omega
private theorem eleven_forward (l : Nat) (hl : l≤1) : (11+l)/10=1 := by omega
private theorem six_forward (l : Nat) (hl : l≤1) : (6+l)/10=0 := by omega
private theorem fifteen_forward (l : Nat) (hl : l≤1) : (15+l)/10=1 := by omega
private theorem six_mod (v : Nat) (hv : v≤1) : (6+v)%10=6+v := by omega
private theorem fifteen_mod (v : Nat) (hv : v≤1) : (15+v)%10=5+v := by omega

theorem run_six_zero_seventh_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 7≤width)
    (six : A.getD 4 0=6)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (dFour : D.getD 4 0=4) (dZero : D.getD 5 0=0)
    (incomingUpper : A.getD 5 0=7 → A.getD 6 0≤16)
    (late : D.getD 6 0=9 ∨ D.getD 6 0=18) :
    ZeroSeventhProfile (A.getD 5 0) (A.getD 6 0) (s 7).hiA
      (B.getD 6 0) (s 6).hiB (C.getD 6 0) (s 7).hiC (D.getD 6 0) := by
  have sel := run_six_zero_sixth_profile base width A B C D s hr (by omega) six fp dFour dZero
  have fifth := Terminal73ElevenSixSixth.fifth_six_selection _ _ _ _ _ _ _ fp six
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) := columns 4 (by omega)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) := columns 5 (by omega)
  have col6 : Column (s 6) (s 7)
      (A.getD 6 0) (B.getD 6 0) (C.getD 6 0) (D.getD 6 0) := columns 6 (by omega)
  rcases col4 with ⟨bd4,_bd5,_a4,_b4,_c4,_d4,
    _la4,_ha4,_ab4,_lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,_prev5⟩
  rcases col5 with ⟨bd5,bd6,_a5,_b5,_c5,_d5,
    la5,_ha5,_ab5,lb5,_hb5,_bc5,lc5,_hc5,_cd5,_ld5,_hd5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c6,_d6,
    _la6,ha6,ab6,_lb6,hb6,bc6,_lc6,hc6,cd6,_ld6,_hd6,_prev7⟩
  have lowA6 : (s 6).loA=0 := by
    have ac : A.getD 5 0=3 ∨ A.getD 5 0=7 := by
      rcases sel.1 with lo | hi
      · exact Or.inl lo.1
      · exact Or.inr hi.1
    exact la5.trans (small_forward _ _ ac bd5.1)
  have lowC5 : (s 5).loC=1 := by
    rw [fifth.2.2.1] at lc4
    exact lc4.trans (eleven_forward _ bd4.2.2.2.2.1)
  have lowC6 : (s 6).loC=1 := by
    rw [sel.2.1,lowC5] at lc5
    exact lc5
  have eB : B.getD 6 0=A.getD 6 0%10+(A.getD 6 0+(s 7).hiA)%10 := by
    simpa only [lowA6,Nat.add_zero] using ab6
  have eH : 1=(C.getD 6 0+(s 7).hiC)/10 := by
    simpa only [sel.2.2] using hc6
  have eT : D.getD 6 0=(C.getD 6 0+1)%10+(C.getD 6 0+(s 7).hiC)%10 := by
    simpa only [lowC6] using cd6
  rcases sel.1 with low | high
  · have lowB6 : (s 6).loB=0 := by
      rw [low.2.2.1] at lb5
      exact lb5.trans (six_forward _ bd5.2.2.1)
    have previous : (s 6).prevB=6+(s 6).hiB := by
      rw [low.2.2.1] at prev6
      exact prev6.trans (six_mod _ bd6.2.2.2.1)
    have eC : C.getD 6 0=B.getD 6 0%10+6+(s 6).hiB := by
      simpa only [lowB6,previous,Nat.add_zero,Nat.add_assoc] using bc6
    have cb : C.getD 6 0≤16 := by have vb := bd6.2.2.2.1; omega
    have cw := zero_next_output_arithmetic _ _ _ cb bd7.2.2.2.2.2.1 eH eT late
    have upper : A.getD 6 0+(s 7).hiA≤9 := by
      have h0 := low.2.1
      omega
    have ec : 14=B.getD 6 0%10+6+(s 6).hiB := by simpa only [cw.1] using eC
    have ah := zero_three_arithmetic _ _ _ _ _ bd7.2.1 b6b
      bd6.2.2.2.1 bd7.2.2.2.1 upper eB hb6 ec
    refine ⟨cw.1,cw.2.1,cw.2.2,?_⟩
    rcases ah with p4 | p8
    · exact Or.inl ⟨low.1,p4⟩
    · exact Or.inr (Or.inl ⟨low.1,p8⟩)
  · have lowB6 : (s 6).loB=1 := by
      rw [high.2.2.1] at lb5
      exact lb5.trans (fifteen_forward _ bd5.2.2.1)
    have previous : (s 6).prevB=5+(s 6).hiB := by
      rw [high.2.2.1] at prev6
      exact prev6.trans (fifteen_mod _ bd6.2.2.2.1)
    have eC : C.getD 6 0=(B.getD 6 0+1)%10+5+(s 6).hiB := by
      simpa only [lowB6,previous,Nat.add_assoc] using bc6
    have cb : C.getD 6 0≤16 := by have vb := bd6.2.2.2.1; omega
    have cw := zero_next_output_arithmetic _ _ _ cb bd7.2.2.2.2.2.1 eH eT late
    have ea : 1=(A.getD 6 0+(s 7).hiA)/10 := by simpa only [high.2.1] using ha6
    have ec : 14=(B.getD 6 0+1)%10+5+(s 6).hiB := by simpa only [cw.1] using eC
    have ah := zero_seven_arithmetic _ _ _ _ _ bd7.2.1 b6b
      bd6.2.2.2.1 bd7.2.2.2.1 (incomingUpper high.1) ea eB hb6 ec
    exact ⟨cw.1,cw.2.1,cw.2.2,Or.inr (Or.inr ⟨high.1,ah⟩)⟩

#print axioms zero_next_output_arithmetic
#print axioms zero_three_arithmetic
#print axioms zero_seven_arithmetic
#print axioms run_six_zero_seventh_profile
end W20ScalarT240.Terminal73ElevenSixZeroSeventh
