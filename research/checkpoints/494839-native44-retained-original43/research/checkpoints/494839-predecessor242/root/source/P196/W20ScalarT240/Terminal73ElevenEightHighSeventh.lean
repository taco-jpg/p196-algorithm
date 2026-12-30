import P196.W20ScalarT240.Terminal73ElevenEightHighSixth

/-! The selected fifth8/sixth10 branch and late D seventh18 select one same-word seventh tuple. -/
namespace W20ScalarT240.Terminal73ElevenEightHighSeventh
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem eighteen_column_arithmetic (c w : Nat) (wb : w≤1)
    (hc : 0=(c+w)/10)
    (et : 18=(c+1)%10+(c+w)%10) : c=8 ∧ w=1 := by
  have upper : c+w≤9 := by omega
  have c8 : c≤8 := by
    by_cases c9 : c=9
    · have w0 : w=0 := by omega
      omega
    · omega
  omega

theorem high_seventh_arithmetic (a h b v j c w : Nat)
    (hb : h≤1) (bb : b≤18) (vb : v≤1) (jb : j≤1) (wb : w≤1)
    (upper : a+h≤17) (ea : 1=(a+h)/10)
    (eb : b=(a+1)%10+(a+h)%10) (ev : v=(b+j)/10)
    (ec : c=b%10+1+v) (hc : 0=(c+w)/10)
    (et : 18=(c+1)%10+(c+w)%10) :
    a=13 ∧ h=0 ∧ b=7 ∧ v=0 ∧ c=8 ∧ w=1 := by
  have cw := eighteen_column_arithmetic c w wb hc et
  have vc : v=0 ∨ v=1 := by omega
  have bcases : (b=7 ∧ v=0) ∨ (b=16 ∧ v=1) := by
    rcases vc with v0 | v1
    · have b7 : b=7 := by omega
      exact Or.inl ⟨b7,v0⟩
    · have b16 : b=16 := by omega
      exact Or.inr ⟨b16,v1⟩
  have aLow : 9≤a := by omega
  have aNot9 : a≠9 := by
    intro a9
    have h1 : h=1 := by omega
    have b0 : b=0 := by omega
    rcases bcases with p7 | p16 <;> omega
  have aTen : 10≤a := by omega
  have linear : b+20=a+a+1+h := by omega
  rcases bcases with p7 | p16
  · have h0 : h=0 := by omega
    have a13 : a=13 := by omega
    exact ⟨a13,h0,p7.1,p7.2,cw.1,cw.2⟩
  · omega

private theorem ten_forward (l : Nat) (hl : l≤1) : (10+l)/10=1 := by omega
private theorem one_forward (l : Nat) (hl : l≤1) : (1+l)/10=0 := by omega
private theorem sixteen_forward (l : Nat) (hl : l≤1) : (16+l)/10=1 := by omega
private theorem one_mod (h : Nat) (hh : h≤1) : (1+h)%10=1+h := by omega

theorem run_eight_high_seventh_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 7≤width)
    (eight : A.getD 4 0=8) (high : (s 5).hiA=1)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (selected : A.getD 5 0=10 ∧ (s 6).hiA=1 ∧ B.getD 5 0=1 ∧
      C.getD 5 0=9 ∧ (s 6).hiC=0)
    (upper : A.getD 6 0+(s 7).hiA≤17) (late : D.getD 6 0=18) :
    A.getD 6 0=13 ∧ (s 7).hiA=0 ∧ B.getD 6 0=7 ∧ (s 6).hiB=0 ∧
      C.getD 6 0=8 ∧ (s 7).hiC=1 := by
  have fifth := Terminal73ElevenEightHighSixth.fifth_eight_high_selection
    _ _ _ _ _ _ _ fp eight high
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
  rcases col4 with ⟨bd4,_bd5,_a4,_b4,_c4,_d4,
    _la4,_ha4,_ab4,_lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,_prev5⟩
  rcases col5 with ⟨bd5,bd6,_a5,_b5,_c5,_d5,
    la5,_ha5,_ab5,lb5,_hb5,_bc5,lc5,_hc5,_cd5,_ld5,_hd5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c6,_d6,
    _la6,ha6,ab6,_lb6,hb6,bc6,_lc6,hc6,cd6,_ld6,_hd6,_prev7⟩
  have lowA6 : (s 6).loA=1 := by
    rw [selected.1] at la5
    exact la5.trans (ten_forward (s 5).loA bd5.1)
  have lowB6 : (s 6).loB=0 := by
    rw [selected.2.2.1] at lb5
    exact lb5.trans (one_forward (s 5).loB bd5.2.2.1)
  have lowC5 : (s 5).loC=1 := by
    rw [fifth.2.1] at lc4
    exact lc4.trans (sixteen_forward (s 4).loC bd4.2.2.2.2.1)
  have lowC6 : (s 6).loC=1 := by
    rw [selected.2.2.2.1,lowC5] at lc5
    exact lc5
  have previous6 : (s 6).prevB=1+(s 6).hiB := by
    rw [selected.2.2.1] at prev6
    exact prev6.trans (one_mod (s 6).hiB bd6.2.2.2.1)
  have eA : 1=(A.getD 6 0+(s 7).hiA)/10 := by
    simpa only [selected.2.1] using ha6
  have eB : B.getD 6 0=(A.getD 6 0+1)%10+(A.getD 6 0+(s 7).hiA)%10 := by
    simpa only [lowA6] using ab6
  have eC : C.getD 6 0=B.getD 6 0%10+1+(s 6).hiB := by
    simpa only [lowB6,previous6,Nat.add_zero,Nat.add_assoc] using bc6
  have eH : 0=(C.getD 6 0+(s 7).hiC)/10 := by
    simpa only [selected.2.2.2.2] using hc6
  have eT : 18=(C.getD 6 0+1)%10+(C.getD 6 0+(s 7).hiC)%10 := by
    simpa only [lowC6,late] using cd6
  exact high_seventh_arithmetic (A.getD 6 0) (s 7).hiA (B.getD 6 0) (s 6).hiB
    (s 7).hiB (C.getD 6 0) (s 7).hiC bd7.2.1 b6b bd6.2.2.2.1
    bd7.2.2.2.1 bd7.2.2.2.2.2.1 upper eA eB hb6 eC eH eT

#print axioms eighteen_column_arithmetic
#print axioms high_seventh_arithmetic
#print axioms run_eight_high_seventh_profile
end W20ScalarT240.Terminal73ElevenEightHighSeventh
