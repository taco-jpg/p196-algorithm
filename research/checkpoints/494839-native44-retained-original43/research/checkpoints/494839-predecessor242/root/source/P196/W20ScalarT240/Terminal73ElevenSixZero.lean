import P196.W20ScalarT240.Terminal73ElevenSixSixth

/-! Exact same-word fifth6 branches above the phase76 prefix120440. -/
namespace W20ScalarT240.Terminal73ElevenSixZero
open Terminal73WholeSuffix Terminal73ElevenSixSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ZeroSixthProfile (a h b v c w : Nat) : Prop :=
  ((a=3 ∧ h=0 ∧ b=6 ∧ v=0) ∨ (a=7 ∧ h=1 ∧ b=15 ∧ v=1)) ∧ c=9 ∧ w=1

theorem zero_sixth_arithmetic (a h b v j c w : Nat)
    (hb : h≤1) (bb : b≤18) (vb : v≤1) (jb : j≤1) (cb : c≤18) (wb : w≤1)
    (upper : a+h≤9) (eb : b=a%10+(a+h)%10) (ev : v=(b+j)/10)
    (ec : c=(b+1)%10+(12+v)%10) (ew : 1=(c+w)/10)
    (ed : 0=(c+1)%10+(c+w)%10) : ZeroSixthProfile a h b v c w := by
  have residue : (c+1)%10=0 := by omega
  have c9 : c=9 := by omega
  have w1 : w=1 := by omega
  have linear : b=a+a+h := by omega
  have vc : v=0 ∨ v=1 := by omega
  have cases : (a=3 ∧ h=0 ∧ b=6 ∧ v=0) ∨ (a=7 ∧ h=1 ∧ b=15 ∧ v=1) := by
    rcases vc with v0 | v1
    · have b6 : b=6 := by omega
      exact Or.inl ⟨by omega,by omega,b6,v0⟩
    · have b15 : b=15 := by omega
      exact Or.inr ⟨by omega,by omega,b15,v1⟩
  exact ⟨cases,c9,w1⟩

private theorem six_forward (l : Nat) (hl : l≤1) : (6+l)/10=0 := by omega
private theorem large_forward (n l : Nat) (hn : n=11 ∨ n=12) (hl : l≤1) :
    (n+l)/10=1 := by omega
private theorem zero_div_bound (n : Nat) (h : n/10=0) : n≤9 := by omega

theorem run_six_zero_sixth_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (six : A.getD 4 0=6)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (dFour : D.getD 4 0=4) (dZero : D.getD 5 0=0) :
    ZeroSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (C.getD 5 0) (s 6).hiC := by
  have sel := fifth_six_selection _ _ _ _ _ _ _ fp six
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (by omega)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (by omega)
  rcases col4 with ⟨bd4,bd5,_a4,_b4,_c4,_d4,
    la4,_ha4,_ab4,lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,b5b,c5b,_d5,
    _la5,ha5,ab5,_lb5,hb5,bc5,_lc5,hc5,cd5,_ld5,_hd5,_prev6⟩
  have lowA5 : (s 5).loA=0 := by
    rw [six] at la4
    exact la4.trans (six_forward (s 4).loA bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (large_forward (B.getD 4 0) (s 4).loB (Or.inr sel.2.1) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (large_forward (C.getD 4 0) (s 4).loC (Or.inl sel.2.2.1) bd4.2.2.2.2.1)
  have upper : A.getD 5 0+(s 6).hiA≤9 :=
    zero_div_bound _ (ha5.symm.trans sel.1)
  have eb : B.getD 5 0=A.getD 5 0%10+(A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(12+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,sel.2.1] using bc5
  have cutOne : (s 5).hiC=1 := by
    have h := sel.2.2.2
    omega
  have ew : 1=(C.getD 5 0+(s 6).hiC)/10 := by
    simpa only [cutOne] using hc5
  have ed : 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5,dZero] using cd5
  exact zero_sixth_arithmetic (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
    (s 6).hiB (C.getD 5 0) (s 6).hiC bd6.2.1 b5b bd5.2.2.2.1
    bd6.2.2.2.1 c5b bd6.2.2.2.2.2.1 upper eb hb5 ec ew ed

#print axioms zero_sixth_arithmetic
#print axioms run_six_zero_sixth_profile
end W20ScalarT240.Terminal73ElevenSixZero
