import P196.W20ScalarT240.Terminal73ElevenFiveSixth

/-! Outgoing seventh tuple on the surviving fifth5/sixth9 branch. -/
namespace W20ScalarT240.Terminal73ElevenFiveNine
open Terminal73WholeSuffix Terminal73ElevenFiveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem nine_seventh_arithmetic (a h b j c w : Nat)
    (ab : a≤18) (hb : h≤1) (jb : j≤1) (wb : w≤1)
    (ha : 1=(a+h)/10) (eb : b=a%10+(a+h)%10)
    (hj : 0=(b+j)/10) (ec : c=(b+1)%10+9)
    (hw : 0=(c+w)/10) :
    (a=9 ∨ a=14) ∧ h=1 ∧ b=9 ∧ j=0 ∧ c=9 ∧ w=0 := by
  have bb : b≤9 := by omega
  have c9 : c=9 := by omega
  have w0 : w=0 := by omega
  have b9 : b=9 := by omega
  have j0 : j=0 := by omega
  have split : a=9 ∨ 10≤a := by omega
  rcases split with a9 | alo
  · have h1 : h=1 := by omega
    exact ⟨Or.inl a9,h1,b9,j0,c9,w0⟩
  · have qa : a/10=1 := by omega
    have qh : (a+h)/10=1 := ha.symm
    have h1 : h=1 := by omega
    have a14 : a=14 := by omega
    exact ⟨Or.inr a14,h1,b9,j0,c9,w0⟩

private theorem nine_selection (a h b v j c w t : Nat)
    (fp : FiveSixthProfile a h b v j c w t) (nine : a=9) :
    h=1 ∧ b=9 ∧ j=0 ∧ c=1 ∧ w=0 := by
  unfold FiveSixthProfile at fp
  rcases fp with p9 | p10 <;> omega

theorem run_five_nine_seventh
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 7≤width)
    (five : A.getD 4 0=5) (b5 : B.getD 4 0=11)
    (nine : A.getD 5 0=9)
    (fp : FiveSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0)) :
    (A.getD 6 0=9 ∨ A.getD 6 0=14) ∧ (s 7).hiA=1 ∧
    B.getD 6 0=9 ∧ (s 7).hiB=0 ∧ C.getD 6 0=9 ∧
    (s 7).hiC=0 ∧ D.getD 6 0=18 := by
  have sel := nine_selection _ _ _ _ _ _ _ _ fp nine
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
    la4,_ha4,_ab4,lb4,_hb4,_bc4,_lc4,_hc4,_cd4,_ld4,_hd4,_prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    la5,_ha5,_ab5,lb5,_hb5,_bc5,lc5,_hc5,_cd5,_ld5,_hd5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,a6b,_b6,_c6,_d6,
    _la6,ha6,ab6,_lb6,hb6,bc6,_lc6,hc6,cd6,_ld6,_hd6,_prev7⟩
  have lowA5 : (s 5).loA=0 := by
    have bb := bd4.1
    rw [five] at la4
    omega
  have lowB5 : (s 5).loB=1 := by
    have bb := bd4.2.2.1
    rw [b5] at lb4
    omega
  have lowA6 : (s 6).loA=0 := by
    rw [nine,lowA5] at la5
    exact la5
  have lowB6 : (s 6).loB=1 := by
    rw [sel.2.1,lowB5] at lb5
    exact lb5
  have lowC6 : (s 6).loC=0 := by
    have bb := bd5.2.2.2.2.1
    rw [sel.2.2.2.1] at lc5
    omega
  have previous : (s 6).prevB=9 := by
    rw [sel.2.1,sel.2.2.1] at prev6
    exact prev6
  have highA : 1=(A.getD 6 0+(s 7).hiA)/10 := by
    simpa only [sel.1] using ha6
  have emitB : B.getD 6 0=A.getD 6 0%10+(A.getD 6 0+(s 7).hiA)%10 := by
    simpa only [lowA6,Nat.add_zero] using ab6
  have highB : 0=(B.getD 6 0+(s 7).hiB)/10 := by
    simpa only [sel.2.2.1] using hb6
  have emitC : C.getD 6 0=(B.getD 6 0+1)%10+9 := by
    simpa only [lowB6,previous] using bc6
  have highC : 0=(C.getD 6 0+(s 7).hiC)/10 := by
    simpa only [sel.2.2.2.2] using hc6
  have p := nine_seventh_arithmetic (A.getD 6 0) (s 7).hiA (B.getD 6 0)
    (s 7).hiB (C.getD 6 0) (s 7).hiC a6b bd7.2.1
    bd7.2.2.2.1 bd7.2.2.2.2.2.1 highA emitB highB emitC highC
  refine ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,?_⟩
  rw [p.2.2.2.2.1,lowC6,p.2.2.2.2.2] at cd6
  exact cd6

#print axioms nine_seventh_arithmetic
#print axioms run_five_nine_seventh
end W20ScalarT240.Terminal73ElevenFiveNine
