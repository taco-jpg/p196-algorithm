import P196.W20ScalarT240.Terminal73ElevenEightFifth

/-! Fifth7 sixth refinement using the reverse-carry-aware incoming bound. -/
namespace W20ScalarT240.Terminal73ElevenSevenSixth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SevenSixthProfile (a h b v c w t : Nat) : Prop :=
  (a=11 ∧ h=1 ∧ b=3 ∧ v=0 ∧ c=9 ∧ w=1 ∧ t=0) ∨
  (a=12 ∧ h=0 ∧ b=4 ∧ v=0 ∧ c=10 ∧ t=1+w)

theorem fifth_seven_selection (a h b k c w t : Nat)
    (fp : Terminal73ElevenEightFifth.SharpProfile a h b k c w t)
    (seven : a=7) : h=1 ∧ b=15 ∧ c=14 ∧ w=1 ∧ t=10 := by
  unfold Terminal73ElevenEightFifth.SharpProfile at fp
  rcases fp with p4 | p5 | p60 | p61 | p7 | p80 | p81 <;> omega

theorem seven_sixth_arithmetic (a h b v j c w t : Nat)
    (hb : h≤1) (vb : v≤1) (jb : j≤1) (wb : w≤1)
    (upper : a+h≤12) (ea : (a+h)/10=1)
    (eb : b=a%10+(a+h)%10) (ev : v=(b+j)/10)
    (ec : c=(b+1)%10+(15+v)%10) (ew : (c+w)/10=1)
    (et : t=(c+1)%10+(c+w)%10) : SevenSixthProfile a h b v c w t := by
  have cases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
  unfold SevenSixthProfile
  rcases cases with a9 | a10 | a11 | a12
  · have h1 : h=1 := by omega
    have b9 : b=9 := by omega
    have cs : c≤6 := by omega
    omega
  · have bh : b=h := by omega
    have v0 : v=0 := by omega
    have ce : c=6+h := by omega
    omega
  · have bh : b=2+h := by omega
    have v0 : v=0 := by omega
    have ce : c=8+h := by omega
    have h1 : h=1 := by omega
    have w1 : w=1 := by omega
    exact Or.inl ⟨a11,h1,by omega,v0,by omega,w1,by omega⟩
  · have h0 : h=0 := by omega
    have b4 : b=4 := by omega
    have v0 : v=0 := by omega
    have c10 : c=10 := by omega
    exact Or.inr ⟨a12,h0,b4,v0,c10,by omega⟩

private theorem seven_forward (l : Nat) (hl : l≤1) : (7+l)/10=0 := by omega
private theorem large_forward (n l : Nat) (hn : n=14 ∨ n=15) (hl : l≤1) :
    (n+l)/10=1 := by omega

theorem run_seven_sixth_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (seven : A.getD 4 0=7)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (upper : A.getD 5 0+(s 6).hiA≤12) :
    SevenSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (C.getD 5 0) (s 6).hiC (D.getD 5 0) ∧ D.getD 5 0≤2 := by
  have sel := fifth_seven_selection _ _ _ _ _ _ _ fp seven
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (by omega)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (by omega)
  rcases col4 with ⟨bd4,bd5,_a4,_b4,_c4,_d4,
    la4,_ha4,_ab4,lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    _la5,ha5,ab5,_lb5,hb5,bc5,_lc5,hc5,cd5,_ld5,_hd5,_prev6⟩
  have lowA5 : (s 5).loA=0 := by
    rw [seven] at la4
    exact la4.trans (seven_forward (s 4).loA bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (large_forward (B.getD 4 0) (s 4).loB (Or.inr sel.2.1) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (large_forward (C.getD 4 0) (s 4).loC (Or.inl sel.2.2.1) bd4.2.2.2.2.1)
  have ea : (A.getD 5 0+(s 6).hiA)/10=1 := ha5.symm.trans sel.1
  have eb : B.getD 5 0=A.getD 5 0%10+(A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(15+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,sel.2.1] using bc5
  have ew : (C.getD 5 0+(s 6).hiC)/10=1 := hc5.symm.trans sel.2.2.2.1
  have et : D.getD 5 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5] using cd5
  have out := seven_sixth_arithmetic (A.getD 5 0) (s 6).hiA (B.getD 5 0)
    (s 5).hiB (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0)
    bd6.2.1 bd5.2.2.2.1 bd6.2.2.2.1 bd6.2.2.2.2.2.1 upper ea eb hb5 ec ew et
  have boundD : D.getD 5 0≤2 := by
    have wb := bd6.2.2.2.2.2.1
    unfold SevenSixthProfile at out
    rcases out with p11 | p12 <;> omega
  exact ⟨out,boundD⟩

#print axioms fifth_seven_selection
#print axioms seven_sixth_arithmetic
#print axioms run_seven_sixth_profile
end W20ScalarT240.Terminal73ElevenSevenSixth
