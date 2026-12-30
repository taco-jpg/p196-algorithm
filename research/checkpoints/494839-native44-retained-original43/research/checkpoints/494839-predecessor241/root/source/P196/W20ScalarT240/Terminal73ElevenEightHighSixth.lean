import P196.W20ScalarT240.Terminal73ElevenEightFifth

/-! Fifth8 high carry1 selects the phase76 sixth set for the same outgoing Run. -/
namespace W20ScalarT240.Terminal73ElevenEightHighSixth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def HighSixthProfile (a h b v c w t : Nat) : Prop :=
  (a=9 ∧ h=1 ∧ b=9 ∧
    ((v=0 ∧ c=7 ∧ t=15+w) ∨ (v=1 ∧ c=8 ∧ t=17+w))) ∨
  (a=10 ∧ h=0 ∧ b=0 ∧ v=0 ∧ c=8 ∧ t=17+w) ∨
  (a=10 ∧ h=1 ∧ b=1 ∧ v=0 ∧ c=9 ∧ w=0 ∧ t=9)

theorem fifth_eight_high_selection (a h b k c w t : Nat)
    (fp : Terminal73ElevenEightFifth.SharpProfile a h b k c w t)
    (eight : a=8) (high : h=1) :
    b=17 ∧ c=16 ∧ w=0 ∧ t=13 := by
  unfold Terminal73ElevenEightFifth.SharpProfile at fp
  rcases fp with p4 | p5 | p60 | p61 | p7 | p80 | p81 <;> omega

theorem high_sixth_arithmetic (a h b v j c w t : Nat)
    (hb : h≤1) (vb : v≤1) (jb : j≤1) (wb : w≤1)
    (upper : a+h≤13) (ea : (a+h)/10=1)
    (eb : b=a%10+(a+h)%10) (ev : v=(b+j)/10)
    (ec : c=(b+1)%10+(17+v)%10) (ew : (c+w)/10=0)
    (et : t=(c+1)%10+(c+w)%10) : HighSixthProfile a h b v c w t := by
  have acases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  unfold HighSixthProfile
  rcases acases with a9 | a10 | a11 | a12 | a13
  · have h1 : h=1 := by omega
    have b9 : b=9 := by omega
    have vc : v=0 ∨ v=1 := by omega
    rcases vc with v0 | v1
    · have c7 : c=7 := by omega
      exact Or.inl ⟨a9,h1,b9,Or.inl ⟨v0,c7,by omega⟩⟩
    · have c8 : c=8 := by omega
      exact Or.inl ⟨a9,h1,b9,Or.inr ⟨v1,c8,by omega⟩⟩
  · have bh : b=h := by omega
    have v0 : v=0 := by omega
    have ce : c=8+h := by omega
    have hc : h=0 ∨ h=1 := by omega
    rcases hc with h0 | h1
    · have c8 : c=8 := by omega
      exact Or.inr (Or.inl ⟨a10,h0,by omega,v0,c8,by omega⟩)
    · have c9 : c=9 := by omega
      have w0 : w=0 := by omega
      exact Or.inr (Or.inr ⟨a10,h1,by omega,v0,c9,w0,by omega⟩)
  · have bh : b=2+h := by omega
    have v0 : v=0 := by omega
    have ce : c=10+h := by omega
    omega
  · have bh : b=4+h := by omega
    have v0 : v=0 := by omega
    have ce : c=12+h := by omega
    omega
  · have h0 : h=0 := by omega
    have b6 : b=6 := by omega
    have v0 : v=0 := by omega
    have c14 : c=14 := by omega
    omega

private theorem eight_forward (l : Nat) (hl : l≤1) : (8+l)/10=0 := by omega
private theorem large_forward (n l : Nat) (hn : n=16 ∨ n=17) (hl : l≤1) :
    (n+l)/10=1 := by omega

theorem run_eight_high_sixth_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (eight : A.getD 4 0=8) (high : (s 5).hiA=1)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (upper : A.getD 5 0+(s 6).hiA≤13) :
    HighSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (C.getD 5 0) (s 6).hiC (D.getD 5 0) ∧
      (D.getD 5 0=9 ∨ D.getD 5 0=15 ∨ D.getD 5 0=16 ∨
        D.getD 5 0=17 ∨ D.getD 5 0=18) := by
  have sel := fifth_eight_high_selection _ _ _ _ _ _ _ fp eight high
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
    rw [eight] at la4
    exact la4.trans (eight_forward (s 4).loA bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (large_forward (B.getD 4 0) (s 4).loB (Or.inr sel.1) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (large_forward (C.getD 4 0) (s 4).loC (Or.inl sel.2.1) bd4.2.2.2.2.1)
  have ea : (A.getD 5 0+(s 6).hiA)/10=1 := ha5.symm.trans high
  have eb : B.getD 5 0=A.getD 5 0%10+(A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(17+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,sel.1] using bc5
  have ew : (C.getD 5 0+(s 6).hiC)/10=0 := hc5.symm.trans sel.2.2.1
  have et : D.getD 5 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5] using cd5
  have out := high_sixth_arithmetic (A.getD 5 0) (s 6).hiA (B.getD 5 0)
    (s 5).hiB (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0)
    bd6.2.1 bd5.2.2.2.1 bd6.2.2.2.1 bd6.2.2.2.2.2.1 upper ea eb hb5 ec ew et
  have cover : D.getD 5 0=9 ∨ D.getD 5 0=15 ∨ D.getD 5 0=16 ∨
      D.getD 5 0=17 ∨ D.getD 5 0=18 := by
    have wb := bd6.2.2.2.2.2.1
    unfold HighSixthProfile at out
    rcases out with p9 | p100 | p101
    · rcases p9.2.2.2 with v0 | v1 <;> omega
    · omega
    · omega
  exact ⟨out,cover⟩

theorem high_sixth_nine_selection (a h b v c w t : Nat)
    (fp : HighSixthProfile a h b v c w t) (nine : t=9) :
    a=10 ∧ h=1 ∧ b=1 ∧ v=0 ∧ c=9 ∧ w=0 := by
  unfold HighSixthProfile at fp
  rcases fp with p9 | p100 | p101
  · rcases p9.2.2.2 with v0 | v1 <;> omega
  · omega
  · exact ⟨p101.1,p101.2.1,p101.2.2.1,p101.2.2.2.1,
      p101.2.2.2.2.1,p101.2.2.2.2.2.1⟩

#print axioms fifth_eight_high_selection
#print axioms high_sixth_arithmetic
#print axioms run_eight_high_sixth_profile
#print axioms high_sixth_nine_selection
end W20ScalarT240.Terminal73ElevenEightHighSixth
