import P196.W20ScalarT240.Terminal73ElevenEightFifth
import P196.W20ScalarT240.Terminal73WholeSuffixDefs

/-! Sixth alternatives after fourth8/fifth5; late exclusion is supplied separately. -/
namespace W20ScalarT240.Terminal73ElevenFiveSixth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def FiveSixthProfile (a h b v j c w t : Nat) : Prop :=
  (a=9 ∧ h=1 ∧ b=9 ∧ v=0 ∧ j=0 ∧ c=1 ∧ w=0 ∧ t=3) ∨
  (a=10 ∧ h=1 ∧ b=1 ∧ v=0 ∧ c=3 ∧ t=7+w)

theorem fifth_five_selection (a h b k c w t : Nat)
    (fp : Terminal73ElevenEightFifth.SharpProfile a h b k c w t)
    (five : a=5) : h=1 ∧ b=11 ∧ c=10 ∧ w=0 ∧ t=1 := by
  unfold Terminal73ElevenEightFifth.SharpProfile at fp
  rcases fp with p4 | p5 | p60 | p61 | p7 | p80 | p81 <;> omega

theorem five_sixth_arithmetic (a h b v j c w t : Nat)
    (ha : a=9 ∨ a=10) (hb : h≤1) (vb : v≤1) (jb : j≤1) (wb : w≤1)
    (ea : (a+h)/10=1) (eb : b=a%10+(a+h)%10)
    (ev : v=(b+j)/10) (ec : c=(b+1)%10+(11+v)%10)
    (et : t=(c+1)%10+(c+w)%10)
    (late : t≠4 ∧ t≠5 ∧ t≠6) :
    FiveSixthProfile a h b v j c w t := by
  unfold FiveSixthProfile
  rcases ha with a9 | a10
  · have h1 : h=1 := by omega
    have b9 : b=9 := by omega
    have vj : v=j := by omega
    have cb : c=1+v := by omega
    have eqt : t=3+2*v+w := by omega
    have v0 : v=0 := by omega
    have w0 : w=0 := by omega
    exact Or.inl ⟨a9,h1,b9,v0,by omega,by omega,w0,by omega⟩
  · have bh : b=h := by omega
    have v0 : v=0 := by omega
    have cb : c=2+h := by omega
    have eqt : t=5+2*h+w := by omega
    have h1 : h=1 := by omega
    exact Or.inr ⟨a10,h1,by omega,v0,by omega,by omega⟩

private theorem five_forward (l : Nat) (hl : l≤1) : (5+l)/10=0 := by omega
private theorem ten_eleven_forward (n l : Nat) (hn : n=10 ∨ n=11) (hl : l≤1) :
    (n+l)/10=1 := by omega
private theorem high_small (a h : Nat) (hb : h≤1)
    (ha : (a+h)/10=1) (upper : a≤10) : a=9 ∨ a=10 := by omega

theorem run_five_sixth_profile
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (five : A.getD 4 0=5)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (upper : A.getD 5 0≤10)
    (late : D.getD 5 0≠4 ∧ D.getD 5 0≠5 ∧ D.getD 5 0≠6) :
    FiveSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0) := by
  have selected := fifth_five_selection (A.getD 4 0) (s 5).hiA
    (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0) fp five
  have b11 := selected.2.1
  have c10 := selected.2.2.1
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rcases col4 with ⟨bd4,bd5,_a4,_b4,_c4,_d4,
    la4,_ha4,_ab4,lb4,_hb4,_bc4,lc4,_hc4,_cd4,_ld4,_hd4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    _la5,ha5,ab5,_lb5,hb5,bc5,_lc5,_hc5,cd5,_ld5,_hd5,_prev6⟩
  have lowA5 : (s 5).loA=0 := by
    rw [five] at la4
    exact la4.trans (five_forward (s 4).loA bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (ten_eleven_forward (B.getD 4 0) (s 4).loB (Or.inr b11) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (ten_eleven_forward (C.getD 4 0) (s 4).loC (Or.inl c10) bd4.2.2.2.2.1)
  have ea : (A.getD 5 0+(s 6).hiA)/10=1 := ha5.symm.trans selected.1
  have eb : B.getD 5 0=A.getD 5 0%10+(A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(11+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,b11] using bc5
  have et : D.getD 5 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5] using cd5
  exact five_sixth_arithmetic (A.getD 5 0) (s 6).hiA
    (B.getD 5 0) (s 5).hiB (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0)
    (high_small (A.getD 5 0) (s 6).hiA bd6.2.1 ea upper)
    bd6.2.1 bd5.2.2.2.1 bd6.2.2.2.1 bd6.2.2.2.2.2.1 ea eb hb5 ec et late

#print axioms fifth_five_selection
#print axioms five_sixth_arithmetic
#print axioms run_five_sixth_profile
end W20ScalarT240.Terminal73ElevenFiveSixth
