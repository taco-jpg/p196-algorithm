import P196.W20ScalarT240.Terminal73ElevenEightFifth

/-! Sixth-coordinate pruning after the correlated fourth8/fifth6 profile. -/
namespace W20ScalarT240.Terminal73ElevenSixSixth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SixthValues (a : Nat) : Prop :=
  a=0 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=7 ∨ a=8

theorem fifth_six_selection (a h b k c w t : Nat)
    (fp : Terminal73ElevenEightFifth.SharpProfile a h b k c w t)
    (six : a=6) : h=0 ∧ b=12 ∧ c=11 ∧ t=3+w := by
  unfold Terminal73ElevenEightFifth.SharpProfile at fp
  rcases fp with p4 | p5 | p60 | p61 | p7 | p80 | p81 <;> omega

theorem forbidden_sixth_arithmetic (a h b v j c k w d t : Nat)
    (bad : a=1 ∨ a=6 ∨ a=9) (hb : h≤1) (jb : j≤1) (wb : w≤1)
    (upper : a+h≤9) (eb : b=a%10+(a+h)%10) (ev : v=(b+j)/10)
    (ec : c=(b+1)%10+(12+v)%10) (ek : k=(c+w)/10)
    (ed : d=3+k) (et : t=(c+1)%10+(c+w)%10)
    (late3 : d=3 → t=8 ∨ t=9 ∨ t=17 ∨ t=18)
    (late4 : d=4 → t=0 ∨ t=1 ∨ t=10) : False := by
  rcases bad with a1 | a6 | a9
  · have be : b=2+h := by omega
    have v0 : v=0 := by omega
    have ce : c=5+h := by omega
    have k0 : k=0 := by omega
    have d3 : d=3 := by omega
    have te : t=11+2*h+w := by omega
    have late := late3 d3
    omega
  · have be : b=12+h := by omega
    have v1 : v=1 := by omega
    have ce : c=6+h := by omega
    have k0 : k=0 := by omega
    have d3 : d=3 := by omega
    have te : t=13+2*h+w := by omega
    have late := late3 d3
    omega
  · have h0 : h=0 := by omega
    have b18 : b=18 := by omega
    have v1 : v=1 := by omega
    have c12 : c=12 := by omega
    have k1 : k=1 := by omega
    have d4 : d=4 := by omega
    have te : t=5+w := by omega
    have late := late4 d4
    omega

private theorem cover_of_excluded (a : Nat) (hb : a≤9)
    (h1 : a≠1) (h6 : a≠6) (h9 : a≠9) : SixthValues a := by
  unfold SixthValues
  omega

private theorem six_forward (l : Nat) (hl : l≤1) : (6+l)/10=0 := by omega
private theorem eleven_twelve_forward (n l : Nat) (hn : n=11 ∨ n=12) (hl : l≤1) :
    (n+l)/10=1 := by omega
private theorem div_zero_upper (n : Nat) (h : n/10=0) : n≤9 := by omega
private theorem part_upper (a h : Nat) (b : a+h≤9) : a≤9 := by omega

theorem run_six_sixth_cover
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (six : A.getD 4 0=6)
    (fp : Terminal73ElevenEightFifth.SharpProfile
      (A.getD 4 0) (s 5).hiA (B.getD 4 0) (s 4).hiB
      (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (late3 : D.getD 4 0=3 →
      D.getD 5 0=8 ∨ D.getD 5 0=9 ∨ D.getD 5 0=17 ∨ D.getD 5 0=18)
    (late4 : D.getD 4 0=4 → D.getD 5 0=0 ∨ D.getD 5 0=1 ∨ D.getD 5 0=10) :
    SixthValues (A.getD 5 0) := by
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
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    _la5,ha5,ab5,_lb5,hb5,bc5,_lc5,hc5,cd5,_ld5,_hd5,_prev6⟩
  have lowA5 : (s 5).loA=0 := by
    rw [six] at la4
    exact la4.trans (six_forward (s 4).loA bd4.1)
  have lowB5 : (s 5).loB=1 :=
    lb4.trans (eleven_twelve_forward (B.getD 4 0) (s 4).loB (Or.inr sel.2.1) bd4.2.2.1)
  have lowC5 : (s 5).loC=1 :=
    lc4.trans (eleven_twelve_forward (C.getD 4 0) (s 4).loC (Or.inl sel.2.2.1) bd4.2.2.2.2.1)
  have ea : (A.getD 5 0+(s 6).hiA)/10=0 := ha5.symm.trans sel.1
  have upper : A.getD 5 0+(s 6).hiA≤9 := div_zero_upper _ ea
  have eb : B.getD 5 0=A.getD 5 0%10+(A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=(B.getD 5 0+1)%10+(12+(s 5).hiB)%10 := by
    simpa only [lowB5,prev5,sel.2.1] using bc5
  have et : D.getD 5 0=(C.getD 5 0+1)%10+(C.getD 5 0+(s 6).hiC)%10 := by
    simpa only [lowC5] using cd5
  have exclude : (A.getD 5 0=1 ∨ A.getD 5 0=6 ∨ A.getD 5 0=9) → False := by
    intro bad
    exact forbidden_sixth_arithmetic (A.getD 5 0) (s 6).hiA (B.getD 5 0)
      (s 5).hiB (s 6).hiB (C.getD 5 0) (s 5).hiC (s 6).hiC
      (D.getD 4 0) (D.getD 5 0) bad bd6.2.1 bd6.2.2.2.1
      bd6.2.2.2.2.2.1 upper eb hb5 ec hc5 sel.2.2.2 et late3 late4
  exact cover_of_excluded (A.getD 5 0) (part_upper _ _ upper)
    (fun h => exclude (Or.inl h))
    (fun h => exclude (Or.inr (Or.inl h)))
    (fun h => exclude (Or.inr (Or.inr h)))

#print axioms fifth_six_selection
#print axioms forbidden_sixth_arithmetic
#print axioms run_six_sixth_cover
end W20ScalarT240.Terminal73ElevenSixSixth
