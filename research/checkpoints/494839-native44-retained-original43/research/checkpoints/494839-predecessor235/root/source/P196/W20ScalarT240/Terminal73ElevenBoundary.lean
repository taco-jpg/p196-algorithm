import P196.W20ScalarT240.Terminal76ZeroFourth
import P196.W20ScalarT240.Terminal73SixteenClosed
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal73FifteenZeroCut

/-! The surviving third11 branch has three correlated fourth profiles.
The outgoing persistent trap removes the return fourth value8. -/
namespace W20ScalarT240.Terminal73ElevenBoundary
open ColumnNormalization Terminal73ThirdReturn Terminal73SixteenClosed
open Terminal76ZeroFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def FourthProfile (y h d v k c w t : Nat) : Prop :=
  (y=3 ∧ h=1 ∧ d=8 ∧ v=0 ∧ c=11 ∧ t=3+w) ∨
  (y=8 ∧ h=0 ∧ d=17 ∧ v=1 ∧ c=11 ∧ t=3+w) ∨
  ((y=4 ∨ y=9) ∧ h=0 ∧ d=9 ∧ v=1 ∧ k=1 ∧ c=13 ∧ w=0 ∧ t=7)

theorem eleven_fourth_arithmetic (y h d v k c w t : Nat)
    (yl : 2≤y) (yu : y≤13) (hb : h≤1) (vb : v≤1)
    (kb : k≤1) (wb : w≤1)
    (ha : (y+h)/10=0)
    (ed : d=(y+1)%10+(y+h)%10)
    (ev : v=(d+k)/10)
    (ec : c=d%10+3+v)
    (hc : (c+w)/10=1)
    (et : t=(c+1)%10+(c+w)%10)
    (rt : t=3 ∨ t=4 ∨ t=7 ∨ t=8 ∨ t=12 ∨ t=13 ∨ t=16 ∨ t=17) :
    (y=3 ∧ h=1 ∧ d=8 ∧ v=0 ∧ c=11 ∧ t=3+w) ∨
    (y=8 ∧ h=0 ∧ d=17 ∧ v=1 ∧ c=11 ∧ t=3+w) ∨
    ((y=4 ∨ y=9) ∧ h=0 ∧ d=9 ∧ v=1 ∧ k=1 ∧ c=13 ∧ t=7+w) := by
  omega

private theorem pair_second (q : List Nat) (a b : Nat)
    (h : q.take 2=[a,b]) : q.getD 1 0=b := by
  have hs : (q.take 2).getD 1 0=b :=
    congrArg (fun p : List Nat => p.getD 1 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
    show 1<2 by decide,↓reduceIte] using hs

theorem run_eleven_fourth_profile
    (base width : Nat) (A B C D : List Nat)
    (s : Nat → Terminal73WholeSuffix.State)
    (hr : Terminal73WholeSuffix.Run base width A B C D s)
    (hw : 4≤width) (hz : A.getD 2 0=11)
    (ha : (s 3).hiA=0) (hc : (s 3).hiC=1)
    (yl : 2≤A.getD 3 0) (yu : A.getD 3 0≤13)
    (rt : D.getD 3 0=3 ∨ D.getD 3 0=4 ∨
      D.getD 3 0=7 ∨ D.getD 3 0=8 ∨ D.getD 3 0=12 ∨
      D.getD 3 0=13 ∨ D.getD 3 0=16 ∨ D.getD 3 0=17) :
    FourthProfile (A.getD 3 0) (s 4).hiA (B.getD 3 0)
      (s 3).hiB (s 4).hiB (C.getD 3 0) (s 4).hiC (D.getD 3 0) := by
  have eqs := run_third_equations base width A B C D s hr
  rcases eqs with ⟨_ub,vb,_wb,eqB,eqC,_head,_dt⟩
  have b2 : B.getD 2 0=3 := by omega
  have c2 : C.getD 2 0=9 := by omega
  have pre : Terminal73WholeSuffix.Prefixes A B C D := hr.2.2.2.2.2.1
  have c1 : C.getD 1 0=10 := pair_second C 10 10 pre.2.2.2.2.1
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have normalizedColumn1 : Terminal73WholeSuffix.Column (s 1) (s 2)
      (A.getD 1 0) (B.getD 1 0) (C.getD 1 0) (D.getD 1 0) :=
    columns 1 (by omega)
  rcases normalizedColumn1 with
    ⟨bd1,_bd2,_a1,_b1,_c1,_d1,
      _la1,_ha1,_ab1,_lb1,_hb1,_bc1,lc1,_hc1,_cd1,_ld1,_hd1,_p2⟩
  have normalizedColumn2 : Terminal73WholeSuffix.Column (s 2) (s 3)
      (A.getD 2 0) (B.getD 2 0) (C.getD 2 0) (D.getD 2 0) :=
    columns 2 (by omega)
  rcases normalizedColumn2 with
    ⟨bd2,_bd3,_a2,_b2,_c2,_d2,
      la2,_ha2,_ab2,lb2,_hb2,_bc2,lc2,_hc2,_cd2,_ld2,_hd2,prev3⟩
  have normalizedColumn3 : Terminal73WholeSuffix.Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) :=
    columns 3 (by omega)
  rcases normalizedColumn3 with
    ⟨_bd3',bd4,_a3,_b3,_c3,_d3,
      _la3,ha3,ab3,lb3,hb3,bc3,_lc3,hc3,cd3,_ld3,_hd3,prev4⟩
  have lowC1b : (s 1).loC≤1 := bd1.2.2.2.2.1
  have lowA2b : (s 2).loA≤1 := bd2.1
  have lowB2b : (s 2).loB≤1 := bd2.2.2.1
  have lowC2 : (s 2).loC=1 := by omega
  have lowA3 : (s 3).loA=1 := by omega
  have lowB3 : (s 3).loB=0 := by omega
  have lowC3 : (s 3).loC=1 := by omega
  have hb4 : (s 4).hiA≤1 := bd4.2.1
  have kb4 : (s 4).hiB≤1 := bd4.2.2.2.1
  have wb4 : (s 4).hiC≤1 := bd4.2.2.2.2.2.1
  have eA : (A.getD 3 0+(s 4).hiA)/10=0 := by omega
  rw [lowA3] at ab3
  have eC : C.getD 3 0=B.getD 3 0%10+3+(s 3).hiB := by
    rw [lowB3,prev3,b2] at bc3
    have mod3 : (3+(s 3).hiB)%10=3+(s 3).hiB := by omega
    rw [mod3] at bc3
    omega
  have eH : (C.getD 3 0+(s 4).hiC)/10=1 := by omega
  rw [lowC3] at cd3
  have raw := eleven_fourth_arithmetic (A.getD 3 0) (s 4).hiA
    (B.getD 3 0) (s 3).hiB (s 4).hiB (C.getD 3 0)
    (s 4).hiC (D.getD 3 0) yl yu hb4 vb kb4 wb4
    eA ab3 hb3 eC eH cd3 rt
  unfold FourthProfile
  rcases raw with p3 | p8 | p4
  · exact Or.inl p3
  · exact Or.inr (Or.inl p8)
  · rcases p4 with ⟨y4,h4,b9,v1,k1,c13,dt⟩
    have lowB4 : (s 4).loB=0 := by omega
    have previous4 : (s 4).prevB=0 := by omega
    have w0 : (s 4).hiC=0 := by
      by_cases z : (s 4).hiC=0
      · exact z
      · have w1 : (s 4).hiC=1 := by omega
        exact False.elim
          (Terminal73FifteenZeroCut.outgoing_run_no_nine_trap
            base width A B C D s hr 4 (by omega)
            ⟨lowB4,k1,w1,previous4⟩)
    exact Or.inr (Or.inr ⟨y4,h4,b9,v1,k1,c13,w0,by omega⟩)

theorem caps_third11_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    FourthProfile ((rows.getD (b+73) []).getD 3 0)
      (highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 4)
      ((rows.getD (b+74) []).getD 3 0)
      (highCarryAt (rows.getD (b+74) []) (scalarCarry (b+74)) 3)
      (highCarryAt (rows.getD (b+74) []) (scalarCarry (b+74)) 4)
      ((rows.getD (b+75) []).getD 3 0)
      (highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 4)
      ((rows.getD (b+76) []).getD 3 0) := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := Terminal73WholeSuffix.actualState b A B C D
  have hr : Terminal73WholeSuffix.Run b width A B C D s :=
    Terminal73WholeSuffix.caps_run width rows hc b hb (by omega)
  have profile := caps_third11_profile_refined width rows hc b hb (by omega) hz
  have ret := caps_phase76_zero_fourth_cover width rows hc b hb (by omega) profile.2.2
  have band := Terminal73MiddleThird.caps_middle_fourth_band
    width rows hc b hb hw (by omega) (by omega)
  have lower := band.1
  have upper := band.2
  have yl : 2≤A.getD 3 0 := by
    change (rows.getD (b+73) []).getD 2 0-9≤A.getD 3 0 at lower
    omega
  have yu : A.getD 3 0≤13 := by
    change A.getD 3 0≤(rows.getD (b+73) []).getD 2 0+2 at upper
    omega
  exact run_eleven_fourth_profile b width A B C D s hr (by omega)
    hz profile.1 profile.2.1 yl yu ret

#print axioms eleven_fourth_arithmetic
#print axioms run_eleven_fourth_profile
#print axioms caps_third11_fourth_profile
end W20ScalarT240.Terminal73ElevenBoundary
