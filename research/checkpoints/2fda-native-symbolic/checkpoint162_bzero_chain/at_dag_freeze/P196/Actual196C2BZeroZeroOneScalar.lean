import P196.Agent104P620Witness.PrefixInverse

/-!
Scalar cases for the remaining zero/one original emitted-nine state.
The source seventh bound and every next reverse carry remain explicit.
The second result uses the SAME following-column equations in the first
seventh case. These are conditional scalar results, with no orbit entrance.
-/
namespace Actual196C2BZeroZeroOneScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def ZeroOneSeventhCases
    (w sigma nw z nz y ny bd nb v u nu q nq r nr h a na : Nat) : Prop :=
  w=9 ∧ sigma=0 ∧ nw=0 ∧ z=17 ∧
    ((nz=0 ∧ y=15 ∧ ny=1 ∧ bd=11 ∧ v=2+nb ∧ nu=1) ∨
     (nz=1 ∧ y=16 ∧ ny=0 ∧ bd=12 ∧ nb=0 ∧ v=4 ∧ u=14 ∧ nu=0 ∧
      q=8 ∧ nq=0 ∧ r=16 ∧ nr=0 ∧ h=12 ∧ a=9 ∧ na=0))

theorem zero_one_seventh_cases
    (w z y bd v u q r h a sigma rho nw nz ny nb nv nu nq nr nh na : Nat)
    (hw : w≤12) (hz : z≤18) (hy : y≤18) (hbd : bd≤18)
    (hv : v≤18) (hu : u≤18) (hq : q≤18) (hr : r≤18)
    (hh : h≤18) (ha : a≤18)
    (hsigma : sigma<2) (hrho : rho<2)
    (hnw : nw<2) (hnz : nz<2) (hny : ny<2) (hnb : nb<2)
    (hnv : nv<2) (hnu : nu<2) (hnq : nq<2) (hnr : nr<2)
    (hnh : nh<2) (hna : na<2)
    (hwr : carry w nw=sigma)
    (hwz : z=lowDigit w 0+lowDigit 8 sigma)
    (hzr : carry z nz=1)
    (hzy : y=lowDigit z 1+lowDigit z nz)
    (hyr : carry y ny=1)
    (hybd : bd=lowDigit y 0+lowDigit y ny)
    (hbdr : carry bd nb=1)
    (hbdv : v=lowDigit bd 0+lowDigit bd nb)
    (hvr : carry v nv=0)
    (hvu : u=lowDigit v 1+lowDigit 9 0)
    (hur : carry u nu=1)
    (huq : q=lowDigit u 0+lowDigit u nu)
    (hqr : carry q nq=0)
    (hqrmap : r=lowDigit q 0+lowDigit q nq)
    (hrr : carry r nr=1)
    (hrh : h=lowDigit r 0+lowDigit r nr)
    (hhr : carry h nh=rho)
    (hha : a=lowDigit h 0+lowDigit 6 rho)
    (har : carry a na=0) :
    ZeroOneSeventhCases w sigma nw z nz y ny bd nb v u nu q nq r nr h a na := by
  have _retained_hw := hw
  have _retained_hz := hz
  have _retained_hy := hy
  have _retained_hbd := hbd
  have _retained_hv := hv
  have _retained_hu := hu
  have _retained_hq := hq
  have _retained_hr := hr
  have _retained_hh := hh
  have _retained_ha := ha
  have hrCases : r=10 ∨ r=11 ∨ r=15 ∨ r=16 := by
    simp only [carry,lowDigit] at hrr hrh hhr hha har
    omega
  have hqCases : q=5 ∨ q=7 ∨ q=8 := by
    simp only [carry,lowDigit] at hqr hqrmap
    omega
  have huCases : u=12 ∨ u=13 ∨ u=14 := by
    simp only [carry,lowDigit] at hur huq
    omega
  have hvCases : v=2 ∨ v=3 ∨ v=4 := by
    simp only [carry,lowDigit] at hvr hvu
    omega
  have hbdCases : (bd=11 ∧ v=2+nb) ∨ (bd=12 ∧ nb=0 ∧ v=4) := by
    simp only [carry,lowDigit] at hbdr hbdv
    omega
  have hyCases : (y=15 ∧ ny=1 ∧ bd=11) ∨ (y=16 ∧ ny=0 ∧ bd=12) := by
    simp only [carry,lowDigit] at hyr hybd
    omega
  have hz17 : z=17 := by
    simp only [carry,lowDigit] at hzr hzy
    omega
  have hw9 : w=9 ∧ sigma=0 ∧ nw=0 := by
    simp only [carry,lowDigit] at hwr hwz
    omega
  refine ⟨hw9.1,hw9.2.1,hw9.2.2,hz17,?_⟩
  by_cases hv4 : v=4
  · right
    simp only [carry,lowDigit] at hzy hybd hbdv hvu huq hqr hqrmap hrr hrh hhr hha har
    omega
  · left
    simp only [carry,lowDigit] at hzy hybd hbdv hvu hur huq
    omega

theorem zero_one_first_seventh_eighth_impossible
    (s z y bd v u beta ns nz ny nb nv nu : Nat)
    (hbeta : beta<2) (hns : ns<2) (hnz : nz<2)
    (hny : ny<2) (hnb : nb<2) (hnv : nv<2) (hnu : nu<2)
    (hsr : carry s ns=0)
    (hsz : z=lowDigit s 0+lowDigit 9 0)
    (hzr : carry z nz=0)
    (hzy : y=lowDigit z 1+lowDigit z nz)
    (hyr : carry y ny=1)
    (hybd : bd=lowDigit y 1+lowDigit y ny)
    (hbdr : carry bd nb=beta)
    (hbdv : v=lowDigit bd 1+lowDigit bd nb)
    (hvu : u=lowDigit v 0+lowDigit (2+beta) nv)
    (hur : carry u nu=1) : False := by
  have _retained_hbeta := hbeta
  have hs0 : s=0 := by
    simp only [carry,lowDigit] at hsr hsz hzr
    omega
  have hz9 : z=9 := by
    simpa only [hs0,lowDigit] using hsz
  have hnz0 : nz=0 := by
    simp only [hz9,carry] at hzr
    omega
  have hy9 : y=9 := by
    simpa only [hz9,hnz0,lowDigit] using hzy
  have hny1 : ny=1 := by
    simp only [hy9,carry] at hyr
    omega
  have hbd0 : bd=0 := by
    simpa only [hy9,hny1,lowDigit] using hybd
  have hb0 : beta=0 := by
    simp only [hbd0,carry] at hbdr
    omega
  have hvsmall : v≤2 := by
    simp only [hbd0,lowDigit] at hbdv
    omega
  simp only [hb0,carry,lowDigit] at hvu hur
  omega

#print axioms zero_one_seventh_cases
#print axioms zero_one_first_seventh_eighth_impossible

end Actual196C2BZeroZeroOneScalar
