import P196.Agent104P620Witness.PrefixInverse

/-!
Scalar seventh-column restriction for the remaining one-zero state.
All following reverse carries remain independent bounded parameters.
The original q/r port disjunction is explicit. No orbit entrance follows
from this scalar statement alone.
-/
namespace Actual196C2BZeroOneZeroScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def OneZeroSeventhCases
    (w sigma nw z nz y ny bd nb v u kappa lam q nu r nq : Nat) : Prop :=
  w=9 ∧ sigma=1 ∧ nw=1 ∧ z=18 ∧
    (nz=1 ∨
      (nz=0 ∧ y=17 ∧ ny=1 ∧ bd=15 ∧ nb=1 ∧ v=11 ∧ u=2 ∧
       kappa=0 ∧ lam=1 ∧ q=4+nu ∧ r=8+2*nu+nq ∧ (nu=1 ∨ nq=1)))

theorem one_zero_seventh_cases
    (w z y bd v u q r sigma kappa lam nw nz ny nb nv nu nq nr : Nat)
    (hw : w≤12) (hz : z≤18) (hy : y≤18) (hbd : bd≤18)
    (hv : v≤18) (hu : u≤18) (hq : q≤18) (hr : r≤18)
    (hsigma : sigma<2) (hkappa : kappa<2) (hlam : lam<2)
    (hnw : nw<2) (hnz : nz<2) (hny : ny<2) (hnb : nb<2)
    (hnv : nv<2) (hnu : nu<2) (hnq : nq<2) (hnr : nr<2)
    (hports : (kappa=0 ∧ lam=1) ∨ kappa=1)
    (hwr : carry w nw=sigma)
    (hwz : z=lowDigit w 0+lowDigit 8 sigma)
    (hzr : carry z nz=1)
    (hzy : y=lowDigit z 1+lowDigit z nz)
    (hyr : carry y ny=1)
    (hybd : bd=lowDigit y 0+lowDigit y ny)
    (hbdr : carry bd nb=1)
    (hbdv : v=lowDigit bd 0+lowDigit bd nb)
    (hvr : carry v nv=1)
    (hvu : u=lowDigit v 1+lowDigit 9 1)
    (hur : carry u nu=0)
    (huq : q=lowDigit u 0+lowDigit u nu)
    (hqr : carry q nq=kappa)
    (hqrmap : r=lowDigit q 0+lowDigit q nq)
    (hrr : carry r nr=lam) :
    OneZeroSeventhCases w sigma nw z nz y ny bd nb v u kappa lam q nu r nq := by
  have _retained_hw := hw
  have _retained_hz := hz
  have _retained_hy := hy
  have _retained_hbd := hbd
  have _retained_hv := hv
  have _retained_hu := hu
  have _retained_hq := hq
  have _retained_hr := hr
  have _retained_hkappa := hkappa
  have _retained_hlam := hlam
  have _retained_hur := hur
  have huPositive : 0<u := by
    by_cases hu0 : u=0
    · have hk0 : kappa=0 := by
        simp only [hu0,lowDigit] at huq
        simp only [carry] at hqr
        omega
      have hl0 : lam=0 := by
        simp only [hu0,lowDigit] at huq
        simp only [lowDigit] at hqrmap
        simp only [carry] at hrr
        omega
      rcases hports with ⟨_hk,hl1⟩ | hk1 <;> omega
    · omega
  have hv10 : 10≤v := by
    simp only [carry,lowDigit] at hvr hvu
    omega
  have hbd15 : 15≤bd := by
    simp only [carry,lowDigit] at hbdr hbdv
    omega
  have hy17 : 17≤y := by
    simp only [carry,lowDigit] at hyr hybd
    omega
  have hz18 : z=18 := by
    simp only [carry,lowDigit] at hzr hzy
    omega
  have hw9 : w=9 ∧ sigma=1 ∧ nw=1 := by
    simp only [carry,lowDigit] at hwr hwz
    omega
  refine ⟨hw9.1,hw9.2.1,hw9.2.2,hz18,?_⟩
  by_cases hnz1 : nz=1
  · exact Or.inl hnz1
  · right
    have hnz0 : nz=0 := by omega
    have hy17exact : y=17 := by
      simpa only [hz18,hnz0,lowDigit] using hzy
    have hny1 : ny=1 := by
      simp only [hy17exact,lowDigit] at hybd
      omega
    have hbd15exact : bd=15 := by
      simpa only [hy17exact,hny1,lowDigit] using hybd
    have hvNext : v=10+nb := by
      simp only [hbd15exact,lowDigit] at hbdv
      omega
    have huNext : u=1+nb := by
      simp only [hvNext,lowDigit] at hvu
      omega
    have hqNext : q=2+2*nb+nu := by
      simp only [huNext,lowDigit] at huq
      omega
    have hk0 : kappa=0 := by
      simp only [carry] at hqr
      omega
    have hl1 : lam=1 := by
      rcases hports with ⟨_hk,hl⟩ | hk1
      · exact hl
      · omega
    have hnb1 : nb=1 := by
      simp only [lowDigit] at hqrmap
      simp only [carry] at hrr
      omega
    have hv11 : v=11 := by omega
    have hu2 : u=2 := by omega
    have hq4 : q=4+nu := by omega
    have hrNext : r=8+2*nu+nq := by
      simp only [hq4,lowDigit] at hqrmap
      omega
    have hnNext : nu=1 ∨ nq=1 := by
      simp only [carry] at hrr
      omega
    exact ⟨hnz0,hy17exact,hny1,hbd15exact,hnb1,hv11,hu2,
      hk0,hl1,hq4,hrNext,hnNext⟩

#print axioms one_zero_seventh_cases

end Actual196C2BZeroOneZeroScalar
