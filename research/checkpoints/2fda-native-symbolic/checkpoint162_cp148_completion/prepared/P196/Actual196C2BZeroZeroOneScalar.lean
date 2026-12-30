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
  have _retained_hrho := hrho
  have _retained_hnv := hnv
  have hrCases : r=10 ∨ r=11 ∨ r=15 ∨ r=16 := by
    clear hwr hwz hzr hzy hyr hybd hbdr hbdv hvr hvu hur huq hqr hqrmap
    have hrlo : 9≤r := by
      change (r+nr)/10=1 at hrr
      omega
    have hrValues : r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 := by omega
    have hnrValues : nr=0 ∨ nr=1 := by omega
    have hnhValues : nh=0 ∨ nh=1 := by omega
    rcases hrValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hnrValues with rfl | rfl <;>
        rcases hnhValues with rfl | rfl
    all_goals
      subst h
      subst rho
      subst a
      simp only [carry,lowDigit] at hrr har <;> omega
  have hqCases : q=5 ∨ q=7 ∨ q=8 := by
    clear hwr hwz hzr hzy hyr hybd hbdr hbdv hvr hvu hur huq hrr hrh hhr hha har
    have hqsmall : q+nq<10 := by
      change (q+nq)/10=0 at hqr
      omega
    have hqzero : q<10 := by omega
    have hqlinear : r=2*q+nq := by
      simp only [lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hqzero,
        Nat.mod_eq_of_lt hqsmall] at hqrmap
      omega
    omega
  have huCases : u=12 ∨ u=13 ∨ u=14 := by
    clear hrCases hwr hwz hzr hzy hyr hybd hbdr hbdv hvr hvu hqr hqrmap hrr hrh hhr hha har
    have hlow : 9≤u := by
      change (u+nu)/10=1 at hur
      omega
    have hValues : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
    have hbValues : nu=0 ∨ nu=1 := by omega
    rcases hValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hbValues with rfl | rfl
    all_goals
      simp only [carry,lowDigit] at hur huq <;> omega
  have hvCases : v=2 ∨ v=3 ∨ v=4 := by
    clear hrCases hqCases hwr hwz hzr hzy hyr hybd hbdr hbdv hur huq hqr hqrmap hrr hrh hhr hha har
    have hvsmall : v≤9 := by
      change (v+nv)/10=0 at hvr
      omega
    have hvValues : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 := by omega
    rcases hvValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lowDigit] at hvu <;> omega
  have hbdCases : (bd=11 ∧ v=2+nb) ∨ (bd=12 ∧ nb=0 ∧ v=4) := by
    clear hrCases hqCases huCases hwr hwz hzr hzy hyr hybd hvr hvu hur huq hqr hqrmap hrr hrh hhr hha har
    have hlow : 9≤bd := by
      change (bd+nb)/10=1 at hbdr
      omega
    have hValues : bd=9 ∨ bd=10 ∨ bd=11 ∨ bd=12 ∨ bd=13 ∨ bd=14 ∨ bd=15 ∨ bd=16 ∨ bd=17 ∨ bd=18 := by omega
    have hbValues : nb=0 ∨ nb=1 := by omega
    rcases hValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hbValues with rfl | rfl
    all_goals
      simp only [carry,lowDigit] at hbdr hbdv <;> omega
  have hyCases : (y=15 ∧ ny=1 ∧ bd=11) ∨ (y=16 ∧ ny=0 ∧ bd=12) := by
    clear hrCases hqCases huCases hvCases hwr hwz hzr hzy hbdr hbdv hvr hvu hur huq hqr hqrmap hrr hrh hhr hha har
    have hlow : 9≤y := by
      change (y+ny)/10=1 at hyr
      omega
    have hValues : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 := by omega
    have hbValues : ny=0 ∨ ny=1 := by omega
    rcases hValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hbValues with rfl | rfl
    all_goals
      simp only [carry,lowDigit] at hyr hybd <;> omega
  have hz17 : z=17 := by
    clear hrCases hqCases huCases hvCases hbdCases hwr hwz hyr hybd hbdr hbdv hvr hvu hur huq hqr hqrmap hrr hrh hhr hha har
    have hlow : 9≤z := by
      change (z+nz)/10=1 at hzr
      omega
    have hValues : z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
    have hbValues : nz=0 ∨ nz=1 := by omega
    rcases hValues with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hbValues with rfl | rfl
    all_goals
      simp only [carry,lowDigit] at hzr hzy <;> omega
  have hw9 : w=9 ∧ sigma=0 ∧ nw=0 := by
    clear hrCases hqCases huCases hvCases hbdCases hyCases hzr hzy hyr hybd hbdr hbdv hvr hvu hur huq hqr hqrmap hrr hrh hhr hha har
    have hsigmaValues : sigma=0 ∨ sigma=1 := by omega
    have hnwValues : nw=0 ∨ nw=1 := by omega
    rcases hsigmaValues with rfl | rfl <;>
      rcases hnwValues with rfl | rfl
    all_goals
      simp only [carry,lowDigit,Nat.add_zero] at hwr hwz <;> omega
  have hzylinear : y=15+nz := by
    clear hrCases hqCases huCases hvCases hbdCases hyCases
    have hnzValues : nz=0 ∨ nz=1 := by omega
    rcases hnzValues with rfl | rfl <;>
      simpa only [hz17,lowDigit] using hzy
  refine ⟨hw9.1,hw9.2.1,hw9.2.2,hz17,?_⟩
  by_cases hv4 : v=4
  · have hbd12 : bd=12 := by omega
    have hnb0 : nb=0 := by omega
    have hy16 : y=16 := by omega
    have hny0 : ny=0 := by omega
    have hnz1 : nz=1 := by omega
    have hu14 : u=14 := by
      simpa only [hv4,lowDigit] using hvu
    have hqlinear : q=8+nu := by
      have hnuValues : nu=0 ∨ nu=1 := by omega
      rcases hnuValues with rfl | rfl <;>
        simpa only [hu14,lowDigit] using huq
    have hnu0 : nu=0 := by omega
    have hq8 : q=8 := by omega
    have hrlinear : r=16+nq := by
      have hnqValues : nq=0 ∨ nq=1 := by omega
      rcases hnqValues with rfl | rfl <;>
        simpa only [hq8,lowDigit] using hqrmap
    have hnq0 : nq=0 := by omega
    have hr16 : r=16 := by omega
    have hlast : nr=0 ∧ h=12 ∧ a=9 ∧ na=0 := by
      clear hrCases hqCases huCases hvCases hbdCases hyCases
      change h=(r+0)%10+(r+nr)%10 at hrh
      rw [hr16] at hrh
      have hhlinear : h=12+nr := by omega
      change (h+nh)/10=rho at hhr
      have hrho1 : rho=1 := by omega
      change a=(h+0)%10+(6+rho)%10 at hha
      rw [hrho1] at hha
      have halinear : a=9+nr := by omega
      change (a+na)/10=0 at har
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    exact Or.inr ⟨hnz1,hy16,hny0,hbd12,hnb0,hv4,hu14,hnu0,hq8,hnq0,
      hr16,hlast.1,hlast.2.1,hlast.2.2.1,hlast.2.2.2⟩
  · have hbd11 : bd=11 := by omega
    have hveq : v=2+nb := by omega
    have hy15 : y=15 := by omega
    have hny1 : ny=1 := by omega
    have hnz0 : nz=0 := by omega
    have hnu1 : nu=1 := by
      have hnbValues : nb=0 ∨ nb=1 := by omega
      have hnuValues : nu=0 ∨ nu=1 := by omega
      rcases hnbValues with rfl | rfl <;>
        rcases hnuValues with rfl | rfl
      all_goals
        rw [hveq] at hvu <;>
          subst u <;>
          simp only [lowDigit] at huq <;> omega
    exact Or.inl ⟨hnz0,hy15,hny1,hbd11,hveq,hnu1⟩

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
