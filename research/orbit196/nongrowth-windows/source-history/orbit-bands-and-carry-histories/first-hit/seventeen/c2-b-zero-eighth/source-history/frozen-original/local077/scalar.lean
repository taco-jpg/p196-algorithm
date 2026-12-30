import P196.Agent104P620Witness.PrefixInverse

/-!
The eighth-column scalar consequence of the retained seventh frame.
Every following carry remains an explicit bounded parameter. The source
bound is conditional here; the original caller must derive it from the
SAME earlier growing map. There is no orbit entrance in this statement.
-/
namespace Actual196C2BZeroEighthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def EighthUpstreamCases
    (w z nz y ny bd nb v sigma u alpha nu q beta nq : Nat) : Prop :=
  w=16 ∧ z=6 ∧ nz=1 ∧ y=14 ∧ ny=1 ∧ bd=10 ∧ nb=1 ∧
  v=2 ∧ sigma=0 ∧ u=4 ∧ alpha=0 ∧ nu=1 ∧ q=9 ∧ beta=1 ∧ nq=1

theorem eighth_upstream_cases
    (w z y bd v u q sigma alpha beta nw nz ny nb nv nu nq : Nat)
    (hw : w≤16)
    (hsigma : sigma<2) (halpha : alpha<2) (hbeta : beta<2)
    (hnw : nw<2) (hnz : nz<2) (hny : ny<2) (hnb : nb<2)
    (hnv : nv<2) (hnu : nu<2) (hnq : nq<2)
    (hfollowing : alpha=1 ∨ beta=1)
    (hwr : carry w nw=1)
    (hwz : z=lowDigit w 0+lowDigit 9 1)
    (hzr : carry z nz=0)
    (hzy : y=lowDigit z 1+lowDigit z nz)
    (hyr : carry y ny=1)
    (hybd : bd=lowDigit y 1+lowDigit y ny)
    (hbdr : carry bd nb=1)
    (hbdv : v=lowDigit bd 1+lowDigit bd nb)
    (hvr : carry v nv=sigma)
    (hvu : u=lowDigit v 1+lowDigit 11 sigma)
    (hur : carry u nu=alpha)
    (huq : q=lowDigit u 0+lowDigit u nu)
    (hqr : carry q nq=beta) :
    EighthUpstreamCases w z nz y ny bd nb v sigma u alpha nu q beta nq := by
  have _retained_hsigma := hsigma
  have _retained_halpha := halpha
  have _retained_hbeta := hbeta
  have hzCases : z≤6 ∨ z=9 := by
    simp only [carry,lowDigit] at hwr hwz
    omega
  have hbdLower : 9≤bd := by
    simp only [carry] at hbdr
    omega
  have hzsmall : z≤6 := by
    rcases hzCases with hzsmall | hz9
    · exact hzsmall
    · have hnz0 : nz=0 := by
        simp only [hz9,carry] at hzr
        omega
      have hy9 : y=9 := by
        simpa only [hz9,hnz0,lowDigit] using hzy
      have hny1 : ny=1 := by
        simp only [hy9,carry] at hyr
        omega
      have hbd0 : bd=0 := by
        simpa only [hy9,hny1,lowDigit] using hybd
      omega
  have hy14 : y=14 := by
    simp only [carry,lowDigit] at hzy hyr hybd
    omega
  have hz6 : z=6 ∧ nz=1 := by
    simp only [lowDigit] at hzy
    omega
  have hbdCases : bd=9 ∨ bd=10 := by
    simp only [hy14,lowDigit] at hybd
    omega
  have hvsmall : v≤2 := by
    rcases hbdCases with hbd9 | hbd10
    · have hnb1 : nb=1 := by
        simp only [hbd9,carry] at hbdr
        omega
      simp only [hbd9,hnb1,lowDigit] at hbdv
      omega
    · simp only [hbd10,lowDigit] at hbdv
      omega
  have hs0 : sigma=0 := by
    simp only [carry] at hvr
    omega
  have husmall : u≤4 := by
    simp only [hs0,lowDigit] at hvu
    omega
  have ha0 : alpha=0 := by
    simp only [carry] at hur
    omega
  have hb1 : beta=1 := by omega
  have hq9 : q=9 ∧ u=4 ∧ nu=1 ∧ nq=1 := by
    simp only [lowDigit] at huq
    simp only [carry] at hqr
    omega
  have hv2 : v=2 := by
    simp only [hs0,lowDigit] at hvu
    omega
  have hbd10 : bd=10 ∧ nb=1 := by
    rcases hbdCases with hbd9 | hbd10
    · have hnb1 : nb=1 := by
        simp only [hbd9,carry] at hbdr
        omega
      simp only [hbd9,hnb1,lowDigit] at hbdv
      omega
    · simp only [hbd10,lowDigit] at hbdv
      omega
  have hny1 : ny=1 := by
    simp only [hy14,lowDigit] at hybd
    omega
  have hw16 : w=16 := by
    simp only [carry,lowDigit] at hwr hwz
    omega
  exact ⟨hw16,hz6.1,hz6.2,hy14,hny1,hbd10.1,hbd10.2,
    hv2,hs0,hq9.2.1,ha0,hq9.2.2.1,hq9.1,hb1,hq9.2.2.2⟩

#print axioms eighth_upstream_cases

end Actual196C2BZeroEighthScalar
