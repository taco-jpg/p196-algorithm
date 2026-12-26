import Lean

/-!
Conditional scalar consequences for the SAME actual phase-eleven suffix
[Y,7,5,2,5]. This file contains arithmetic implications only. It does not
construct a ReturningRightCaps history, supply a physical adapter, or
assert realization of a surviving alternative.

Intended fourth-last origin J = 4 + width:
  l = L11,0; B = A12,0; b = L12,0; z = A13,1;
  rho = L13,1; x = A14,1; sigma = L14,1; C = A15,2.
The temporal zero branch supplies the two existing fibers below through
the actual crop15 and terminal16/18/20 equations. D = A16,1,
gamma = L16,2, r = A17,2, and zeta = L15,2.

For the fifth-cell recurrence, Y and P are the actual cells at J-1 in
rows 11 and 12. The inlets t and s enter those cells. W = A13,0,
u = L13,0, V = A14,0, v = L14,0, Z = A15,1, eta = L15,1.
In particular rho is L13,1, not L13,0; zeta is L15,2, not eta.

The physical application must retain 0 < k, the SAME complete
ReturningRightCaps (304*k) R, width >= 5 (>= 6 for the last two results),
all actual prefix-carry bindings, and the existing temporal suppliers.
The single shared physical adapter is maintained separately.

SOURCE ONLY. No Lean invocation or native acceptance is claimed.
-/

namespace NeutralNineCap.SevenFifthScalarReview

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Twelve necessary (Y,t,l) triples, expressed without a converse claim. -/
def FifthSevenProfile (Y t l : Nat) : Prop :=
  (l=0 ∧
    (((Y=2 ∨ Y=3 ∨ Y=7) ∧ t≤1) ∨
      (Y=6 ∧ t=1) ∨ ((Y=8 ∨ Y=9) ∧ t=0))) ∨
  (l=1 ∧
    ((Y=9 ∧ t=1) ∨ (Y=10 ∧ t=0) ∨ (Y=14 ∧ t=1)))

/-- The a=7 zero-branch trace retains both actual intervening carries.
The old C-fiber is reused as a premise; its case analysis is not repeated. -/
theorem seven_temporal_constraints
    (l b B z rho x sigma C zeta D u16 gamma r : Nat)
    (hl : l≤1) (hb : b≤1) (hrho : rho≤1)
    (hsigma : sigma≤1) (hzeta : zeta≤1) (hu16 : u16≤1)
    (hB : B=(7+l)%10+7%10)
    (hz : z=(B+b)/10+(B+1)%10)
    (hx : x=(z+rho)%10+z%10)
    (hC : C=(x+sigma)/10+(x+1)%10)
    (hCfiber : C=0 ∨ C=1 ∨ C=5 ∨ C=6)
    (hD : D=(C+zeta)%10+C%10)
    (hgamma : gamma=(D+u16)/10)
    (hr : r=(4+gamma)%10+D%10)
    (hrfiber : r=0 ∨ r=2 ∨ r=5 ∨ r=7) :
    rho+l=1 ∧ C=5+l ∧ zeta=0 := by
  have shapeB : B=14+l := by omega
  have shapeZ : z=6+l := by omega
  have shapeX : x=12+2*l+rho := by omega
  have shapeC : C=4+2*l+rho := by omega
  have correlated : rho+l=1 := by
    rcases hCfiber with h0 | h1 | h5 | h6 <;> omega
  have exactC : C=5+l := by omega
  have shapeD : D=10+2*l+zeta := by omega
  have exactGamma : gamma=1 := by omega
  have shapeR : r=5+2*l+zeta := by omega
  have exactZeta : zeta=0 := by
    rcases hrfiber with h0 | h2 | h5 | h7 <;> omega
  exact ⟨correlated, exactC, exactZeta⟩

/-- All inlets in this implication are tied to the displayed recurrences.
No independent substitution of a bit for an actual carry is justified by
this arithmetic statement. The physical adapter supplies every equation. -/
theorem fifth_seven_profile_of_recurrence
    (Y t l P s b W u rho V v sigma Z eta zeta : Nat)
    (hY : Y≤18) (ht : t≤1) (hs : s≤1)
    (hu : u≤1) (hv : v≤1) (heta : eta≤1)
    (hl : l=(Y+t)/10)
    (hP : P=(Y+t)%10+Y%10)
    (hb : b=(P+s)/10)
    (hW : W=4+l+b+(P+1)%10)
    (hrho : rho=(W+u)/10)
    (hV : V=(W+u)%10+W%10)
    (hsigma : sigma=(V+v)/10)
    (hZ : Z=3+l+sigma+(V+1)%10)
    (hzeta : zeta=(Z+eta)/10)
    (correlated : rho+l=1) (zero_temporal : zeta=0) :
    FifthSevenProfile Y t l := by
  have lbit : l≤1 := by omega
  have Pbound : P≤18 := by omega
  have bbit : b≤1 := by omega
  have Vbound : V≤18 := by omega
  have Zsmall : Z≤9 := by omega
  have lcases : l=0 ∨ l=1 := by omega
  unfold FifthSevenProfile
  rcases lcases with lzero | lone
  · have rhoone : rho=1 := by omega
    have Wlower : 9≤W := by omega
    have Wupper : W≤14 := by omega
    have Vrelation :
        (W=9 ∧ u=1 ∧ V=9) ∨
        (10≤W ∧ V+20=2*W+u) := by
      by_cases h9 : W=9
      · left
        omega
      · right
        omega
    have Vfiber : V≤5 ∨ V=9 := by
      rcases Vrelation with ⟨h9,hu1,hV9⟩ | ⟨h10,hlinear⟩
      · exact Or.inr hV9
      · have upper : V≤9 := by omega
        by_cases h9 : V=9
        · exact Or.inr h9
        · have Vsmall : V≤8 := by omega
          have sigmaZero : sigma=0 := by omega
          have linearZ : Z=4+V := by omega
          left
          omega
    have Wfiber : W=9 ∨ W=10 ∨ W=11 ∨ W=12 ∨ W=14 := by
      rcases Vrelation with ⟨h9,hu1,hV9⟩ | ⟨h10,hlinear⟩
      · omega
      · rcases Vfiber with hsmall | h9 <;> omega
    have Pfiber :
        P=4 ∨ P=5 ∨ P=6 ∨ P=7 ∨ P=13 ∨
        P=14 ∨ P=15 ∨ P=16 ∨ P=18 := by
      rcases Wfiber with h9 | h10 | h11 | h12 | h14 <;> omega
    left
    refine ⟨lzero, ?_⟩
    rcases Pfiber with h4 | h5 | h6 | h7 | h13 | h14 | h15 | h16 | h18 <;> omega
  · have rhozero : rho=0 := by omega
    have Wlower : 5≤W := by omega
    have Wsmall : W+u<10 := by omega
    have Vlinear : V=2*W+u := by omega
    have Vlower : 10≤V := by omega
    have sigmaOne : sigma=1 := by omega
    have Vupper : V≤13 := by omega
    have Wfiber : W=5 ∨ W=6 := by omega
    have Pfiber : P=0 ∨ P=9 := by
      rcases Wfiber with h5 | h6 <;> omega
    right
    refine ⟨lone, ?_⟩
    rcases Pfiber with h0 | h9 <;> omega

/-- New restrictions on the actual phase-nine sixth cell when (y,c)=(6,0).
The theorem preserves the actual phase-ten sixth inlet f and phase-eleven
fifth inlet t. It does not exclude the whole (6,0) branch. -/
theorem lower_six_zero_restrictions
    (q e v f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=2+s+(v+1)%10)
    (hlate : l=(Y+t)/10)
    (profile : FifthSevenProfile Y t l) :
    (q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=7 ∨ q=8) ∧
    (q=0 → e=0) ∧
    (q=1 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=4 → e=1 ∧ l=0) ∧
    (q=8 → e=0 ∧ t=0 ∧ l=1) := by
  unfold FifthSevenProfile at profile
  have qfiber : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=7 ∨ q=8 := by
    omega
  refine ⟨qfiber, ?_, ?_, ?_, ?_⟩
  · intro h0
    omega
  · intro h1
    omega
  · intro h4
    omega
  · intro h8
    omega

/-- New restrictions on the actual phase-nine sixth cell when (y,c)=(1,1).
The q=9/e=1 exceptional image is included in the hypotheses and excluded
by the resulting necessary profile, not silently normalized away. -/
theorem lower_one_one_restrictions
    (q e v f s Y t l : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+q%10)
    (hnext : s=(v+f)/10)
    (hY : Y=3+s+v%10)
    (hlate : l=(Y+t)/10)
    (profile : FifthSevenProfile Y t l) :
    (q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=16 ∨ q=17 ∨ q=18) ∧
    (q=10 → e=0 ∧ l=0) ∧
    (q=11 → e=1 ∧ t=1 ∧ l=0) ∧
    (q=18 → e=0 ∧ t=0 ∧ l=1) := by
  unfold FifthSevenProfile at profile
  have qfiber : q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=16 ∨ q=17 ∨ q=18 := by
    omega
  refine ⟨qfiber, ?_, ?_, ?_⟩
  · intro h10
    omega
  · intro h11
    omega
  · intro h18
    omega

#print axioms seven_temporal_constraints
#print axioms fifth_seven_profile_of_recurrence
#print axioms lower_six_zero_restrictions
#print axioms lower_one_one_restrictions

end NeutralNineCap.SevenFifthScalarReview
