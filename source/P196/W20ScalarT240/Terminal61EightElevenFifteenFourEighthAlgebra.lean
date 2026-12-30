import P196.W20ScalarT240.Terminal61EightElevenFifteenFifteenEighthAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenFourEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selected (w delta t : Nat) : Prop :=
  (w=10 ∧ delta=0 ∧ t=10) ∨
  (w=10 ∧ delta=1 ∧ t=11) ∨
  (w=11 ∧ delta=0 ∧ t=12)

theorem four_seventh_preimage (y K R eta L : Nat)
    (hy : y=2 ∨ y=11) (hK : K≤1) (hR : R≤18)
    (heta : eta≤1) (hL : L≤1)
    (same_cut : K=(R+eta)/10)
    (image : 4=(R+(y+L)/10)%10+(y+K)%10) :
    (R=2 ∧ K=0) ∨ (R=11 ∧ K=1) := by
  have cases : K=0 ∨ K=1 := by omega
  rcases hy with rfl | rfl <;> rcases cases with rfl | rfl
  · have low : (2+L)/10=0 := by omega
    rw [low] at image
    exact Or.inl ⟨by omega,rfl⟩
  · have low : (2+L)/10=0 := by omega
    rw [low] at image
    exact Or.inr ⟨by omega,rfl⟩
  · have low : (11+L)/10=1 := by omega
    rw [low] at image
    exact Or.inl ⟨by omega,rfl⟩
  · have low : (11+L)/10=1 := by omega
    rw [low] at image
    exact Or.inr ⟨by omega,rfl⟩

theorem eighth_image_reduce (R L X eta w : Nat)
    (source : R=2 ∨ R=11) (hL : L≤1)
    (image : w=(X+(R+L)/10)%10+(R+eta)%10) :
    w=(X+R/10)%10+(R+eta)%10 := by
  have low : (R+L)/10=R/10 := by
    rcases source with rfl | rfl <;> omega
  simpa only [low] using image

theorem eighth_upper (R X eta w : Nat)
    (source : R=2 ∨ R=11) (heta : eta≤1)
    (image : w=(X+R/10)%10+(R+eta)%10) : w≤12 := by
  have digit : (X+R/10)%10<10 := Nat.mod_lt _ (by decide)
  have reflected : (R+eta)%10≤3 := by
    rcases source with rfl | rfl <;> omega
  omega

theorem eighth_twelve_corner (R X eta kappa : Nat)
    (source : R=2 ∨ R=11) (hX : X≤18)
    (heta : eta≤1) (hkappa : kappa≤1)
    (same_cut : eta=(X+kappa)/10)
    (image : 12=(X+R/10)%10+(R+eta)%10) :
    R=2 ∧ X=9 ∧ eta=1 ∧ kappa=1 := by
  rcases source with rfl | rfl
  · have reflected : (2+eta)%10=2+eta := by omega
    rw [reflected] at image
    change 12=X%10+(2+eta) at image
    omega
  · have reflected : (11+eta)%10=1+eta := by omega
    rw [reflected] at image
    have digit : (X+11/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

theorem eighth_ten_source (R X eta kappa : Nat)
    (source : R=2 ∨ R=11) (hX : X≤18)
    (heta : eta≤1) (hkappa : kappa≤1)
    (same_cut : eta=(X+kappa)/10)
    (image : 10=(X+R/10)%10+(R+eta)%10) :
    X=8 ∨ X=17 := by
  rcases source with rfl | rfl
  · have reflected : (2+eta)%10=2+eta := by omega
    rw [reflected] at image
    change 10=X%10+(2+eta) at image
    omega
  · have reflected : (11+eta)%10=1+eta := by omega
    rw [reflected] at image
    change 10=(X+1)%10+(1+eta) at image
    omega

theorem image56 (w delta : Nat) :
    ((step 55 [7,6,7,14,11,5,4,w] delta).take 8).getD 7 0=
      w%10+(w+delta)%10 := by
  rfl

theorem incoming_eighth_cases (w delta S beta t : Nat)
    (upper : w≤12) (hdelta : delta≤1) (hbeta : beta≤1)
    (source_one : (w+delta)/10=1)
    (image56 : S=w%10+(w+delta)%10)
    (middle_zero : S+beta<10)
    (image57 : t=9+(S+1)%10)
    (late : t=10 ∨ t=11 ∨ t=12 ∨ t=15 ∨ t=16 ∨ t=17) :
    (w=10 ∧ delta=0 ∧ t=10) ∨
    (w=10 ∧ delta=1 ∧ t=11) ∨
    (w=11 ∧ delta=0 ∧ t=12) ∨
    (w=12 ∧ delta=1 ∧ t=15) := by
  have lower : 10≤w := by
    by_cases enough : 10≤w
    · exact enough
    · have wNine : w=9 := by omega
      have deltaOne : delta=1 := by omega
      have sNine : S=9 := by
        rw [wNine,deltaOne] at image56
        simpa using image56
      rw [sNine] at image57
      omega
  have low : w%10=w-10 := by omega
  have high : (w+delta)%10=w+delta-10 := by omega
  rw [low,high] at image56
  have sSmall : S+1<10 := by omega
  rw [Nat.mod_eq_of_lt sSmall] at image57
  omega

theorem incoming_eighth_selected (w delta S beta t : Nat)
    (upper : w≤12) (hdelta : delta≤1) (hbeta : beta≤1)
    (source_one : (w+delta)/10=1)
    (image56 : S=w%10+(w+delta)%10)
    (middle_zero : S+beta<10)
    (image57 : t=9+(S+1)%10)
    (late : t=10 ∨ t=11 ∨ t=12 ∨ t=15 ∨ t=16 ∨ t=17)
    (corner : w=12 → delta=1 → False) : Selected w delta t := by
  have cases := incoming_eighth_cases w delta S beta t
    upper hdelta hbeta source_one image56 middle_zero image57 late
  rcases cases with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (corner h.1 h.2.1)

#print axioms four_seventh_preimage
#print axioms eighth_image_reduce
#print axioms eighth_upper
#print axioms eighth_twelve_corner
#print axioms eighth_ten_source
#print axioms image56
#print axioms incoming_eighth_cases
#print axioms incoming_eighth_selected
end W20ScalarT240.Terminal61EightElevenFifteenFourEighth
