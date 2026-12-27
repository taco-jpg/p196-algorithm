import P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve

/-! Shared depth-twelve prefix for the actual row12 modes7 and16.
The second mode retains its additional nine-valued fibre. No selected
L(12,10), zero-residue ancestor, or hidden temporal equality is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem prefix_fibres (n g x e q h : Nat)
    (modes : n=7 ∨ n=16) (bitg : g≤1) (bite : e≤1) (boundx : x≤18)
    (quotient : q=n/10)
    (step : 7=(n+g)%10+(x+q)%10)
    (low : g=(x+e)/10) (high : h=(x+q)/10) :
    (x=0 ∧ g=0 ∧ h=0) ∨
      (n=16 ∧ x=9 ∧ g=1 ∧ e=1 ∧ h=1) := by
  rcases modes with seven | sixteen
  · have qzero : q=0 := by simpa only [seven] using quotient
    have rem : (7+g)%10=7+g := Nat.mod_eq_of_lt (by omega)
    rw [seven,qzero,rem,Nat.add_zero] at step
    rw [qzero,Nat.add_zero] at high
    have gzero : g=0 := by omega
    have xzero : x=0 := by omega
    exact Or.inl ⟨xzero,gzero,by omega⟩
  · have qone : q=1 := by simpa only [sixteen] using quotient
    have rem : (16+g)%10=6+g := by omega
    rw [sixteen,qone,rem] at step
    rw [qone] at high
    by_cases gzero : g=0
    · have xzero : x=0 := by omega
      exact Or.inl ⟨xzero,gzero,by omega⟩
    · have gone : g=1 := by omega
      have xnine : x=9 := by omega
      have eone : e=1 := by omega
      exact Or.inr ⟨sixteen,xnine,gone,eone,by omega⟩

structure PrefixProfile (A L H : Nat → Nat → Nat) : Prop where
  initial_modes : A 12 11=7 ∨ A 12 11=16
  coefficient1311 : A 13 11=7
  fibres :
    (A 12 12=0 ∧ L 12 11=0 ∧ H 12 12=0) ∨
      (A 12 11=16 ∧ A 12 12=9 ∧ L 12 11=1 ∧ L 12 12=1 ∧ H 12 12=1)
  upper1312 : A 13 12≤10

/-- The full two-mode row12 prefix gives the same upper bound needed
by the old M14/M15 numerical blocks, while preserving the extra fibre. -/
theorem row_twelve_prefix_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (modes : A 12 11=7 ∨ A 12 11=16) (next : A 13 11=7) :
    PrefixProfile A L H := by
  have bounds1212 := r.bounds 12 (by decide) 12
  have bit1211 := (r.bounds 12 (by decide) 11).2.1
  have bit1210 := (r.bounds 12 (by decide) 10).2.2
  have high1211 : H 12 11=(A 12 11+H 12 10)/10 :=
    extra.high11 12 (by decide)
  have quotient : H 12 11=A 12 11/10 := by
    rcases modes with seven | sixteen
    · rw [seven] at high1211 ⊢
      omega
    · rw [sixteen] at high1211 ⊢
      omega
  have even1211 : A 13 11=(A 12 11+L 12 11)%10+(A 12 12+H 12 11)%10 :=
    extra.even11 12 (by decide) (by decide)
  have low1211 : L 12 11=(A 12 12+L 12 12)/10 :=
    twelfth.low10 12 (by decide)
  have high1212 : H 12 12=(A 12 12+H 12 11)/10 :=
    twelfth.high11 12 (by decide)
  have fibres := prefix_fibres
    (A 12 11) (L 12 11) (A 12 12) (L 12 12) (H 12 11) (H 12 12)
    modes bit1211 bounds1212.2.1 bounds1212.1 quotient
    (by simpa only [next] using even1211) low1211 high1212
  have even1212 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have upper : A 13 12≤10 := by
    rcases fibres with zero | nine
    · have rem : L 12 12%10=L 12 12 := Nat.mod_eq_of_lt (by omega)
      rw [zero.1,zero.2.2,Nat.zero_add,Nat.add_zero,rem] at even1212
      have bound : A 12 13%10<10 := Nat.mod_lt _ (by decide)
      omega
    · rw [nine.2.1,nine.2.2.2.1,nine.2.2.2.2] at even1212
      change A 13 12=0+(A 12 13+1)%10 at even1212
      have bound : (A 12 13+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
  exact ⟨modes,next,fibres,upper⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix.row_twelve_prefix_core
end UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix
