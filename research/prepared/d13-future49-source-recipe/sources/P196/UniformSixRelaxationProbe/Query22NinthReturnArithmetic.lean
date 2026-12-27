import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules

/-! Public scalar reuse for a same-array ninth return.
The three theorem statements and proof bodies are copied from the recorded
M16 sources. Only their private visibility and independent namespace change.
The complete five-family predicate is copied unchanged. -/
namespace UniformSixRelaxationProbe.Query22NinthReturnArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem row26_ninth (g k q e : Nat)
    (_bitg : g≤1) (_bitk : k≤1) (_boundq : q≤18) (_bite : e≤1)
    (_low : k=(q+e)/10)
    (_step : 9=(2+9*g+k)%10+(q+g)%10) :
    q=7+9*k := by
  have band : 10*k≤q+e ∧ q+e≤10*k+9 := by omega
  clear _low
  have gs : g=0 ∨ g=1 := by omega
  have ks : k=0 ∨ k=1 := by omega
  rcases gs with gzero | gone <;> rcases ks with kzero | kone <;> omega

theorem row25_ninth (g k x e c : Nat)
    (_bitg : g≤1) (_bitk : k≤1) (_boundx : x≤18) (_bite : e≤1)
    (_carry : c+g=1) (_low : c=(x+e)/10)
    (_step : 7+9*k=(x+e)%10+(x+1)%10) :
    x+10*g=13+4*k ∧ e=k := by
  have band : 10*c≤x+e ∧ x+e≤10*c+9 := by omega
  clear _low
  have gs : g=0 ∨ g=1 := by omega
  have ks : k=0 ∨ k=1 := by omega
  rcases gs with gzero | gone
  · have cone : c=1 := by omega
    have lower : 9≤x := by omega
    by_cases nine : x=9
    · have eone : e=1 := by omega
      rw [nine,eone] at _step
      omega
    · have large : 10≤x := by omega
      have first : (x+e)%10+10=x+e := by omega
      have second : (x+1)%10+10=x+1 := by omega
      have balance : 2*x+e=26+9*k := by omega
      rcases ks with kzero | kone <;> constructor <;> omega
  · have czero : c=0 := by omega
    have upper : x≤9 := by omega
    by_cases nine : x=9
    · have ezero : e=0 := by omega
      rw [nine,ezero] at _step
      omega
    · have small : x≤8 := by omega
      have first : (x+e)%10=x+e := Nat.mod_eq_of_lt (by omega)
      have second : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      rw [first,second] at _step
      rcases ks with kzero | kone <;> constructor <;> omega

theorem eighth_funnel (x e d f y v : Nat)
    (_bx : x≤18) (_be : e≤1) (_bd : d≤1) (_bf : f≤1)
    (_low : 1=(x+e)/10)
    (_odd : y=(x+e)%10+(x+1)%10)
    (_even : v=3+d+y%10)
    (_nextlow : 1=(v+f)/10) :
    y+19=2*x+e ∧
    ((x=12 ∧ y=5+e ∧ v=8+d+e ∧ 2≤d+e+f) ∨
     (x=13 ∧ y=7+e ∧ v=10+d+e) ∨
     (x=14 ∧ e=0 ∧ y=9 ∧ v=12+d) ∨
     (x=17 ∧ y=15+e ∧ v=8+d+e ∧ 2≤d+e+f) ∨
     (x=18 ∧ y=17+e ∧ v=10+d+e)) := by
  have band : 10≤x+e ∧ x+e≤19 := by omega
  have nextband : 10≤v+f ∧ v+f≤19 := by omega
  clear _low _nextlow
  have lower9 : 9≤x := by omega
  have not_nine : x≠9 := by
    intro nine
    have eone : e=1 := by omega
    rw [nine,eone] at _odd
    have yzero : y=0 := by omega
    rw [yzero] at _even
    omega
  have lower10 : 10≤x := by omega
  have first : (x+e)%10+10=x+e := by omega
  have second : (x+1)%10+10=x+1 := by omega
  have form : y+19=2*x+e := by omega
  have upper : y≤18 := by omega
  refine ⟨form,?_⟩
  by_cases small : y<10
  · have remainder : y%10=y := Nat.mod_eq_of_lt small
    rw [remainder] at _even
    have range : 12≤x ∧ x≤14 := by omega
    by_cases twelve : x=12
    · exact Or.inl ⟨twelve,by omega,by omega,by omega⟩
    · by_cases thirteen : x=13
      · exact Or.inr (Or.inl ⟨thirteen,by omega,by omega⟩)
      · have fourteen : x=14 := by omega
        have ezero : e=0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨fourteen,ezero,by omega,by omega⟩))
  · have remainder : y%10+10=y := by omega
    have range : 17≤x ∧ x≤18 := by omega
    by_cases seventeen : x=17
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨seventeen,by omega,by omega,by omega⟩)))
    · have eighteen : x=18 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨eighteen,by omega,by omega⟩)))

def EighthFunnelCases (A L : Nat → Nat → Nat) : Prop :=
  (A 29 8=12 ∧ A 30 8=5+L 29 8 ∧
    A 31 7=8+L 30 7+L 29 8 ∧ 2≤L 30 7+L 29 8+L 31 7) ∨
  (A 29 8=13 ∧ A 30 8=7+L 29 8 ∧
    A 31 7=10+L 30 7+L 29 8) ∨
  (A 29 8=14 ∧ L 29 8=0 ∧ A 30 8=9 ∧ A 31 7=12+L 30 7) ∨
  (A 29 8=17 ∧ A 30 8=15+L 29 8 ∧
    A 31 7=8+L 30 7+L 29 8 ∧ 2≤L 30 7+L 29 8+L 31 7) ∨
  (A 29 8=18 ∧ A 30 8=17+L 29 8 ∧
    A 31 7=10+L 30 7+L 29 8)

#print axioms UniformSixRelaxationProbe.Query22NinthReturnArithmetic.row26_ninth
#print axioms UniformSixRelaxationProbe.Query22NinthReturnArithmetic.row25_ninth
#print axioms UniformSixRelaxationProbe.Query22NinthReturnArithmetic.eighth_funnel
end UniformSixRelaxationProbe.Query22NinthReturnArithmetic
