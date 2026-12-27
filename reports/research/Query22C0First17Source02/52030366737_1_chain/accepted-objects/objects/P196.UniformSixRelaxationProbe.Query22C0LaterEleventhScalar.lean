import Lean

/-! Necessary depth-eleven preimages of the C0 late ninth-tail profile.
These implications retain the actual bit b and both later modes.
Array adapters must supply every displayed recurrence and boundary law.
No realization, temporal periodicity, or converse assertion is made. -/
namespace UniformSixRelaxationProbe.Query22C0LaterEleventhScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have rem : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem remainder_one (n : Nat) (lower : 10≤n)
    (upper : n≤19) : n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

/-- v=A12,10 is 1 or 10; k=L12,10, n=A12,11, t=L12,11.
For these two v values H12,10=v/10 follows from the ordinary bit bound.
The low equation is an explicit extra depth-ten boundary law. -/
theorem later_twelve_modes (b v k n t : Nat)
    (bitb : b≤1) (shape : v=1 ∨ v=10)
    (bitk : k≤1) (bitt : t≤1) (boundn : n≤18)
    (low : k=(n+t)/10)
    (step : 7+b=(v+k)%10+(n+v/10)%10) :
    (k=0 ∧ n=6+b) ∨ (k=1 ∧ n=15+b) := by
  obtain ⟨lower,upper⟩ := decimal_band (n+t) k low
  clear low
  have oneDiv : (1 : Nat)/10=0 := by decide
  have tenDiv : (10 : Nat)/10=1 := by decide
  have firstOne : (1+k)%10=1+k := Nat.mod_eq_of_lt (by omega)
  have firstTen : (10+k)%10=k := by
    clear step
    omega
  have notNine : n≠9 := by
    intro nine
    rcases shape with one | ten
    · have eq : 7+b=1+k+9 := by
        simpa only [one,nine,oneDiv,firstOne] using step
      omega
    · have eq : 7+b=k := by
        simpa only [ten,nine,tenDiv,firstTen,Nat.add_zero] using step
      omega
  by_cases small : n≤8
  · have kzero : k=0 := by omega
    have rem : n%10=n := Nat.mod_eq_of_lt (by omega)
    have remNext : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    have linear : 7+b=1+k+n := by
      rcases shape with one | ten
      · simpa only [one,oneDiv,firstOne,Nat.add_zero,rem] using step
      · have eq : 7+b=k+(n+1) := by
          simpa only [ten,tenDiv,firstTen,remNext] using step
        omega
    exact Or.inl ⟨kzero,by omega⟩
  · have large : 10≤n := by omega
    have kone : k=1 := by omega
    have rem : n%10+10=n := remainder_one n large (by omega)
    have remNext : (n+1)%10+10=n+1 :=
      remainder_one (n+1) (by omega) (by omega)
    have linear : 7+b+9=k+n := by
      rcases shape with one | ten
      · have eq : 7+b=1+k+n%10 := by
          simpa only [one,oneDiv,firstOne,Nat.add_zero] using step
        omega
      · have eq : 7+b=k+(n+1)%10 := by
          simpa only [ten,tenDiv,firstTen] using step
        omega
    exact Or.inr ⟨kone,by omega⟩

/-- Earlier preimages for SixProfile, with A11,10=5,
L11,10=0 and H11,10=0. Here u=A11,11 and j=L11,11. -/
theorem six_preimages (b k n u j : Nat)
    (bitb : b≤1) (bitj : j≤1)
    (mode : (k=0 ∧ n=6+b) ∨ (k=1 ∧ n=15+b))
    (low : 0=(u+j)/10)
    (step : n=(u+j)%10+u%10) :
    (k=0 ∧ u=3 ∧ j=b ∧ n=6+b) ∨
    (k=1 ∧ u=7+b ∧ j+b=1 ∧ n=15+b) := by
  obtain ⟨_lower,upper⟩ := decimal_band (u+j) 0 low
  clear low
  have sumSmall : u+j<10 := by omega
  have uSmall : u<10 := by omega
  rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt uSmall] at step
  rcases mode with ⟨kzero,nform⟩ | ⟨kone,nform⟩
  · exact Or.inl ⟨kzero,by omega,by omega,nform⟩
  · exact Or.inr ⟨kone,by omega,by omega,nform⟩

/-- Earlier preimages for the A11,10=10 EightProfile arm,
with L11,10=1 and H11,10=1. In particular u is at least 12. -/
theorem ten_preimages (b k n u j : Nat)
    (bitb : b≤1) (bitj : j≤1) (boundu : u≤18)
    (mode : (k=0 ∧ n=6+b) ∨ (k=1 ∧ n=15+b))
    (low : 1=(u+j)/10)
    (step : n=(u+j)%10+(u+1)%10) :
    (k=0 ∧ u=12+b ∧ j+b=1 ∧ n=6+b) ∨
    (k=1 ∧ u=17 ∧ j=b ∧ n=15+b) := by
  obtain ⟨lower,upper⟩ := decimal_band (u+j) 1 low
  clear low
  by_cases nine : u=9
  · have jone : j=1 := by omega
    have nzero : n=0 := by simpa only [nine,jone] using step
    rcases mode with ⟨_k,nform⟩ | ⟨_k,nform⟩ <;> omega
  · have large : 10≤u := by omega
    have sumRem : (u+j)%10+10=u+j :=
      remainder_one (u+j) (by omega) (by omega)
    have nextRem : (u+1)%10+10=u+1 :=
      remainder_one (u+1) (by omega) (by omega)
    have linear : n+19=2*u+j := by omega
    clear step sumRem nextRem
    rcases mode with ⟨kzero,nform⟩ | ⟨kone,nform⟩
    · exact Or.inl ⟨kzero,by omega,by omega,nform⟩
    · exact Or.inr ⟨kone,by omega,by omega,nform⟩

/-- Earlier preimages for the A11,10=15 EightProfile arm,
with L11,10=0 and H11,10=1. -/
theorem fifteen_preimages (b k n u j : Nat)
    (bitb : b≤1) (bitj : j≤1)
    (mode : (k=0 ∧ n=6+b) ∨ (k=1 ∧ n=15+b))
    (low : 0=(u+j)/10)
    (step : n=(u+j)%10+(u+1)%10) :
    (k=0 ∧ u=2+b ∧ j+b=1 ∧ n=6+b) ∨
    (k=1 ∧ u=7 ∧ j=b ∧ n=15+b) := by
  obtain ⟨_lower,upper⟩ := decimal_band (u+j) 0 low
  clear low
  by_cases nine : u=9
  · have jzero : j=0 := by omega
    have nnine : n=9 := by simpa only [nine,jzero] using step
    rcases mode with ⟨_k,nform⟩ | ⟨_k,nform⟩ <;> omega
  · have sumSmall : u+j<10 := by omega
    have nextSmall : u+1<10 := by omega
    rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt nextSmall] at step
    rcases mode with ⟨kzero,nform⟩ | ⟨kone,nform⟩
    · exact Or.inl ⟨kzero,by omega,by omega,nform⟩
    · exact Or.inr ⟨kone,by omega,by omega,nform⟩

#print axioms UniformSixRelaxationProbe.Query22C0LaterEleventhScalar.later_twelve_modes
#print axioms UniformSixRelaxationProbe.Query22C0LaterEleventhScalar.six_preimages
#print axioms UniformSixRelaxationProbe.Query22C0LaterEleventhScalar.ten_preimages
#print axioms UniformSixRelaxationProbe.Query22C0LaterEleventhScalar.fifteen_preimages
end UniformSixRelaxationProbe.Query22C0LaterEleventhScalar
