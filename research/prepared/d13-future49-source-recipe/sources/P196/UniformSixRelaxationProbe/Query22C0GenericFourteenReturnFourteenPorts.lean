import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn

/-! Generic M14 transport of the frozen branch source.
The numerical declarations and core proof bodies are preserved exactly.
The complete generic parent remains attached; native verification is pending. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenNinthReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem seven_next_modes (b u y j : Nat)
    (bb : b≤1) (bu : u≤1) (byy : y≤18) (bj : j≤1)
    (low : u=(y+j)/10)
    (step : 7=(7+9*b+u)%10+(y+b)%10) :
    (y=0 ∧ u=0) ∨ (b=1 ∧ y=9 ∧ u=1 ∧ j=1) := by
  by_cases bzero : b=0
  · have rem : (7+9*b+u)%10=7+u := by rw [bzero]; omega
    rw [rem,bzero,Nat.add_zero] at step
    have uzero : u=0 := by omega
    have small : y≤9 := by rw [uzero] at low; omega
    have remy : y%10=y := Nat.mod_eq_of_lt (by omega)
    rw [remy] at step
    exact Or.inl ⟨by omega,uzero⟩
  · have bone : b=1 := by omega
    have rem : (7+9*b+u)%10=6+u := by rw [bone]; omega
    rw [rem,bone] at step
    by_cases uzero : u=0
    · have small : y≤9 := by rw [uzero] at low; omega
      by_cases ynine : y=9
      · rw [ynine,uzero] at step
        omega
      · have remy : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
        rw [remy,uzero] at step
        exact Or.inl ⟨by omega,uzero⟩
    · have uone : u=1 := by omega
      have lower : 9≤y := by rw [uone] at low; omega
      have remy : (y+1)%10+10=y+1 := by omega
      have ynine : y=9 := by omega
      have jone : j=1 := by omega
      exact Or.inr ⟨bone,ynine,uone,jone⟩

private theorem zero_predecessor_modes (a b x e h : Nat)
    (ba : a≤1) (bb : b≤1) (bx : x≤18) (be : e≤1) (bh : h≤1)
    (complement : h+a=1) (low : b=(x+e)/10)
    (step : 0=(x+e)%10+(x+h)%10) :
    (a=1 ∧ b=0 ∧ x=0 ∧ e=0) ∨
    (a=0 ∧ b=1 ∧ x=9 ∧ e=1) ∨
    (a=1 ∧ b=1 ∧ x=10 ∧ e=0) := by
  by_cases bzero : b=0
  · have small : x+e≤9 := by rw [bzero] at low; omega
    have remL : (x+e)%10=x+e := Nat.mod_eq_of_lt (by omega)
    rw [remL] at step
    have xzero : x=0 := by omega
    have ezero : e=0 := by omega
    have remH : h%10=h := Nat.mod_eq_of_lt (by omega)
    rw [xzero,Nat.zero_add,remH] at step
    exact Or.inl ⟨by omega,bzero,xzero,ezero⟩
  · have bone : b=1 := by omega
    have lower : 9≤x := by rw [bone] at low; omega
    by_cases nine : x=9
    · have eone : e=1 := by omega
      have hone : h=1 := by
        by_cases zero : h=0
        · rw [nine,eone,zero] at step
          omega
        · omega
      exact Or.inr (Or.inl ⟨by omega,bone,nine,eone⟩)
    · have large : 10≤x := by omega
      have remL : (x+e)%10+10=x+e := by omega
      have remH : (x+h)%10+10=x+h := by omega
      exact Or.inr (Or.inr ⟨by omega,bone,by omega,by omega⟩)

private theorem nine_predecessor_modes (a x e h : Nat)
    (ba : a≤1) (bx : x≤18) (be : e≤1) (bh : h≤1)
    (complement : h+a=1) (low : 1=(x+e)/10)
    (step : 9=(x+e)%10+(x+h)%10) :
    (x=14 ∧ e=a) ∨ (a=1 ∧ x=9 ∧ e=1) := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have eone : e=1 := by omega
    have hzero : h=0 := by
      by_cases one : h=1
      · rw [nine,eone,one] at step
        omega
      · omega
    exact Or.inr ⟨by omega,nine,eone⟩
  · have large : 10≤x := by omega
    have remL : (x+e)%10+10=x+e := by omega
    have remH : (x+h)%10+10=x+h := by omega
    exact Or.inl ⟨by omega,by omega⟩

def FourteenReturnPredecessors (A L : Nat → Nat → Nat) : Prop :=
  (L 26 7=1 ∧ L 26 8=0 ∧ A 25 10=0 ∧ L 25 10=0 ∧
    A 26 10=0 ∧ L 26 9=0) ∨
  (L 26 7=0 ∧ L 26 8=1 ∧ A 25 10=9 ∧ L 25 10=1 ∧
    A 26 10=0 ∧ L 26 9=0) ∨
  (L 26 7=1 ∧ L 26 8=1 ∧ A 25 10=10 ∧ L 25 10=0 ∧
    A 26 10=0 ∧ L 26 9=0) ∨
  (L 26 8=1 ∧ A 25 10=14 ∧ L 25 10=L 26 7 ∧
    A 26 10=9 ∧ L 26 9=1 ∧ L 26 10=1) ∨
  (L 26 7=1 ∧ L 26 8=1 ∧ A 25 10=9 ∧ L 25 10=1 ∧
    A 26 10=9 ∧ L 26 9=1 ∧ L 26 10=1)

structure ReturnFourteenPorts (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthReturnProfile A L H
  selected : A 29 8=14
  coefficient279 : A 27 9=7
  inlet279 : L 27 9=0
  high279 : H 27 9=0
  high259 : H 25 9+L 26 7=1
  next_modes : (A 26 10=0 ∧ L 26 9=0) ∨
    (L 26 8=1 ∧ A 26 10=9 ∧ L 26 9=1 ∧ L 26 10=1)
  predecessors : FourteenReturnPredecessors A L

theorem fourteen_return_fourteen_ports_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthReturnProfile A L H)
    (selected : A 29 8=14) : ReturnFourteenPorts A L H := by
  have bit279 := (r.bounds 27 (by decide) 9).2.1
  have doubled := p.step279
  have same := p.same298
  have a279 : A 27 9=7 := by omega
  have l279 : L 27 9=0 := by omega
  have high279 : H 27 9=(A 27 9+H 27 8)/10 :=
    r.high 27 (by decide) 9 (by decide) (by decide)
  have h279 : H 27 9=0 := by
    simpa only [a279,p.original.high278] using high279
  have bit267 := (r.bounds 26 (by decide) 7).2.1
  have bit268 := (r.bounds 26 (by decide) 8).2.1
  have bit269 := (r.bounds 26 (by decide) 9).2.1
  have bound2610 := (r.bounds 26 (by decide) 10).1
  have bit2610 := (r.bounds 26 (by decide) 10).2.1
  have low269 : L 26 9=(A 26 10+L 26 10)/10 :=
    r.low 26 (by decide) 9 (by decide) (by decide)
  have even269 : A 27 9=(A 26 9+L 26 9)%10+(A 26 10+H 26 9)%10 :=
    r.even 26 (by decide) (by decide) 9 (by decide) (by decide)
  have modes := seven_next_modes (L 26 8) (L 26 9) (A 26 10) (L 26 10)
    bit268 bit269 bound2610 bit2610 low269
    (by simpa only [a279,p.coefficient269,p.high269] using even269)
  have high259 : H 25 9=(A 25 9+H 25 8)/10 :=
    r.high 25 (by decide) 9 (by decide) (by decide)
  have h259 : H 25 9+L 26 7=1 := by
    have relation := p.step259
    rw [p.high258] at high259
    by_cases zero : L 26 7=0
    · rw [zero] at relation
      omega
    · have one : L 26 7=1 := by omega
      rw [one] at relation
      omega
  have bound2510 := (r.bounds 25 (by decide) 10).1
  have bit2510 := (r.bounds 25 (by decide) 10).2.1
  have bh259 := (r.bounds 25 (by decide) 9).2.2
  have low259 : L 25 9=(A 25 10+L 25 10)/10 :=
    r.low 25 (by decide) 9 (by decide) (by decide)
  have odd2510 : A 26 10=(A 25 10+L 25 10)%10+(A 25 10+H 25 9)%10 :=
    r.odd 25 (by decide) (by decide) 10 (by decide) (by decide)
  have pre : FourteenReturnPredecessors A L := by
    rcases modes with zero | nine
    · have earlier := zero_predecessor_modes
        (L 26 7) (L 26 8) (A 25 10) (L 25 10) (H 25 9)
        bit267 bit268 bound2510 bit2510 bh259 h259
        (by simpa only [p.inlet259] using low259)
        (by simpa only [zero.1] using odd2510)
      rcases earlier with first | second | third
      · exact Or.inl ⟨first.1,first.2.1,first.2.2.1,first.2.2.2,zero.1,zero.2⟩
      · exact Or.inr (Or.inl
          ⟨second.1,second.2.1,second.2.2.1,second.2.2.2,zero.1,zero.2⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨third.1,third.2.1,third.2.2.1,third.2.2.2,zero.1,zero.2⟩))
    · have earlier := nine_predecessor_modes
        (L 26 7) (A 25 10) (L 25 10) (H 25 9)
        bit267 bound2510 bit2510 bh259 h259
        (by simpa only [p.inlet259,nine.1] using low259)
        (by simpa only [nine.2.1] using odd2510)
      rcases earlier with fourteen | exceptional
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨nine.1,fourteen.1,fourteen.2,nine.2.1,nine.2.2.1,nine.2.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨exceptional.1,nine.1,exceptional.2.1,exceptional.2.2,
            nine.2.1,nine.2.2.1,nine.2.2.2⟩)))
  exact ⟨p,selected,a279,l279,h279,h259,modes,pre⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts.fourteen_return_fourteen_ports_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts
