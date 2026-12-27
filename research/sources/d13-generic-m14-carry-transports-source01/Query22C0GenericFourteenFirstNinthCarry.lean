import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward

/-! The first row26 ninth carry is one for the whole retained M14 return.
The positive second-carry case reuses the shared backward theorem.
The zero second-carry case contradicts the retained small row27 coefficient. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenNinthReturn
open Query22C0GenericFourteenRowTwentyFour Query22C0GenericFourteenPositiveNinthBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem earlier_thirteen_modes (z e v k h : Nat)
    (bz : z=5 ∨ z=14) (be : e≤1) (bv : v≤18) (bk : k≤1)
    (high : h=z/10) (low : e=(v+k)/10)
    (step : 13=(z+e)%10+(v+h)%10) :
    (e=0 ∧ v=8) ∨ (e=1 ∧ v=17) := by
  rcases bz with five | fourteen
  · subst z
    have hzero : h=0 := by simpa only using high
    rw [hzero,Nat.add_zero] at step
    by_cases zero : e=0
    · have small : v≤9 := by rw [zero] at low; omega
      rw [zero] at step
      exact Or.inl ⟨zero,by omega⟩
    · have one : e=1 := by omega
      have lower : 9≤v := by rw [one] at low; omega
      rw [one] at step
      exact Or.inr ⟨one,by omega⟩
  · subst z
    have hone : h=1 := by simpa only using high
    rw [hone] at step
    by_cases zero : e=0
    · have small : v≤9 := by rw [zero] at low; omega
      rw [zero] at step
      exact Or.inl ⟨zero,by omega⟩
    · have one : e=1 := by omega
      have lower : 9≤v := by rw [one] at low; omega
      rw [one] at step
      exact Or.inr ⟨one,by omega⟩

private theorem large_predecessor_not_small_next (x e y j u n : Nat)
    (lower : 7≤x) (be : e≤1) (bj : j≤1) (bu : u≤1)
    (small : x+e≤9)
    (odd : y=(x+e)%10+(x+1)%10)
    (low : u=(y+j)/10)
    (step : n=(7+u)%10+y%10)
    (upper : n≤9) : False := by
  have remSeven : (7+u)%10=7+u := Nat.mod_eq_of_lt (by omega)
  rw [remSeven] at step
  by_cases nine : x=9
  · have zero : e=0 := by omega
    have ynine : y=9 := by simpa only [nine,zero] using odd
    rw [ynine] at step
    omega
  · have xsmall : x≤8 := by omega
    have remLow : (x+e)%10=x+e := Nat.mod_eq_of_lt (by omega)
    have remHigh : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [remLow,remHigh] at odd
    have range : 15≤y ∧ y≤18 := by constructor <;> omega
    have one : u=1 := by omega
    have remY : y%10+10=y := by omega
    rw [one] at step
    omega

theorem fourteen_first_ninth_carry_one {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthReturnProfile A L H) :
    L 26 7=1 := by
  have ba := (r.bounds 26 (by decide) 7).2.1
  by_cases aone : L 26 7=1
  · exact aone
  · have azero : L 26 7=0 := by omega
    have bb := (r.bounds 26 (by decide) 8).2.1
    have bzero : L 26 8=0 := by
      by_cases bone : L 26 8=1
      · have back := fourteen_positive_ninth_backward_core r p bone
        have forced := back.inlet267
        omega
      · omega
    have row24 := fourteen_row_twenty_four_core r p.original.original
    have modes : A 24 9=5 ∨ A 24 9=14 := by
      rcases row24.modes with small | large
      · exact small.2
      · have forced := large.1
        omega
    have a259 : A 25 9=13 := by
      have relation := p.step259
      omega
    have l259 : L 25 9=0 := by simpa only [bzero] using p.inlet259
    have high259 : H 25 9=(A 25 9+H 25 8)/10 :=
      r.high 25 (by decide) 9 (by decide) (by decide)
    have h259 : H 25 9=1 := by simpa only [a259,p.high258] using high259
    have high249 : H 24 9=(A 24 9+H 24 8)/10 :=
      r.high 24 (by decide) 9 (by decide) (by decide)
    have h249 : H 24 9=A 24 9/10 := by
      simpa only [row24.high248,Nat.add_zero] using high249
    have low249 : L 24 9=(A 24 10+L 24 10)/10 :=
      r.low 24 (by decide) 9 (by decide) (by decide)
    have even249 : A 25 9=(A 24 9+L 24 9)%10+(A 24 10+H 24 9)%10 :=
      r.even 24 (by decide) (by decide) 9 (by decide) (by decide)
    have bit2410 := (r.bounds 24 (by decide) 10).2.1
    have pre := earlier_thirteen_modes
      (A 24 9) (L 24 9) (A 24 10) (L 24 10) (H 24 9)
      modes (r.bounds 24 (by decide) 9).2.1
      (r.bounds 24 (by decide) 10).1 bit2410 h249 low249
      (by simpa only [a259] using even249)
    have even2410 : A 25 10=(A 24 10+L 24 10)%10+(A 24 11+H 24 10)%10 :=
      r.even 24 (by decide) (by decide) 10 (by decide) (by decide)
    have lower2510 : 7≤A 25 10 := by
      rcases pre with eight | seventeen
      · have rem : (8+L 24 10)%10=8+L 24 10 := Nat.mod_eq_of_lt (by omega)
        rw [eight.2,rem] at even2410
        omega
      · have rem : (17+L 24 10)%10=7+L 24 10 := by omega
        rw [seventeen.2,rem] at even2410
        omega
    have low259 : L 25 9=(A 25 10+L 25 10)/10 :=
      r.low 25 (by decide) 9 (by decide) (by decide)
    have small2510 : A 25 10+L 25 10≤9 := by rw [l259] at low259; omega
    have odd2510 : A 26 10=(A 25 10+L 25 10)%10+(A 25 10+H 25 9)%10 :=
      r.odd 25 (by decide) (by decide) 10 (by decide) (by decide)
    have low269 : L 26 9=(A 26 10+L 26 10)/10 :=
      r.low 26 (by decide) 9 (by decide) (by decide)
    have even269 : A 27 9=(A 26 9+L 26 9)%10+(A 26 10+H 26 9)%10 :=
      r.even 26 (by decide) (by decide) 9 (by decide) (by decide)
    have a269 : A 26 9=7 := by simpa only [bzero] using p.coefficient269
    have h269 : H 26 9=0 := by simpa only [bzero] using p.high269
    have impossible := large_predecessor_not_small_next
      (A 25 10) (L 25 10) (A 26 10) (L 26 10) (L 26 9) (A 27 9)
      lower2510 (r.bounds 25 (by decide) 10).2.1
      (r.bounds 26 (by decide) 10).2.1 (r.bounds 26 (by decide) 9).2.1
      small2510 (by simpa only [h259] using odd2510) low269
      (by simpa only [a269,h269,Nat.add_zero] using even269)
      (by have bound := p.small279; omega)
    exact False.elim impossible

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry.fourteen_first_ninth_carry_one
end UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry
