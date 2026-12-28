import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge
import P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts

/-! Actual backward restrictions from the M13 zero-arm third-lap return.
The existing generic late-seven terminal proof is reused literally.
Every new equation uses the same retained arrays and Rules. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn
open Query22ThirdObservedLapTenthRules Query22C0ThirteenZeroLateBridge
open Query22LateSevenTerminalPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem lower_return_modes (q j k : Nat)
    (bq : q≤18) (bj : j≤1) (bk : k≤1)
    (low : k=(q+j)/10) (step : 6=(5+k)%10+q%10) :
    (q=1 ∧ k=0) ∨ (q=10 ∧ k=1) := by
  by_cases zero : k=0
  · have small : q≤9 := by omega
    have rem : q%10=q := Nat.mod_eq_of_lt (by omega)
    rw [zero,rem] at step
    exact Or.inl ⟨by omega,zero⟩
  · have one : k=1 := by omega
    have lower : 9≤q := by omega
    by_cases nine : q=9
    · rw [one,nine] at step
      omega
    · have large : 10≤q := by omega
      have rem : q%10+10=q := by omega
      rw [one] at step
      exact Or.inr ⟨by omega,one⟩

private theorem upper_return_modes (q j k : Nat)
    (bq : q≤18) (bj : j≤1) (bk : k≤1)
    (low : k=(q+j)/10) (step : 7=(14+k)%10+(q+1)%10) :
    (q=2 ∧ k=0) ∨ (q=11 ∧ k=1) := by
  by_cases zero : k=0
  · have small : q≤9 := by omega
    by_cases nine : q=9
    · rw [zero,nine] at step
      omega
    · have rem : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      rw [zero,rem] at step
      exact Or.inl ⟨by omega,zero⟩
  · have one : k=1 := by omega
    have lower : 9≤q := by omega
    by_cases nine : q=9
    · rw [one,nine] at step
      omega
    · have large : 10≤q := by omega
      have rem : (q+1)%10+10=q+1 := by omega
      rw [one] at step
      exact Or.inr ⟨by omega,one⟩

private theorem ten_predecessor (q j k : Nat)
    (lower : 8≤q) (upper : q≤18) (bj : j≤1) (bk : k≤1)
    (low : k=(q+j)/10) (step : 10=(18+k)%10+(q+1)%10) :
    q=10 ∧ k=1 := by
  by_cases zero : k=0
  · have small : q≤9 := by omega
    by_cases nine : q=9
    · rw [zero,nine] at step
      omega
    · have eight : q=8 := by omega
      rw [zero,eight] at step
      omega
  · have one : k=1 := by omega
    have qlower : 9≤q := by omega
    by_cases nine : q=9
    · rw [one,nine] at step
      omega
    · have large : 10≤q := by omega
      have rem : (q+1)%10+10=q+1 := by omega
      rw [one] at step
      exact ⟨by omega,one⟩

structure ThirteenZeroReturnProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ThirteenZeroLateProfile A L H
  terminal : SevenTerminalPorts A L
  coefficient238 : A 23 8=5
  inlet238 : L 23 8=0
  coefficient248 : A 24 8=10
  inlet247 : L 24 7=1
  coefficient257 : A 25 7=10
  inlet257 : L 25 7=0
  coefficient267 : A 26 7=1
  inlet266 : L 26 6=0
  middle_options :
    (A 21 9=0 ∧ L 21 9=0 ∧ A 22 9=0 ∧ L 22 8=0) ∨
    (A 21 9=4 ∧ L 21 9=1 ∧ A 22 9=9 ∧ L 22 9=1 ∧ L 22 8=1)

theorem thirteen_zero_return_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : ThirteenZeroLateProfile A L H) :
    ThirteenZeroReturnProfile A L H := by
  have terminal := late_seven_terminal_ports r p.late p.seven
  rcases p.seven with ⟨a218,l218,right,a228,a237,l237,a247,a256,l256,a266⟩
  have a276 : A 27 6=6 := terminal.coefficient276
  have l276 : L 27 6=1 := terminal.inlet276
  have a286 : A 28 6=14 := terminal.coefficient286
  have lower277 : 9≤A 27 7 := terminal.lower277
  have a296 : A 29 6=7 := p.late.third.middle_sixth.2.2.1
  have b267 := (r.bounds 26 (by decide) 7).1
  have l267bit := (r.bounds 26 (by decide) 7).2.1
  have l266bit := (r.bounds 26 (by decide) 6).2.1
  have b287 := (r.bounds 28 (by decide) 7).1
  have l287bit := (r.bounds 28 (by decide) 7).2.1
  have l286bit := (r.bounds 28 (by decide) 6).2.1
  have l277bit := (r.bounds 27 (by decide) 7).2.1
  have b257 := (r.bounds 25 (by decide) 7).1
  have l257bit := (r.bounds 25 (by decide) 7).2.1
  have l238bit := (r.bounds 23 (by decide) 8).2.1
  have l228bit := (r.bounds 22 (by decide) 8).2.1
  have b248 := (r.bounds 24 (by decide) 8).1
  have l248bit := (r.bounds 24 (by decide) 8).2.1
  have l247bit := (r.bounds 24 (by decide) 7).2.1
  have b229 := (r.bounds 22 (by decide) 9).1
  have l229bit := (r.bounds 22 (by decide) 9).2.1
  have l219bit := (r.bounds 21 (by decide) 9).2.1

  have high266 : H 26 6=(A 26 6+H 26 5)/10 :=
    r.high 26 (by decide) 6 (by decide) (by decide)
  have h266 : H 26 6=0 := by
    have bit := (r.bounds 26 (by decide) 5).2.2
    rw [a266] at high266
    omega
  have low266 : L 26 6=(A 26 7+L 26 7)/10 :=
    r.low 26 (by decide) 6 (by decide) (by decide)
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have modes267 := lower_return_modes (A 26 7) (L 26 7) (L 26 6)
    b267 l267bit l266bit low266
    (by simpa only [a276,a266,h266,Nat.add_zero] using even266)
  have high286 : H 28 6=(A 28 6+H 28 5)/10 :=
    r.high 28 (by decide) 6 (by decide) (by decide)
  have h286 : H 28 6=1 := by
    have bit := (r.bounds 28 (by decide) 5).2.2
    rw [a286] at high286
    omega
  have low286 : L 28 6=(A 28 7+L 28 7)/10 :=
    r.low 28 (by decide) 6 (by decide) (by decide)
  have even286 : A 29 6=(A 28 6+L 28 6)%10+(A 28 7+H 28 6)%10 :=
    r.even 28 (by decide) (by decide) 6 (by decide) (by decide)
  have modes287 := upper_return_modes (A 28 7) (L 28 7) (L 28 6)
    b287 l287bit l286bit low286
    (by simpa only [a296,a286,h286] using even286)
  have high276 : H 27 6=(A 27 6+H 27 5)/10 :=
    r.high 27 (by decide) 6 (by decide) (by decide)
  have h276 : H 27 6=0 := by
    have bit := (r.bounds 27 (by decide) 5).2.2
    rw [a276] at high276
    omega
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  have odd277 : A 28 7=(A 27 7+L 27 7)%10+(A 27 7+H 27 6)%10 :=
    r.odd 27 (by decide) (by decide) 7 (by decide) (by decide)
  have high267 : H 26 7=(A 26 7+H 26 6)/10 :=
    r.high 26 (by decide) 7 (by decide) (by decide)
  have even267 : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
    r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have a267 : A 26 7=1 := by
    rcases modes267 with small | large
    · exact small.1
    · have ten : A 26 7=10 := large.1
      have h267 : H 26 7=1 := by simpa only [ten,h266] using high267
      have rem : (10+L 26 7)%10=L 26 7 := by omega
      have upper277 : A 27 7≤10 := by
        rw [ten,h267,rem] at even267
        have bound : (A 26 8+1)%10<10 := Nat.mod_lt _ (by decide)
        omega
      by_cases nine : A 27 7=9
      · have lone : L 27 7=1 := by rw [l276,nine] at low276; omega
        have next : A 28 7=9 := by simpa only [nine,lone,h276] using odd277
        rcases modes287 with small | large <;> omega
      · have ten277 : A 27 7=10 := by omega
        have next : A 28 7≤1 := by rw [ten277,h276] at odd277; omega
        rcases modes287 with small | large <;> omega
  have l266 : L 26 6=0 := by rw [a267] at low266; omega

  have high256 : H 25 6=(A 25 6+H 25 5)/10 :=
    r.high 25 (by decide) 6 (by decide) (by decide)
  have h256 : H 25 6=1 := by
    have bit := (r.bounds 25 (by decide) 5).2.2
    rw [a256] at high256
    omega
  have low256 : L 25 6=(A 25 7+L 25 7)/10 :=
    r.low 25 (by decide) 6 (by decide) (by decide)
  have lower257 : 9≤A 25 7 := by rw [l256] at low256; omega
  have odd257 : A 26 7=(A 25 7+L 25 7)%10+(A 25 7+H 25 6)%10 :=
    r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
  have ports257 : A 25 7=10 ∧ L 25 7=0 := by
    by_cases nine : A 25 7=9
    · have lone : L 25 7=1 := by omega
      rw [a267,nine,lone,h256] at odd257
      omega
    · have large : 10≤A 25 7 := by omega
      have remL : (A 25 7+L 25 7)%10+10=A 25 7+L 25 7 := by omega
      have remH : (A 25 7+1)%10+10=A 25 7+1 := by omega
      rw [a267,h256] at odd257
      exact ⟨by omega,by omega⟩
  have a257 : A 25 7=10 := ports257.1
  have l257 : L 25 7=0 := ports257.2
  have high236 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have h236 : H 23 6=0 := by
    have bit := (r.bounds 23 (by decide) 5).2.2
    rw [p.late.coefficient236] at high236
    omega
  have high237 : H 23 7=(A 23 7+H 23 6)/10 :=
    r.high 23 (by decide) 7 (by decide) (by decide)
  have h237 : H 23 7=0 := by simpa only [a237,h236] using high237
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 7).2.2
    rw [a228] at high228
    omega
  have even228 : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
    r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  have rem228 : (14+L 22 8)%10=4+L 22 8 := by omega
  rw [a228,h228,rem228] at even228
  have lower238 : 4≤A 23 8 := by omega
  have low237 : L 23 7=(A 23 8+L 23 8)/10 :=
    r.low 23 (by decide) 7 (by decide) (by decide)
  have small238 : A 23 8+L 23 8≤9 := by rw [l237] at low237; omega
  have odd238 : A 24 8=(A 23 8+L 23 8)%10+(A 23 8+H 23 7)%10 :=
    r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
  have rem238L : (A 23 8+L 23 8)%10=A 23 8+L 23 8 :=
    Nat.mod_eq_of_lt (by omega)
  have rem238H : A 23 8%10=A 23 8 := Nat.mod_eq_of_lt (by omega)
  have form248 : A 24 8=2*A 23 8+L 23 8 := by
    rw [h237,Nat.add_zero,rem238L,rem238H] at odd238
    omega
  have lower248 : 8≤A 24 8 := by omega
  have high247 : H 24 7=(A 24 7+H 24 6)/10 :=
    r.high 24 (by decide) 7 (by decide) (by decide)
  have h247 : H 24 7=1 := by
    have bit := (r.bounds 24 (by decide) 6).2.2
    rw [a247] at high247
    omega
  have low247 : L 24 7=(A 24 8+L 24 8)/10 :=
    r.low 24 (by decide) 7 (by decide) (by decide)
  have even247 : A 25 7=(A 24 7+L 24 7)%10+(A 24 8+H 24 7)%10 :=
    r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
  have back := ten_predecessor (A 24 8) (L 24 8) (L 24 7)
    lower248 b248 l248bit l247bit low247
    (by simpa only [a257,a247,h247] using even247)
  have a248 : A 24 8=10 := back.1
  have a238 : A 23 8=5 := by omega
  have l238 : L 23 8=0 := by omega

  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have modes229 :
      (A 22 9=0 ∧ L 22 8=0) ∨
      (A 22 9=9 ∧ L 22 9=1 ∧ L 22 8=1) := by
    by_cases zero : L 22 8=0
    · have small : A 22 9≤9 := by omega
      by_cases nine : A 22 9=9
      · rw [a238,zero,nine] at even228
        omega
      · have rem : (A 22 9+1)%10=A 22 9+1 := Nat.mod_eq_of_lt (by omega)
        rw [a238,zero,rem] at even228
        exact Or.inl ⟨by omega,zero⟩
    · have one : L 22 8=1 := by omega
      have lower : 9≤A 22 9 := by omega
      have rem : (A 22 9+1)%10+10=A 22 9+1 := by omega
      rw [a238,one] at even228
      have nine : A 22 9=9 := by omega
      have lone : L 22 9=1 := by omega
      exact Or.inr ⟨nine,lone,one⟩
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have small219 : A 21 9+L 21 9≤9 := by rw [l218] at low218; omega
  have odd219 : A 22 9=(A 21 9+L 21 9)%10+(A 21 9+H 21 8)%10 :=
    r.odd 21 (by decide) (by decide) 9 (by decide) (by decide)
  have rem219L : (A 21 9+L 21 9)%10=A 21 9+L 21 9 :=
    Nat.mod_eq_of_lt (by omega)
  have rem219H : A 21 9%10=A 21 9 := Nat.mod_eq_of_lt (by omega)
  have form229 : A 22 9=2*A 21 9+L 21 9 := by
    rw [p.high218,Nat.add_zero,rem219L,rem219H] at odd219
    omega
  have options :
      (A 21 9=0 ∧ L 21 9=0 ∧ A 22 9=0 ∧ L 22 8=0) ∨
      (A 21 9=4 ∧ L 21 9=1 ∧ A 22 9=9 ∧ L 22 9=1 ∧ L 22 8=1) := by
    rcases modes229 with zero | nine
    · exact Or.inl ⟨by omega,by omega,zero.1,zero.2⟩
    · exact Or.inr ⟨by omega,by omega,nine.1,nine.2.1,nine.2.2⟩
  exact ⟨p,terminal,a238,l238,a248,back.2,a257,l257,a267,l266,options⟩

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn.thirteen_zero_return_core
end UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn
