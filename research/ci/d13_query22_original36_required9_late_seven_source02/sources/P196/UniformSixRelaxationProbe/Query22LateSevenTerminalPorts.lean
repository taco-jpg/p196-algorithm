import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile

/-! Exact public extraction of the existing late-seven terminal theorem.
The original structure and statement are unchanged. Four numeric index
specializations are explicit so arithmetic tactics share the same atoms.
The import closure does not require an M15-specific predecessor. -/
namespace UniformSixRelaxationProbe.Query22LateSevenTerminalPorts
open Query22ThirdObservedLapTenthRules Query22C0SeventeenOneLateTailProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure SevenTerminalPorts (A L : Nat → Nat → Nat) : Prop where
  coefficient276 : A 27 6=6
  inlet276 : L 27 6=1
  coefficient286 : A 28 6=14
  inlet285 : L 28 5=1
  lower277 : 9≤A 27 7

theorem late_seven_terminal_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (late : LateRowsProfile A L H)
    (seven : LateSevenRows A L) : SevenTerminalPorts A L := by
  have a266 : A 26 6=5 := seven.2.2.2.2.2.2.2.2.2
  have right : L 28 4=0 := seven.2.2.1
  have a275 : A 27 5=11 := by
    have eq := late.third.left_fifth.2.2.2.1
    omega
  have l275 : L 27 5=0 := by
    have eq := late.third.left_fifth.2.2.2.2.1
    omega
  have a285 : A 28 5=2 := by
    have eq := late.third.left_fifth.2.2.2.2.2
    omega
  have a295 : A 29 5=7 := late.third.middle_fifth.1
  have h266 : H 26 6=0 := by
    have eq : H 26 6=(A 26 6+H 26 5)/10 :=
      r.high 26 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 26 (by decide) 5).2.2
    omega
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have rem266 : (5+L 26 6)%10=5+L 26 6 := Nat.mod_eq_of_lt (by omega)
  rw [a266,h266,Nat.add_zero,rem266] at even266
  have lower276 : 5≤A 27 6 := by omega
  have low275 : L 27 5=(A 27 6+L 27 6)/10 :=
    r.low 27 (by decide) 5 (by decide) (by decide)
  have small276 : A 27 6+L 27 6<10 := by omega
  have h275 : H 27 5=1 := by
    have eq : H 27 5=(A 27 5+H 27 4)/10 :=
      r.high 27 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 27 (by decide) 4).2.2
    omega
  have h285 : H 28 5=0 := by
    have eq : H 28 5=(A 28 5+H 28 4)/10 :=
      r.high 28 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 28 (by decide) 4).2.2
    omega
  have odd276 : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
    r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
  have low285 : L 28 5=(A 28 6+L 28 6)/10 :=
    r.low 28 (by decide) 5 (by decide) (by decide)
  have even285 : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
    r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
  have bit285 := (r.bounds 28 (by decide) 5).2.1
  have bit286 := (r.bounds 28 (by decide) 6).2.1
  have rem285 : (2+L 28 5)%10=2+L 28 5 := Nat.mod_eq_of_lt (by omega)
  rw [a295,a285,h285,Nat.add_zero,rem285] at even285
  have upper276 : A 27 6≤8 := by
    by_cases nine : A 27 6=9
    · have zero : L 27 6=0 := by omega
      have next : A 28 6=9 := by
        simpa only [nine,zero,h275] using odd276
      rw [next] at even285
      change 7=2+L 28 5+9 at even285
      omega
    · omega
  have remLow : (A 27 6+L 27 6)%10=A 27 6+L 27 6 :=
    Nat.mod_eq_of_lt small276
  have remHigh : (A 27 6+1)%10=A 27 6+1 := Nat.mod_eq_of_lt (by omega)
  rw [h275,remLow,remHigh] at odd276
  have bit276 := (r.bounds 27 (by decide) 6).2.1
  have range286 : 11≤A 28 6 ∧ A 28 6≤18 := by constructor <;> omega
  have one285 : L 28 5=1 := by omega
  have next : A 28 6=14 := by omega
  have a276 : A 27 6=6 := by omega
  have l276 : L 27 6=1 := by omega
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have lower277 : 9≤A 27 7 := by omega
  exact ⟨a276,l276,next,one285,lower277⟩


#print axioms UniformSixRelaxationProbe.Query22LateSevenTerminalPorts.late_seven_terminal_ports
end UniformSixRelaxationProbe.Query22LateSevenTerminalPorts
