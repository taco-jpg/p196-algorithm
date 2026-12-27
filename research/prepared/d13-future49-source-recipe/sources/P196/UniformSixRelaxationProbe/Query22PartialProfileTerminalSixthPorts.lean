import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules
import P196.UniformSixRelaxationProbe.Query22ThirdLapPartialProfile

/-! Public same-array terminal ports extracted from the existing M16
third-lap source. The scalar proof, port structure and complete physical-law
proof body are retained literally. Only the generic theorem visibility/name
and this independent namespace change. No M16 premise is required. -/
namespace UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem terminal_sixth_funnel
    (x j y k h z l : Nat) (_bx : x≤11) (_bj : j≤1)
    (_bk : k≤1) (_bh : h≤1) (_bl : l≤1)
    (low29 : 1=(x+j)/10)
    (step29 : y=(x+j)%10+x%10)
    (low30 : k=(y+h)/10)
    (step30 : z=(15+k)%10+(y+1)%10)
    (low31 : 1=(z+l)/10) :
    x=11 ∧ j=1 ∧ y=3 ∧ k=0 ∧ z=9 ∧ l=1 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have j1 : j=1 := by omega
    have y9 : y=9 := by rw [nine,j1] at step29; omega
    rw [y9] at step30
    omega
  · have large : 10≤x := by omega
    have linear : y+20=2*x+j := by omega
    have small : y≤3 := by omega
    have k0 : k=0 := by omega
    have next : z=y+6 := by omega
    refine ⟨?_,?_,?_,k0,?_,?_⟩ <;> omega

structure TerminalPorts (A L H : Nat → Nat → Nat) : Prop where
  high296 : H 29 6=0
  high306 : H 30 6=1
  coefficient297 : A 29 7=11
  inlet297 : L 29 7=1
  coefficient307 : A 30 7=3
  inlet306 : L 30 6=0
  coefficient316 : A 31 6=9
  inlet316 : L 31 6=1

theorem partial_profile_terminal_sixth_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (bound : A 29 7≤11) : TerminalPorts A L H := by
  have a296 : A 29 6=7 := third.middle_sixth.2.2.1
  have l296 : L 29 6=1 := third.middle_sixth.2.2.2.1
  have a306 : A 30 6=15 := third.middle_sixth.2.2.2.2
  have l315 : L 31 5=1 := third.middle_fifth.2.2.2.2.2.1
  have high296 : H 29 6=(A 29 6+H 29 5)/10 :=
    r.high 29 (by decide) 6 (by decide) (by decide)
  have b295 := (r.bounds 29 (by decide) 5).2.2
  have h296 : H 29 6=0 := by rw [a296] at high296; omega
  have high306 : H 30 6=(A 30 6+H 30 5)/10 :=
    r.high 30 (by decide) 6 (by decide) (by decide)
  have b305 := (r.bounds 30 (by decide) 5).2.2
  have h306 : H 30 6=1 := by rw [a306] at high306; omega
  have low296 : L 29 6=(A 29 7+L 29 7)/10 :=
    r.low 29 (by decide) 6 (by decide) (by decide)
  have odd297 : A 30 7=(A 29 7+L 29 7)%10+(A 29 7+H 29 6)%10 :=
    r.odd 29 (by decide) (by decide) 7 (by decide) (by decide)
  have low306 : L 30 6=(A 30 7+L 30 7)/10 :=
    r.low 30 (by decide) 6 (by decide) (by decide)
  have even306 : A 31 6=(A 30 6+L 30 6)%10+(A 30 7+H 30 6)%10 :=
    r.even 30 (by decide) (by decide) 6 (by decide) (by decide)
  have low315 : L 31 5=(A 31 6+L 31 6)/10 :=
    r.low 31 (by decide) 5 (by decide) (by decide)
  have result := terminal_sixth_funnel
    (A 29 7) (L 29 7) (A 30 7) (L 30 6) (L 30 7) (A 31 6) (L 31 6)
    bound (r.bounds 29 (by decide) 7).2.1
    (r.bounds 30 (by decide) 6).2.1 (r.bounds 30 (by decide) 7).2.1
    (r.bounds 31 (by decide) 6).2.1
    (by simpa only [l296] using low296)
    (by simpa only [h296,Nat.add_zero] using odd297)
    low306
    (by simpa only [a306,h306] using even306)
    (by simpa only [l315] using low315)
  exact ⟨h296,h306,result.1,result.2.1,result.2.2.1,
    result.2.2.2.1,result.2.2.2.2.1,result.2.2.2.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts.partial_profile_terminal_sixth_ports
end UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts
