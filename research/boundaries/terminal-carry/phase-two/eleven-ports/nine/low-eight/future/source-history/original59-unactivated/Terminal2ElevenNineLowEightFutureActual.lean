import P196.W20ScalarT240.Terminal2ElevenNineLowSixthActual
import P196.W20ScalarT240.Terminal5TenSixEightSixthActual

namespace W20ScalarT240.Terminal2ElevenNineLowEightFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

/-- The original34 witnesses remain identical. The six new witnesses in
eight_future belong to the SAME phase5..10 rows, not another return profile. -/
structure FutureProfile (width : Nat) (rows : List (List Nat)) (base z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2) : Prop where
  prior : Terminal2ElevenNineLowSixth.ActualProfile width rows base z t
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4
  eight_future : (Q rows base 5).getD 4 0=8 →
    ∃ s : Nat, ∃ E5 F6 G7 H8 I9 J10 : Fin 2,
      Terminal5TenSixEightSixth.ActualProfile width rows base s
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
          l5 l6 l7 l8 l9 l10 E5 F6 G7 H8 I9 J10

theorem profile_eight_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z t : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2)
    (old : Terminal2ElevenNineLowSixth.ActualProfile width rows base z t
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E2 E3 E4) :
    FutureProfile width rows base z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  refine ⟨old,?_⟩
  intro eight
  have same : Terminal5TenSixLowFifth.ActualProfile width rows base 8
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 := by
    simpa only [eight] using old.low_fifth
  exact Terminal5TenSixEightSixth.profile_eight_sixth width rows hc base hb
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 same

theorem caps_phase2_eleven_nine_low_eight_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 2).take 4=[3,9,11,9])
    (return5 : (Q rows base 11).take 3=[1,7,5]) :
    ∃ b c d B C D : Fin 2, ∃ z t : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E2 E3 E4 : Fin 2,
      FutureProfile width rows base z t b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A2 A3 A4 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E2 E3 E4 := by
  obtain ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,old⟩ :=
    Terminal2ElevenNineLowSixth.caps_phase2_eleven_nine_low_sixth_profile
      width rows hc base hb entry return5
  exact ⟨b,c,d,B,C,D,z,t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E2,E3,E4,
    profile_eight_future width rows hc base hb z t
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 E2 E3 E4 old⟩

#print axioms profile_eight_future
#print axioms caps_phase2_eleven_nine_low_eight_future_profile
end W20ScalarT240.Terminal2ElevenNineLowEightFuture
