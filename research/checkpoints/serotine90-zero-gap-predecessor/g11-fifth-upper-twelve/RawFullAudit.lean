import P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 5 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 13) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧ carry u (L - 5) = 0 :=
  thirteen_output_reverse_zero s q u J K L hq hu hK hHistory hPorts hU4

example
    (u : Nat → Nat) (L g4 : Nat)
    (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hF : TenElevenFifthResult u L 11 g4)
    (hNo : u 4 = 13 → carry u (L - 5) = 0) :
    TenElevenFifthResult u L 11 g4 ∧
    (u 4 = 13 → carry u (L - 5) = 0) ∧ g4 ≤ 12 :=
  physical_eleven_fifth_upper_twelve u L g4 hu hcU hcV hF hNo

#print axioms P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve.thirteen_output_reverse_zero
#print axioms P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve.physical_eleven_fifth_upper_twelve
