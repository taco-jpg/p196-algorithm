import P196.W20ScalarT240.Terminal73TwelveFourClosedActual

namespace W20ScalarT240.Terminal73TwelveEightResearch
set_option autoImplicit false

/-- Outstanding research statement only; no proof or acceptance is asserted. -/
def FifthCandidates : Prop :=
  ∀ (width : Nat) (rows : List (List Nat)), capsB width rows=true →
    ∀ base : Nat, (base=0 ∨ base=80 ∨ base=160) →
    (rows.getD (base+73) []).take 4=[11,12,12,8] →
    (rows.getD (base+73) []).getD 4 0∈[9,14]

/-- Outstanding conditional exclusion, including the small-width boundary. -/
def FourteenExcluded : Prop :=
  ∀ (width : Nat) (rows : List (List Nat)), capsB width rows=true →
    ∀ base : Nat, (base=0 ∨ base=80 ∨ base=160) →
    (rows.getD (base+73) []).take 5=[11,12,12,8,14] → False

end W20ScalarT240.Terminal73TwelveEightResearch
