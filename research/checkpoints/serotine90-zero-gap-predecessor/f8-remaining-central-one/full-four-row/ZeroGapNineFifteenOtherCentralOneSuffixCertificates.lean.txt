import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven

/-! SOURCE_ONLY_NATIVE_PENDING.
Finite certificates and the complete SAME G/NG/NG/NG physical exclusion
for remaining central-one selectors011/101/111.
Starting lists preserve accepted842 cut18/cut19 in their exact original order.
The accepted initial stack, prefix certificates, nine-loop certificate and
physical transfer are reused as actual imported kernel constants.
The central contradiction uses only the meeting p-carry cuts.
No arbitrary earlier clock or actual196 exclusion is asserted here. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

private def afterFour : List StackState := [
  ⟨0, 0, 0, 0, 1, 0, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 0, 1⟩,
  ⟨0, 0, 1, 0, 0, 1, 1, 0, 1⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 1, 1, 1⟩,
  ⟨2, 0, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 1, 1, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨2, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨3, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨3, 0, 0, 0, 0, 1, 0, 0, 1⟩,
  ⟨3, 0, 1, 0, 0, 1, 0, 0, 1⟩,
  ⟨4, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 0, 1, 0, 0, 1, 0, 0⟩,
  ⟨4, 0, 1, 1, 0, 0, 1, 0, 0⟩,
  ⟨4, 0, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 1, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨5, 0, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨5, 0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨5, 0, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨5, 0, 0, 1, 0, 1, 1, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 1, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨7, 0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨7, 0, 1, 1, 0, 0, 0, 0, 0⟩,
  ⟨8, 0, 0, 1, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨8, 0, 0, 1, 0, 1, 0, 0, 1⟩,
  ⟨8, 0, 1, 1, 0, 1, 0, 0, 1⟩,
  ⟨8, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨8, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨9, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨9, 1, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 1, 0, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 0, 1⟩,
  ⟨9, 0, 0, 1, 1, 0, 0, 1, 1⟩,
  ⟨9, 0, 0, 1, 0, 1, 1, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨10, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 1, 1, 1⟩,
  ⟨11, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨11, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨12, 1, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨12, 1, 0, 0, 0, 1, 0, 0, 1⟩,
  ⟨12, 1, 1, 0, 0, 1, 0, 0, 1⟩,
  ⟨13, 1, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨13, 1, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨13, 1, 0, 1, 0, 0, 1, 0, 0⟩,
  ⟨13, 1, 1, 1, 0, 0, 1, 0, 0⟩,
  ⟨13, 1, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 1, 1, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨14, 1, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨14, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨14, 1, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨14, 1, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨14, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨14, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨15, 1, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨16, 1, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨16, 1, 1, 1, 0, 0, 0, 0, 0⟩,
  ⟨17, 1, 0, 0, 1, 1, 0, 1, 0⟩,
  ⟨17, 1, 1, 0, 1, 1, 0, 1, 0⟩,
  ⟨17, 1, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨17, 1, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨17, 1, 0, 1, 0, 1, 0, 0, 1⟩,
  ⟨17, 1, 1, 1, 0, 1, 0, 0, 1⟩,
  ⟨17, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨17, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨18, 1, 0, 1, 1, 0, 0, 1, 1⟩,
  ⟨18, 1, 1, 1, 1, 0, 0, 1, 1⟩,
  ⟨18, 1, 0, 1, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 1, 1, 0, 1, 1, 1, 1⟩
]
private def afterFourEight : List StackState := [
  ⟨0, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨2, 0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨2, 0, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨2, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨2, 0, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨3, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 0, 1, 1, 0, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 1, 0, 1, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨5, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨5, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨5, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨8, 0, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨8, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨8, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 0, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 1, 0, 0, 1⟩,
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨10, 1, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨11, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨11, 1, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨11, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨11, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 0, 1, 1, 0, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 1, 0, 1, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨14, 1, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨14, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨14, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨15, 1, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨17, 1, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨17, 1, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨17, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨18, 1, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨18, 1, 1, 1, 0, 1, 1, 0, 0⟩
]
private def afterFourSeventeen : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨1, 0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨1, 0, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨2, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨2, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨3, 0, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨3, 0, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨4, 0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨4, 0, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨5, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨5, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨6, 0, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨7, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨7, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨9, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨9, 0, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨9, 0, 1, 1, 0, 1, 1, 0, 1⟩,
  ⟨9, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨10, 1, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨10, 1, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨11, 1, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨11, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨12, 1, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨12, 1, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨13, 1, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨13, 1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨14, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨14, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨15, 1, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨15, 1, 1, 0, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨16, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨16, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨18, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 1, 1, 0, 0, 0, 1, 1⟩
]

private def stepCheck
    (source target : List StackState) (out : Nat) (needNine : Bool) : Bool :=
  source.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun qn => (List.range 2).all fun an =>
      (List.range 2).all fun bn => (List.range 2).all fun pn =>
        decide (ValidCell out s x qn an bn pn →
          (needNine = true → rowP s x an bn = 9) →
          nextStack s x qn an bn pn ∈ target)

/- Each closed decision covers at most eight source states.
   The original tables and checker remain unchanged. -/
private theorem stepCheck_append
    {left right target : List StackState} {out : Nat} {needNine : Bool}
    (hl : stepCheck left target out needNine = true)
    (hr : stepCheck right target out needNine = true) :
    stepCheck (left ++ right) target out needNine = true := by
  unfold stepCheck at hl hr ⊢
  rw [List.all_append, hl, hr]
  rfl

private theorem stepCheck_source_eq
    {source chunks target : List StackState} {out : Nat} {needNine : Bool}
    (hsource : source = chunks)
    (hchunks : stepCheck chunks target out needNine = true) :
    stepCheck source target out needNine = true := by
  cases hsource
  exact hchunks


private def centralCheck (source : List StackState) : Bool :=
  source.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun qn => (List.range 2).all fun an =>
      (List.range 2).all fun bn => (List.range 2).all fun pn =>
        decide (ValidCell 11 s x qn an bn pn →
          (nextStack s x qn an bn pn).pLow =
            (nextStack s x qn an bn pn).pHigh → False)

private def four_seventeen_ok_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 1, 0, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 1, 0, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 0, 1⟩,
  ⟨0, 0, 1, 0, 0, 1, 1, 0, 1⟩
]
private theorem four_seventeen_ok_block_0_ok : stepCheck four_seventeen_ok_block_0 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_8 : List StackState := [
  ⟨1, 0, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 1, 1, 1⟩,
  ⟨2, 0, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 1, 1, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨2, 0, 1, 1, 1, 0, 1, 0, 1⟩
]
private theorem four_seventeen_ok_block_8_ok : stepCheck four_seventeen_ok_block_8 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_16 : List StackState := [
  ⟨3, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨3, 0, 0, 0, 0, 1, 0, 0, 1⟩,
  ⟨3, 0, 1, 0, 0, 1, 0, 0, 1⟩,
  ⟨4, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 0, 1, 0, 0, 1, 0, 0⟩,
  ⟨4, 0, 1, 1, 0, 0, 1, 0, 0⟩
]
private theorem four_seventeen_ok_block_16_ok : stepCheck four_seventeen_ok_block_16 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_24 : List StackState := [
  ⟨4, 0, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 1, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨5, 0, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨5, 0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨5, 0, 1, 0, 1, 1, 1, 1, 0⟩
]
private theorem four_seventeen_ok_block_24_ok : stepCheck four_seventeen_ok_block_24 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_32 : List StackState := [
  ⟨5, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨5, 0, 0, 1, 0, 1, 1, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 1, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨7, 0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨7, 0, 1, 1, 0, 0, 0, 0, 0⟩
]
private theorem four_seventeen_ok_block_32_ok : stepCheck four_seventeen_ok_block_32 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_40 : List StackState := [
  ⟨8, 0, 0, 1, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨8, 0, 0, 1, 0, 1, 0, 0, 1⟩,
  ⟨8, 0, 1, 1, 0, 1, 0, 0, 1⟩,
  ⟨8, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨8, 0, 1, 1, 0, 0, 1, 0, 1⟩
]
private theorem four_seventeen_ok_block_40_ok : stepCheck four_seventeen_ok_block_40 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_48 : List StackState := [
  ⟨9, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨9, 1, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 1, 0, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 0, 1⟩,
  ⟨9, 0, 0, 1, 1, 0, 0, 1, 1⟩,
  ⟨9, 0, 0, 1, 0, 1, 1, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 1, 1⟩
]
private theorem four_seventeen_ok_block_48_ok : stepCheck four_seventeen_ok_block_48 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_56 : List StackState := [
  ⟨10, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 1, 1, 1⟩,
  ⟨11, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨11, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨12, 1, 0, 0, 0, 0, 1, 1, 0⟩
]
private theorem four_seventeen_ok_block_56_ok : stepCheck four_seventeen_ok_block_56 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_64 : List StackState := [
  ⟨12, 1, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨12, 1, 0, 0, 0, 1, 0, 0, 1⟩,
  ⟨12, 1, 1, 0, 0, 1, 0, 0, 1⟩,
  ⟨13, 1, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨13, 1, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨13, 1, 0, 1, 0, 0, 1, 0, 0⟩,
  ⟨13, 1, 1, 1, 0, 0, 1, 0, 0⟩,
  ⟨13, 1, 0, 1, 0, 0, 0, 1, 1⟩
]
private theorem four_seventeen_ok_block_64_ok : stepCheck four_seventeen_ok_block_64 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_72 : List StackState := [
  ⟨13, 1, 1, 1, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨14, 1, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨14, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨14, 1, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 0, 1⟩
]
private theorem four_seventeen_ok_block_72_ok : stepCheck four_seventeen_ok_block_72 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_80 : List StackState := [
  ⟨14, 1, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨14, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨14, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨15, 1, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨16, 1, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨16, 1, 1, 1, 0, 0, 0, 0, 0⟩,
  ⟨17, 1, 0, 0, 1, 1, 0, 1, 0⟩
]
private theorem four_seventeen_ok_block_80_ok : stepCheck four_seventeen_ok_block_80 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_88 : List StackState := [
  ⟨17, 1, 1, 0, 1, 1, 0, 1, 0⟩,
  ⟨17, 1, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨17, 1, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨17, 1, 0, 1, 0, 1, 0, 0, 1⟩,
  ⟨17, 1, 1, 1, 0, 1, 0, 0, 1⟩,
  ⟨17, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨17, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨18, 1, 0, 1, 1, 0, 0, 1, 1⟩
]
private theorem four_seventeen_ok_block_88_ok : stepCheck four_seventeen_ok_block_88 afterFourSeventeen 17 false = true := by decide

private def four_seventeen_ok_block_96 : List StackState := [
  ⟨18, 1, 1, 1, 1, 0, 0, 1, 1⟩,
  ⟨18, 1, 0, 1, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 1, 1, 0, 1, 1, 1, 1⟩
]
private theorem four_seventeen_ok_block_96_ok : stepCheck four_seventeen_ok_block_96 afterFourSeventeen 17 false = true := by decide

private theorem four_seventeen_ok : stepCheck afterFour afterFourSeventeen 17 false = true :=
  stepCheck_source_eq (show afterFour = four_seventeen_ok_block_0 ++ four_seventeen_ok_block_8 ++ four_seventeen_ok_block_16 ++ four_seventeen_ok_block_24 ++ four_seventeen_ok_block_32 ++ four_seventeen_ok_block_40 ++ four_seventeen_ok_block_48 ++ four_seventeen_ok_block_56 ++ four_seventeen_ok_block_64 ++ four_seventeen_ok_block_72 ++ four_seventeen_ok_block_80 ++ four_seventeen_ok_block_88 ++ four_seventeen_ok_block_96 from rfl) (stepCheck_append four_seventeen_ok_block_0_ok (stepCheck_append four_seventeen_ok_block_8_ok (stepCheck_append four_seventeen_ok_block_16_ok (stepCheck_append four_seventeen_ok_block_24_ok (stepCheck_append four_seventeen_ok_block_32_ok (stepCheck_append four_seventeen_ok_block_40_ok (stepCheck_append four_seventeen_ok_block_48_ok (stepCheck_append four_seventeen_ok_block_56_ok (stepCheck_append four_seventeen_ok_block_64_ok (stepCheck_append four_seventeen_ok_block_72_ok (stepCheck_append four_seventeen_ok_block_80_ok (stepCheck_append four_seventeen_ok_block_88_ok four_seventeen_ok_block_96_ok))))))))))))

private def case011_cut3 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 0, 0, 1⟩,
  ⟨6, 0, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨6, 0, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨9, 0, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨9, 0, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 0, 0, 1⟩,
  ⟨15, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨15, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨18, 1, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨18, 1, 1, 1, 0, 0, 1, 1, 0⟩
]

private def case011_step2_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨2, 0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨2, 0, 1, 0, 1, 1, 1, 1, 0⟩
]
private theorem case011_step2_block_0_ok : stepCheck case011_step2_block_0 case011_cut3 16 false = true := by decide

private def case011_step2_block_8 : List StackState := [
  ⟨2, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨2, 0, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨2, 0, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨3, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 0, 1, 1, 0, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 1, 0, 1, 1, 1⟩
]
private theorem case011_step2_block_8_ok : stepCheck case011_step2_block_8 case011_cut3 16 false = true := by decide

private def case011_step2_block_16 : List StackState := [
  ⟨4, 0, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨5, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨5, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨5, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 0, 1, 0, 0⟩
]
private theorem case011_step2_block_16_ok : stepCheck case011_step2_block_16 case011_cut3 16 false = true := by decide

private def case011_step2_block_24 : List StackState := [
  ⟨8, 0, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨8, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨8, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 0, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 1, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 1, 0, 0, 1⟩
]
private theorem case011_step2_block_24_ok : stepCheck case011_step2_block_24 case011_cut3 16 false = true := by decide

private def case011_step2_block_32 : List StackState := [
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨10, 1, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨11, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨11, 1, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨11, 1, 0, 0, 1, 1, 1, 0, 1⟩
]
private theorem case011_step2_block_32_ok : stepCheck case011_step2_block_32 case011_cut3 16 false = true := by decide

private def case011_step2_block_40 : List StackState := [
  ⟨11, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 0, 1, 1, 0, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 1, 0, 1, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨14, 1, 0, 0, 1, 1, 0, 0, 1⟩
]
private theorem case011_step2_block_40_ok : stepCheck case011_step2_block_40 case011_cut3 16 false = true := by decide

private def case011_step2_block_48 : List StackState := [
  ⟨14, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨14, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨15, 1, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨17, 1, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨17, 1, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 1, 1, 0⟩
]
private theorem case011_step2_block_48_ok : stepCheck case011_step2_block_48 case011_cut3 16 false = true := by decide

private def case011_step2_block_56 : List StackState := [
  ⟨17, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨18, 1, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨18, 1, 1, 1, 0, 1, 1, 0, 0⟩
]
private theorem case011_step2_block_56_ok : stepCheck case011_step2_block_56 case011_cut3 16 false = true := by decide

private theorem case011_step2 : stepCheck afterFourEight case011_cut3 16 false = true :=
  stepCheck_source_eq (show afterFourEight = case011_step2_block_0 ++ case011_step2_block_8 ++ case011_step2_block_16 ++ case011_step2_block_24 ++ case011_step2_block_32 ++ case011_step2_block_40 ++ case011_step2_block_48 ++ case011_step2_block_56 from rfl) (stepCheck_append case011_step2_block_0_ok (stepCheck_append case011_step2_block_8_ok (stepCheck_append case011_step2_block_16_ok (stepCheck_append case011_step2_block_24_ok (stepCheck_append case011_step2_block_32_ok (stepCheck_append case011_step2_block_40_ok (stepCheck_append case011_step2_block_48_ok case011_step2_block_56_ok)))))))

private def case011_cut4 : List StackState := [
  ⟨3, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 0, 0, 1, 0⟩
]

private def case011_step3_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 0, 0, 1⟩,
  ⟨6, 0, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨6, 0, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨9, 0, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 0⟩
]
private theorem case011_step3_block_0_ok : stepCheck case011_step3_block_0 case011_cut4 5 false = true := by decide

private def case011_step3_block_8 : List StackState := [
  ⟨9, 0, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 0, 0, 1⟩,
  ⟨15, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨15, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨18, 1, 0, 1, 0, 0, 1, 1, 0⟩,
  ⟨18, 1, 1, 1, 0, 0, 1, 1, 0⟩
]
private theorem case011_step3_block_8_ok : stepCheck case011_step3_block_8 case011_cut4 5 false = true := by decide

private theorem case011_step3 : stepCheck case011_cut3 case011_cut4 5 false = true :=
  stepCheck_source_eq (show case011_cut3 = case011_step3_block_0 ++ case011_step3_block_8 from rfl) (stepCheck_append case011_step3_block_0_ok case011_step3_block_8_ok)

private def case011_cut5 : List StackState := [
  ⟨9, 1, 0, 0, 0, 0, 1, 1, 0⟩
]

private def case011_step4_block_0 : List StackState := [
  ⟨3, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨3, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨9, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨12, 1, 1, 0, 0, 0, 0, 1, 0⟩
]
private theorem case011_step4_block_0_ok : stepCheck case011_step4_block_0 case011_cut5 9 false = true := by decide

private theorem case011_step4 : stepCheck case011_cut4 case011_cut5 9 false = true :=
  stepCheck_source_eq (show case011_cut4 = case011_step4_block_0 from rfl) case011_step4_block_0_ok

private def case011_cut6 : List StackState := []

private def case011_step5_block_0 : List StackState := [
  ⟨9, 1, 0, 0, 0, 0, 1, 1, 0⟩
]
private theorem case011_step5_block_0_ok : stepCheck case011_step5_block_0 case011_cut6 13 false = true := by decide

private theorem case011_step5 : stepCheck case011_cut5 case011_cut6 13 false = true :=
  stepCheck_source_eq (show case011_cut5 = case011_step5_block_0 from rfl) case011_step5_block_0_ok

private theorem case011_central_ok : centralCheck case011_cut6 = true := by decide

theorem case011_suffix_certificate :
    stepCheck afterFourEight case011_cut3 16 false = true ∧
    stepCheck case011_cut3 case011_cut4 5 false = true ∧
    stepCheck case011_cut4 case011_cut5 9 false = true ∧
    stepCheck case011_cut5 case011_cut6 13 false = true ∧
    centralCheck case011_cut6 = true :=
  ⟨case011_step2, case011_step3, case011_step4, case011_step5, case011_central_ok⟩

#print axioms case011_suffix_certificate

private def case101_cut3 : List StackState := [
  ⟨0, 0, 0, 0, 1, 0, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 1, 0, 1, 0, 0⟩,
  ⟨0, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨4, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨5, 0, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨7, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨7, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 0, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 1, 1⟩,
  ⟨9, 1, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨9, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 1, 0, 1, 0, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨13, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨13, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨16, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨16, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨17, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨17, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨18, 1, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨18, 1, 1, 1, 1, 1, 0, 0, 1⟩
]

private def case101_step2_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨1, 0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨1, 0, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨2, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨2, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨3, 0, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 0, 1, 1, 0, 1, 0, 0⟩
]
private theorem case101_step2_block_0_ok : stepCheck case101_step2_block_0 case101_cut3 7 false = true := by decide

private def case101_step2_block_8 : List StackState := [
  ⟨3, 0, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨4, 0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨4, 0, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨5, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 0, 0, 0, 1, 0⟩
]
private theorem case101_step2_block_8_ok : stepCheck case101_step2_block_8 case101_cut3 7 false = true := by decide

private def case101_step2_block_16 : List StackState := [
  ⟨5, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨6, 0, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨7, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨7, 0, 1, 1, 1, 0, 1, 0, 1⟩
]
private theorem case101_step2_block_16_ok : stepCheck case101_step2_block_16 case101_cut3 7 false = true := by decide

private def case101_step2_block_24 : List StackState := [
  ⟨9, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨9, 0, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨9, 0, 1, 1, 0, 1, 1, 0, 1⟩,
  ⟨9, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨10, 1, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨10, 1, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨11, 1, 0, 0, 1, 1, 0, 0, 1⟩
]
private theorem case101_step2_block_24_ok : stepCheck case101_step2_block_24 case101_cut3 7 false = true := by decide

private def case101_step2_block_32 : List StackState := [
  ⟨11, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨12, 1, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨12, 1, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨13, 1, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨13, 1, 1, 0, 0, 0, 0, 1, 1⟩
]
private theorem case101_step2_block_32_ok : stepCheck case101_step2_block_32 case101_cut3 7 false = true := by decide

private def case101_step2_block_40 : List StackState := [
  ⟨13, 1, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨14, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨14, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨15, 1, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨15, 1, 1, 0, 1, 1, 1, 0, 0⟩
]
private theorem case101_step2_block_40_ok : stepCheck case101_step2_block_40 case101_cut3 7 false = true := by decide

private def case101_step2_block_48 : List StackState := [
  ⟨15, 1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨16, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨16, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨18, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 1, 1, 0, 0, 0, 1, 1⟩
]
private theorem case101_step2_block_48_ok : stepCheck case101_step2_block_48 case101_cut3 7 false = true := by decide

private theorem case101_step2 : stepCheck afterFourSeventeen case101_cut3 7 false = true :=
  stepCheck_source_eq (show afterFourSeventeen = case101_step2_block_0 ++ case101_step2_block_8 ++ case101_step2_block_16 ++ case101_step2_block_24 ++ case101_step2_block_32 ++ case101_step2_block_40 ++ case101_step2_block_48 from rfl) (stepCheck_append case101_step2_block_0_ok (stepCheck_append case101_step2_block_8_ok (stepCheck_append case101_step2_block_16_ok (stepCheck_append case101_step2_block_24_ok (stepCheck_append case101_step2_block_32_ok (stepCheck_append case101_step2_block_40_ok case101_step2_block_48_ok))))))

private def case101_cut4 : List StackState := [
  ⟨3, 0, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨3, 0, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨3, 0, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨3, 0, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨4, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨4, 0, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨4, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨4, 0, 1, 1, 1, 0, 1, 1, 0⟩,
  ⟨9, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨12, 1, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨12, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨12, 1, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨13, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨13, 1, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨13, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨13, 1, 1, 1, 1, 0, 1, 1, 0⟩
]

private def case101_step3_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 1, 0, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 1, 0, 1, 0, 0⟩,
  ⟨0, 0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨4, 0, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨4, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨5, 0, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 1, 0, 0, 0⟩
]
private theorem case101_step3_block_0_ok : stepCheck case101_step3_block_0 case101_cut4 5 false = true := by decide

private def case101_step3_block_8 : List StackState := [
  ⟨7, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨7, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨9, 0, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 1, 1⟩,
  ⟨9, 1, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨9, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 1, 0, 1, 0, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 1, 1, 0, 0, 0⟩
]
private theorem case101_step3_block_8_ok : stepCheck case101_step3_block_8 case101_cut4 5 false = true := by decide

private def case101_step3_block_16 : List StackState := [
  ⟨13, 1, 0, 1, 0, 0, 1, 0, 1⟩,
  ⟨13, 1, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨16, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨16, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨17, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨17, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨18, 1, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨18, 1, 1, 1, 1, 1, 0, 0, 1⟩
]
private theorem case101_step3_block_16_ok : stepCheck case101_step3_block_16 case101_cut4 5 false = true := by decide

private theorem case101_step3 : stepCheck case101_cut3 case101_cut4 5 false = true :=
  stepCheck_source_eq (show case101_cut3 = case101_step3_block_0 ++ case101_step3_block_8 ++ case101_step3_block_16 from rfl) (stepCheck_append case101_step3_block_0_ok (stepCheck_append case101_step3_block_8_ok case101_step3_block_16_ok))

private def case101_cut5 : List StackState := [
  ⟨5, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨5, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨9, 0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨14, 1, 0, 0, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨14, 1, 1, 0, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨16, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨16, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨18, 1, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 0, 1, 0, 1, 1⟩
]

private def case101_step4_block_0 : List StackState := [
  ⟨3, 0, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨3, 0, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨3, 0, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨3, 0, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨4, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨4, 0, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨4, 0, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨4, 0, 1, 1, 1, 0, 1, 1, 0⟩
]
private theorem case101_step4_block_0_ok : stepCheck case101_step4_block_0 case101_cut5 9 false = true := by decide

private def case101_step4_block_8 : List StackState := [
  ⟨9, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨12, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨12, 1, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨12, 1, 1, 0, 1, 1, 0, 1, 1⟩,
  ⟨12, 1, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨13, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨13, 1, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨13, 1, 1, 1, 1, 0, 1, 0, 1⟩
]
private theorem case101_step4_block_8_ok : stepCheck case101_step4_block_8 case101_cut5 9 false = true := by decide

private def case101_step4_block_16 : List StackState := [
  ⟨13, 1, 1, 1, 1, 0, 1, 1, 0⟩
]
private theorem case101_step4_block_16_ok : stepCheck case101_step4_block_16 case101_cut5 9 false = true := by decide

private theorem case101_step4 : stepCheck case101_cut4 case101_cut5 9 false = true :=
  stepCheck_source_eq (show case101_cut4 = case101_step4_block_0 ++ case101_step4_block_8 ++ case101_step4_block_16 from rfl) (stepCheck_append case101_step4_block_0_ok (stepCheck_append case101_step4_block_8_ok case101_step4_block_16_ok))

private def case101_cut6 : List StackState := [
  ⟨4, 0, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨13, 1, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨16, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨16, 1, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨18, 1, 0, 0, 1, 1, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 1, 1, 0, 1, 1⟩
]

private def case101_step5_block_0 : List StackState := [
  ⟨5, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨5, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 0, 1, 1, 0, 0, 1, 0, 1⟩,
  ⟨9, 0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨14, 1, 0, 0, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨14, 1, 1, 0, 0, 0, 1, 0, 1⟩,
  ⟨14, 1, 1, 0, 0, 1, 0, 1, 0⟩
]
private theorem case101_step5_block_0_ok : stepCheck case101_step5_block_0 case101_cut6 13 false = true := by decide

private def case101_step5_block_8 : List StackState := [
  ⟨16, 1, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨16, 1, 1, 0, 1, 1, 1, 0, 1⟩,
  ⟨18, 1, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 0, 1, 0, 1, 1⟩
]
private theorem case101_step5_block_8_ok : stepCheck case101_step5_block_8 case101_cut6 13 false = true := by decide

private theorem case101_step5 : stepCheck case101_cut5 case101_cut6 13 false = true :=
  stepCheck_source_eq (show case101_cut5 = case101_step5_block_0 ++ case101_step5_block_8 from rfl) (stepCheck_append case101_step5_block_0_ok case101_step5_block_8_ok)

private theorem case101_central_ok : centralCheck case101_cut6 = true := by decide

theorem case101_suffix_certificate :
    stepCheck afterFour afterFourSeventeen 17 false = true ∧
    stepCheck afterFourSeventeen case101_cut3 7 false = true ∧
    stepCheck case101_cut3 case101_cut4 5 false = true ∧
    stepCheck case101_cut4 case101_cut5 9 false = true ∧
    stepCheck case101_cut5 case101_cut6 13 false = true ∧
    centralCheck case101_cut6 = true :=
  ⟨four_seventeen_ok, case101_step2, case101_step3, case101_step4, case101_step5, case101_central_ok⟩

#print axioms case101_suffix_certificate

private def case111_cut3 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 1, 0, 1⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 1, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨5, 0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨6, 0, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨6, 0, 1, 1, 1, 1, 0, 0, 1⟩,
  ⟨8, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨8, 0, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨9, 1, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨14, 1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨17, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨18, 1, 1, 0, 1, 1, 1, 1, 0⟩
]

private def case111_step2_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨1, 0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨1, 0, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨2, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨2, 0, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨3, 0, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 0, 1, 1, 0, 1, 0, 0⟩
]
private theorem case111_step2_block_0_ok : stepCheck case111_step2_block_0 case111_cut3 16 false = true := by decide

private def case111_step2_block_8 : List StackState := [
  ⟨3, 0, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨4, 0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨4, 0, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨5, 0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 0, 0, 0, 1, 0⟩
]
private theorem case111_step2_block_8_ok : stepCheck case111_step2_block_8 case111_cut3 16 false = true := by decide

private def case111_step2_block_16 : List StackState := [
  ⟨5, 0, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨5, 0, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨6, 0, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 1, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨7, 0, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨7, 0, 1, 1, 1, 0, 1, 0, 1⟩
]
private theorem case111_step2_block_16_ok : stepCheck case111_step2_block_16 case111_cut3 16 false = true := by decide

private def case111_step2_block_24 : List StackState := [
  ⟨9, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨9, 0, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨9, 0, 1, 1, 0, 1, 1, 0, 1⟩,
  ⟨9, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 0, 1, 0⟩,
  ⟨10, 1, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨10, 1, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨11, 1, 0, 0, 1, 1, 0, 0, 1⟩
]
private theorem case111_step2_block_24_ok : stepCheck case111_step2_block_24 case111_cut3 16 false = true := by decide

private def case111_step2_block_32 : List StackState := [
  ⟨11, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨12, 1, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 0, 1, 1, 0, 1, 0, 0⟩,
  ⟨12, 1, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 1, 0, 1, 0, 0⟩,
  ⟨13, 1, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨13, 1, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨13, 1, 1, 0, 0, 0, 0, 1, 1⟩
]
private theorem case111_step2_block_32_ok : stepCheck case111_step2_block_32 case111_cut3 16 false = true := by decide

private def case111_step2_block_40 : List StackState := [
  ⟨13, 1, 1, 0, 0, 1, 0, 0, 0⟩,
  ⟨14, 1, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 1, 0⟩,
  ⟨14, 1, 1, 0, 0, 1, 1, 1, 0⟩,
  ⟨14, 1, 1, 1, 0, 0, 0, 1, 0⟩,
  ⟨15, 1, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨15, 1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨15, 1, 1, 0, 1, 1, 1, 0, 0⟩
]
private theorem case111_step2_block_40_ok : stepCheck case111_step2_block_40 case111_cut3 16 false = true := by decide

private def case111_step2_block_48 : List StackState := [
  ⟨15, 1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨16, 1, 0, 1, 1, 0, 1, 0, 1⟩,
  ⟨16, 1, 1, 1, 1, 0, 1, 0, 1⟩,
  ⟨18, 1, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨18, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 1, 1, 0, 0, 0, 1, 1⟩
]
private theorem case111_step2_block_48_ok : stepCheck case111_step2_block_48 case111_cut3 16 false = true := by decide

private theorem case111_step2 : stepCheck afterFourSeventeen case111_cut3 16 false = true :=
  stepCheck_source_eq (show afterFourSeventeen = case111_step2_block_0 ++ case111_step2_block_8 ++ case111_step2_block_16 ++ case111_step2_block_24 ++ case111_step2_block_32 ++ case111_step2_block_40 ++ case111_step2_block_48 from rfl) (stepCheck_append case111_step2_block_0_ok (stepCheck_append case111_step2_block_8_ok (stepCheck_append case111_step2_block_16_ok (stepCheck_append case111_step2_block_24_ok (stepCheck_append case111_step2_block_32_ok (stepCheck_append case111_step2_block_40_ok case111_step2_block_48_ok))))))

private def case111_cut4 : List StackState := [
  ⟨2, 0, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨6, 0, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨6, 0, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨6, 0, 1, 1, 0, 1, 1, 0, 0⟩,
  ⟨8, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨11, 1, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨14, 1, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨15, 1, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨15, 1, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨15, 1, 1, 1, 0, 1, 1, 0, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨17, 1, 1, 0, 0, 1, 0, 1, 0⟩
]

private def case111_step3_block_0 : List StackState := [
  ⟨0, 0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 0, 1, 0, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨1, 0, 0, 0, 1, 0, 1, 0, 1⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 0, 1, 0, 1⟩,
  ⟨1, 0, 1, 0, 1, 1, 0, 0, 1⟩
]
private theorem case111_step3_block_0_ok : stepCheck case111_step3_block_0 case111_cut4 5 false = true := by decide

private def case111_step3_block_8 : List StackState := [
  ⟨5, 0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨6, 0, 0, 1, 1, 1, 0, 0, 1⟩,
  ⟨6, 0, 1, 1, 1, 1, 0, 0, 1⟩,
  ⟨8, 0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨8, 0, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨9, 1, 1, 0, 0, 0, 1, 1, 1⟩
]
private theorem case111_step3_block_8_ok : stepCheck case111_step3_block_8 case111_cut4 5 false = true := by decide

private def case111_step3_block_16 : List StackState := [
  ⟨9, 1, 1, 0, 0, 1, 0, 1, 1⟩,
  ⟨10, 1, 0, 0, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 0, 1, 0, 1⟩,
  ⟨10, 1, 1, 0, 1, 1, 0, 0, 1⟩,
  ⟨14, 1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨14, 1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 1, 1, 1⟩
]
private theorem case111_step3_block_16_ok : stepCheck case111_step3_block_16 case111_cut4 5 false = true := by decide

private def case111_step3_block_24 : List StackState := [
  ⟨17, 1, 1, 0, 0, 1, 1, 1, 1⟩,
  ⟨18, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨18, 1, 1, 0, 1, 1, 1, 1, 0⟩
]
private theorem case111_step3_block_24_ok : stepCheck case111_step3_block_24 case111_cut4 5 false = true := by decide

private theorem case111_step3 : stepCheck case111_cut3 case111_cut4 5 false = true :=
  stepCheck_source_eq (show case111_cut3 = case111_step3_block_0 ++ case111_step3_block_8 ++ case111_step3_block_16 ++ case111_step3_block_24 from rfl) (stepCheck_append case111_step3_block_0_ok (stepCheck_append case111_step3_block_8_ok (stepCheck_append case111_step3_block_16_ok case111_step3_block_24_ok)))

private def case111_cut5 : List StackState := [
  ⟨2, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨2, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨5, 0, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨7, 0, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨7, 0, 0, 1, 0, 1, 0, 1, 0⟩,
  ⟨7, 0, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨7, 0, 1, 1, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 0, 0, 0, 1, 1, 0, 1⟩,
  ⟨11, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨11, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨16, 1, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨16, 1, 1, 0, 1, 0, 1, 1, 0⟩
]

private def case111_step4_block_0 : List StackState := [
  ⟨2, 0, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨2, 0, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨5, 0, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨5, 0, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨6, 0, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨6, 0, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨6, 0, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨6, 0, 1, 1, 0, 1, 1, 0, 0⟩
]
private theorem case111_step4_block_0_ok : stepCheck case111_step4_block_0 case111_cut5 9 false = true := by decide

private def case111_step4_block_8 : List StackState := [
  ⟨8, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨8, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨9, 1, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨11, 1, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨11, 1, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨14, 1, 0, 1, 0, 0, 0, 0, 1⟩,
  ⟨14, 1, 1, 1, 0, 0, 0, 0, 1⟩,
  ⟨15, 1, 0, 1, 0, 0, 1, 1, 1⟩
]
private theorem case111_step4_block_8_ok : stepCheck case111_step4_block_8 case111_cut5 9 false = true := by decide

private def case111_step4_block_16 : List StackState := [
  ⟨15, 1, 0, 1, 0, 1, 1, 0, 0⟩,
  ⟨15, 1, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨15, 1, 1, 1, 0, 1, 1, 0, 0⟩,
  ⟨17, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨17, 1, 1, 0, 0, 1, 0, 1, 0⟩
]
private theorem case111_step4_block_16_ok : stepCheck case111_step4_block_16 case111_cut5 9 false = true := by decide

private theorem case111_step4 : stepCheck case111_cut4 case111_cut5 9 false = true :=
  stepCheck_source_eq (show case111_cut4 = case111_step4_block_0 ++ case111_step4_block_8 ++ case111_step4_block_16 from rfl) (stepCheck_append case111_step4_block_0_ok (stepCheck_append case111_step4_block_8_ok case111_step4_block_16_ok))

private def case111_cut6 : List StackState := [
  ⟨9, 0, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨9, 0, 1, 1, 1, 1, 1, 0, 1⟩,
  ⟨9, 1, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨18, 1, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨18, 1, 1, 1, 1, 1, 0, 0, 0⟩
]

private def case111_step5_block_0 : List StackState := [
  ⟨2, 0, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨2, 0, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨5, 0, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨5, 0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨7, 0, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨7, 0, 0, 1, 0, 1, 0, 1, 0⟩,
  ⟨7, 0, 1, 0, 1, 0, 1, 1, 0⟩,
  ⟨7, 0, 1, 1, 0, 1, 0, 1, 0⟩
]
private theorem case111_step5_block_0_ok : stepCheck case111_step5_block_0 case111_cut6 13 false = true := by decide

private def case111_step5_block_8 : List StackState := [
  ⟨9, 1, 0, 0, 0, 1, 1, 0, 1⟩,
  ⟨11, 1, 0, 0, 0, 1, 0, 1, 0⟩,
  ⟨11, 1, 1, 0, 0, 1, 0, 1, 0⟩,
  ⟨16, 1, 0, 0, 1, 0, 1, 1, 0⟩,
  ⟨16, 1, 1, 0, 1, 0, 1, 1, 0⟩
]
private theorem case111_step5_block_8_ok : stepCheck case111_step5_block_8 case111_cut6 13 false = true := by decide

private theorem case111_step5 : stepCheck case111_cut5 case111_cut6 13 false = true :=
  stepCheck_source_eq (show case111_cut5 = case111_step5_block_0 ++ case111_step5_block_8 from rfl) (stepCheck_append case111_step5_block_0_ok case111_step5_block_8_ok)

private theorem case111_central_ok : centralCheck case111_cut6 = true := by decide

theorem case111_suffix_certificate :
    stepCheck afterFour afterFourSeventeen 17 false = true ∧
    stepCheck afterFourSeventeen case111_cut3 16 false = true ∧
    stepCheck case111_cut3 case111_cut4 5 false = true ∧
    stepCheck case111_cut4 case111_cut5 9 false = true ∧
    stepCheck case111_cut5 case111_cut6 13 false = true ∧
    centralCheck case111_cut6 = true :=
  ⟨four_seventeen_ok, case111_step2, case111_step3, case111_step4, case111_step5, case111_central_ok⟩

#print axioms case111_suffix_certificate

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl

/- The resolver references actual imported kernel declarations. -/
open Lean Elab Term in
elab "accepted842% " n:ident : term => do
  let moduleName := `P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven
  Lean.Elab.Term.mkConst (Lean.mkPrivateNameCore moduleName (moduleName ++ n.getId))

private abbrev acceptedFrontier : Nat → List StackState :=
  accepted842% frontier

private abbrev acceptedStableNine : List StackState :=
  accepted842% stableNine

/- Generic parameters keep the identical checker interface open during
   conversion; no closed accepted prefix certificate is recomputed. -/
private theorem physical_transfer_reuse
    (q a b p : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (ha : Admissible (L+1) a)
    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)
    (hqG : carry q L = 1)
    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)
    (hpNG : carry p (L+1) = 0)
    (hqa : ∀ k, k < L+1 → nextColumns q L k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+1 → nextColumns b (L+1) k = p k)
    (i : Nat) (hi0 : 1 ≤ i) (hi : i < L)
    (source target : List StackState) (out : Nat) (needNine : Bool)
    (hcheck : stepCheck source target out needNine = true)
    (hs : actualStack q a b p L i ∈ source)
    (hout : nextColumns p (L+1) i = out)
    (hneed : needNine = true → p i = 9) :
    actualStack q a b p L (i+1) ∈ target := by
  exact (accepted842% physical_transfer) q a b p L hq ha hb hp
    hqG haNG hbNG hpNG hqa hab hbp i hi0 hi
    source target out needNine hcheck hs hout hneed

private def case101_cut7 : List StackState := [
  ⟨4, 0, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨4, 0, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨9, 1, 0, 0, 1, 0, 0, 1, 0⟩,
  ⟨13, 1, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨13, 1, 1, 1, 1, 0, 0, 1, 0⟩
]

private theorem case101_step6 :
    stepCheck case101_cut6 case101_cut7 11 false = true := by decide

private theorem case101_central_ports_differ
    (s : StackState) (hs : s ∈ case101_cut7) : s.pLow ≠ s.pHigh := by
  have ht : case101_cut7.all (fun t => decide (t.pLow ≠ t.pHigh)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) s hs)

private def case111_cut7 : List StackState := [
  ⟨1, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 1, 1, 0, 0, 0, 1⟩,
  ⟨10, 1, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨10, 1, 1, 1, 1, 0, 0, 0, 1⟩
]

private theorem case111_step6 :
    stepCheck case111_cut6 case111_cut7 11 false = true := by decide

private theorem case111_central_ports_differ
    (s : StackState) (hs : s ∈ case111_cut7) : s.pLow ≠ s.pHigh := by
  have ht : case111_cut7.all (fun t => decide (t.pLow ≠ t.pHigh)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) s hs)

private theorem actual_central_ports_equal
    (q a b p : Nat → Nat) (L j : Nat) (hgeom : L+1 = 2*j+14) :
    (actualStack q a b p L (j+7)).pLow =
      (actualStack q a b p L (j+7)).pHigh := by
  change carry p (j+7) = carry p ((L+1)-(j+7))
  have hcut : (L+1)-(j+7) = j+7 := by omega
  rw [hcut]

/-- The other three central-one tails cannot follow the SAME growing
row and three nongrowing rows once the accepted stable nine strip is reached. -/
theorem four_predecessor_other_central_one_impossible
    (q a b p : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (ha : Admissible (L+1) a)
    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)
    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)
    (hqG : carry q L = 1)
    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)
    (hpNG : carry p (L+1) = 0)
    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)
    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)
    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)
    (hpNine : p 1 = 9)
    (hhead : nextColumns p (L+1) 0 = 9 ∧
      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)
    (hTail : nextColumns p (L+1) j = 4 ∧
      ((nextColumns p (L+1) (j+1) = 8 ∧
        nextColumns p (L+1) (j+2) = 16) ∨
       (nextColumns p (L+1) (j+1) = 17 ∧
        (nextColumns p (L+1) (j+2) = 7 ∨
         nextColumns p (L+1) (j+2) = 16))) ∧
      nextColumns p (L+1) (j+3) = 5 ∧
      nextColumns p (L+1) (j+4) = 9 ∧
      nextColumns p (L+1) (j+5) = 13 ∧
      nextColumns p (L+1) (j+6) = 11) : False := by
  have hRefNines : (List.range 14).all
      (fun i => decide (3 ≤ i → sharedRow 0 i = 9)) = true := by decide
  have hPrefixOut : ∀ i, i < 14 → nextColumns p (L+1) i = sharedRow 0 i := by
    intro i hi
    by_cases hz : i = 0
    · subst hz
      exact hhead.1.trans (by decide)
    by_cases ho : i = 1
    · subst ho
      exact hhead.2.1.trans (by decide)
    by_cases ht : i = 2
    · subst ht
      exact hhead.2.2.trans (by decide)
    have href : 3 ≤ i → sharedRow 0 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp hRefNines) i (List.mem_range.mpr hi))
    exact (hNines i (by omega) (by omega)).trans (href (by omega)).symm
  have hstart := (accepted842% initial_stack) q a b p L hq ha hb hp
    hqG haNG hbNG hpNG hqa hab hbp hhead.1
  have reachPrefix :
      ∀ n, n ≤ 13 → actualStack q a b p L (n+1) ∈ acceptedFrontier (n+1) := by
    intro n
    induction n with
    | zero => intro _; exact hstart
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      have hc := (accepted842% certificate_at) (n+1) (by omega) (by omega)
      have hnine : decide (n+1 = 1) = true → p (n+1) = 9 := by
        intro he
        have heq : n+1 = 1 := of_decide_eq_true he
        simpa only [heq] using hpNine
      exact (accepted842% physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (n+1) (by omega) (by omega)
        (acceptedFrontier (n+1)) (acceptedFrontier ((n+1)+1))
        (sharedRow 0 (n+1)) (decide (n+1 = 1)) hc hs
        (hPrefixOut (n+1) (by omega)) hnine
  have h14 := reachPrefix 13 (by decide)
  change actualStack q a b p L 14 ∈ acceptedStableNine at h14
  have reachNine :
      ∀ n, n+14 ≤ j → actualStack q a b p L (n+14) ∈ acceptedStableNine := by
    intro n
    induction n with
    | zero => intro _; exact h14
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      exact (accepted842% physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (n+14) (by omega) (by omega)
        acceptedStableNine acceptedStableNine 9 false
        (accepted842% stable_certificate) hs
        (hNines (n+14) (by omega) (by omega))
        (by intro h; cases h)
  have hshift : j-14+14 = j := by omega
  have hSuffix0 : actualStack q a b p L j ∈ acceptedFrontier 17 := by
    simpa only [hshift] using reachNine (j-14) (by omega)
  rcases hTail with ⟨h4, hCases, h5, h9, h13, h11⟩
  have hSuffix1 : actualStack q a b p L (j+1) ∈ acceptedFrontier 18 :=
    (accepted842% physical_transfer) q a b p L hq ha hb hp
      hqG haNG hbNG hpNG hqa hab hbp j (by omega) (by omega)
      (acceptedFrontier 17) (acceptedFrontier 18) (sharedRow 0 17) false
      ((accepted842% certificate_at) 17 (by decide) (by decide)) hSuffix0
      (h4.trans (by decide)) (by intro h; cases h)
  have hAfterFour : actualStack q a b p L (j+1) ∈ afterFour := hSuffix1
  have hCenter := actual_central_ports_equal q a b p L j hgeom
  rcases hCases with ⟨h8, h16⟩ | ⟨h17, hRest⟩
  · have hSuffix2 : actualStack q a b p L (j+2) ∈ acceptedFrontier 19 :=
      (accepted842% physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+1) (by omega) (by omega)
        (acceptedFrontier 18) (acceptedFrontier 19) (sharedRow 0 18) false
        ((accepted842% certificate_at) 18 (by decide) (by decide)) hSuffix1
        (h8.trans (by decide)) (by intro h; cases h)
    have hm2 : actualStack q a b p L (j+2) ∈ afterFourEight := hSuffix2
    have hm3 : actualStack q a b p L (j+2+1) ∈ case011_cut3 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+2) (by omega) (by omega)
        afterFourEight case011_cut3 16 false case011_step2 hm2 h16
        (by intro h; cases h)
    have hm4 : actualStack q a b p L (j+3+1) ∈ case011_cut4 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+3) (by omega) (by omega)
        case011_cut3 case011_cut4 5 false case011_step3 hm3 h5
        (by intro h; cases h)
    have hm5 : actualStack q a b p L (j+4+1) ∈ case011_cut5 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+4) (by omega) (by omega)
        case011_cut4 case011_cut5 9 false case011_step4 hm4 h9
        (by intro h; cases h)
    have hm6 : actualStack q a b p L (j+5+1) ∈ case011_cut6 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+5) (by omega) (by omega)
        case011_cut5 case011_cut6 13 false case011_step5 hm5 h13
        (by intro h; cases h)
    change actualStack q a b p L ((j+5)+1) ∈ ([] : List StackState) at hm6
    cases hm6
  · have hm2 : actualStack q a b p L (j+2) ∈ afterFourSeventeen :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+1) (by omega) (by omega)
        afterFour afterFourSeventeen 17 false four_seventeen_ok hAfterFour h17
        (by intro h; cases h)
    rcases hRest with hSeven | h16
    · have hm3 : actualStack q a b p L ((j+2)+1) ∈ case101_cut3 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+2) (by omega) (by omega)
          afterFourSeventeen case101_cut3 7 false case101_step2 hm2 hSeven
          (by intro h; cases h)
      have hm4 : actualStack q a b p L (j+3+1) ∈ case101_cut4 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+3) (by omega) (by omega)
          case101_cut3 case101_cut4 5 false case101_step3 hm3 h5
          (by intro h; cases h)
      have hm5 : actualStack q a b p L (j+4+1) ∈ case101_cut5 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+4) (by omega) (by omega)
          case101_cut4 case101_cut5 9 false case101_step4 hm4 h9
          (by intro h; cases h)
      have hm6 : actualStack q a b p L (j+5+1) ∈ case101_cut6 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+5) (by omega) (by omega)
          case101_cut5 case101_cut6 13 false case101_step5 hm5 h13
          (by intro h; cases h)
      have hm7 : actualStack q a b p L (j+6+1) ∈ case101_cut7 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+6) (by omega) (by omega)
          case101_cut6 case101_cut7 11 false case101_step6 hm6 h11
          (by intro h; cases h)
      exact (case101_central_ports_differ (actualStack q a b p L (j+7)) hm7) hCenter
    · have hm3 : actualStack q a b p L ((j+2)+1) ∈ case111_cut3 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+2) (by omega) (by omega)
          afterFourSeventeen case111_cut3 16 false case111_step2 hm2 h16
          (by intro h; cases h)
      have hm4 : actualStack q a b p L (j+3+1) ∈ case111_cut4 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+3) (by omega) (by omega)
          case111_cut3 case111_cut4 5 false case111_step3 hm3 h5
          (by intro h; cases h)
      have hm5 : actualStack q a b p L (j+4+1) ∈ case111_cut5 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+4) (by omega) (by omega)
          case111_cut4 case111_cut5 9 false case111_step4 hm4 h9
          (by intro h; cases h)
      have hm6 : actualStack q a b p L (j+5+1) ∈ case111_cut6 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+5) (by omega) (by omega)
          case111_cut5 case111_cut6 13 false case111_step5 hm5 h13
          (by intro h; cases h)
      have hm7 : actualStack q a b p L (j+6+1) ∈ case111_cut7 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+6) (by omega) (by omega)
          case111_cut6 case111_cut7 11 false case111_step6 hm6 h11
          (by intro h; cases h)
      exact (case111_central_ports_differ (actualStack q a b p L (j+7)) hm7) hCenter

#print axioms four_predecessor_other_central_one_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates
