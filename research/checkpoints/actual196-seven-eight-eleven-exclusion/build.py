from pathlib import Path
P=Path('/tmp/p196-root95-seven-eight-eleven')
out='''import Lean
import P196.Actual196TwoFourteenPZeroAOneSixteenNine

/-! SOURCE_ONLY_UNCOMPILED. Global actual7811 exclusion, W>=5.
All9-valued inverse alternatives retained; accepted head-one exclusions reused. -/
namespace P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

macro "sevenEightCP154[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNextBit
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "sevenEightCP159[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneSixteenNine
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

'''
rows=[('two_zero_two',[2,0,2],[1,0,1]),('two_zero_three',[2,0,3],[1,0,1]),('four_zero_four',[4,0,4],[2,0,2]),('four_zero_seven',[4,0,7],[2,0,3]),('eight_zero_nine',[8,0,9],[4,0,4]),('eight_zero_fourteen',[8,0,14],[4,0,7]),('three_fourteen_five',[3,14,5],[1,17,2]),('seven_eight_eleven',[7,8,11],[3,14,5])]
def li(xs):return '['+','.join(map(str,xs))+']'
for n,t,s in rows:
 out+=f'''private theorem inverse_{n} (s : List Nat)
    (h : SevenColumn.NoOverflow {li(t)} s 0 0) : s={li(s)} := by
  have computed : SevenColumn.noOverflowPred {li(t)} 0 0=[{li(s)}] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

'''
out+=(P/'MIDDLE.lean.txt').read_text()
out+=(P/'TAIL.lean.txt').read_text()
(P/'SevenEightElevenExclusion.lean').write_text(out)
print(len(out.encode()))
