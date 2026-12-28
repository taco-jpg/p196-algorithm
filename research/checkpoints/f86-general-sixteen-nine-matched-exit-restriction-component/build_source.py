from pathlib import Path
import re,json
r=Path(__file__).resolve().parent;m='SixteenNineMatchedExitRestriction'
old=Path('/home/agent/uniform-zero-low-fourteen-transition-0001/ZeroLowFourteenTransition.lean').read_text()
def decl(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));j=next(i for i,x in enumerate(ms)if x.group(1)==n);return s[ms[j].start():ms[j+1].start() if j+1<len(ms)else len(s)].rstrip()
prefix='''import ZeroLowFourteenTransition
import FrameHighExitNext

namespace P196.Research.SixteenNineMatchedExitRestriction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ActualAncestorPhaseClosure P196.Research.FrameHighExitNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+ '\n\n'.join(decl(old,n)for n in ['row_bit','row_high','row_low','row_ng','row_grow'])
(r/'SOURCE_PREFIX.lean.txt').write_text(prefix)
rows='''def SixteenExitNextRows (u t r q a b c : Nat) : Prop :=
  (u = 16 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 17 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0)

'''+decl(old,'zero_fourteen_next_rows_scalar').replace('zero_fourteen_next_rows_scalar','sixteen_exit_next_rows_scalar').replace('ZeroFourteenNextRows','SixteenExitNextRows').replace('r = t % 10','r = (t + 1) % 10')
before=decl(old,'same_next_carries_100_reflected_111_rows')
ops=[('same_next_carries_100_reflected_111_rows','same_next_carries_110_reflected_111_rows'),('ZeroFourteenNextRows','SixteenExitNextRows'),('zero_fourteen_next_rows_scalar','sixteen_exit_next_rows_scalar'),('carry (T U L) (i + 1) = 0','carry (T U L) (i + 1) = 1'),('R U L (i + 1) = T U L (i + 1) % 10','R U L (i + 1) = (T U L (i + 1) + 1) % 10')]
after=before
for a,b in ops:assert a in after;after=after.replace(a,b)
(r/'FUTURE_PROOFS.lean.txt').write_text(rows+'\n\n'+after)
(r/'FUTURE_PROOF_ADAPTATION.json').write_text(json.dumps({'source':'ZeroLowFourteenTransition.lean','name_before':'same_next_carries_100_reflected_111_rows','name_after':'same_next_carries_110_reflected_111_rows','before':before,'after':after,'operations':[{'before':a,'after':b}for a,b in ops]},indent=2)+'\n')
