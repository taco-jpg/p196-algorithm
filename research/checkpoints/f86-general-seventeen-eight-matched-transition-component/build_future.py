from pathlib import Path
import re,json
r=Path(__file__).resolve().parent;parent=Path('/home/agent/uniform-sixteen-nine-matched-exit-0001');s=(parent/'SixteenNineMatchedExitRestriction.lean').read_text()
ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));decls={m.group(1):s[m.start():ms[i+1].start()if i+1<len(ms)else len(s)].rstrip()for i,m in enumerate(ms)}
prefix='''import SixteenNineMatchedExitRestriction
namespace P196.Research.SeventeenEightMatchedTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
'''+ '\n\n'.join(decls[n]for n in ['row_bit','row_high','row_low','row_ng','row_grow'])
(r/'SOURCE_PREFIX.lean.txt').write_text(prefix)
old=decls['same_next_carries_110_reflected_111_rows'];new=old
ops=[('same_next_carries_110_reflected_111_rows','same_next_carries_111_reflected_111_rows'),('SixteenExitNextRows','SeventeenEightNextRows'),('sixteen_exit_next_rows_scalar','seventeen_eight_next_rows_scalar'),('carry (R U L) (i + 1) = 0','carry (R U L) (i + 1) = 1'),('Q U L (i + 1) = R U L (i + 1) % 10','Q U L (i + 1) = (R U L (i + 1) + 1) % 10')]
for a,b in ops:assert a in new;new=new.replace(a,b)
(r/'FUTURE_PROOF.lean.txt').write_text(new+'\n')
(r/'FUTURE_PROOF_ADAPTATION.json').write_text(json.dumps({'source':'reference/Previous.lean','name_before':'same_next_carries_110_reflected_111_rows','name_after':'same_next_carries_111_reflected_111_rows','before':old,'after':new,'operations':[{'before':a,'after':b}for a,b in ops]},indent=2)+'\n')
