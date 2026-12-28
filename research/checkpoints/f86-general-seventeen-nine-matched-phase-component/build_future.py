from pathlib import Path
import re,json
r=Path(__file__).resolve().parent;s=Path('/home/agent/uniform-seventeen-eight-matched-0001/SeventeenEightMatchedTransition.lean').read_text()
ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));decls={m.group(1):s[m.start():ms[i+1].start()if i+1<len(ms)else len(s)].rstrip()for i,m in enumerate(ms)}
prefix=s[:s.index('private theorem row_bit')].replace('import SixteenNineMatchedExitRestriction','import SeventeenEightMatchedTransition').replace('namespace P196.Research.SeventeenEightMatchedTransition','namespace P196.Research.SeventeenNineMatchedPhase')+'\n\n'.join(decls[n]for n in ['row_bit','row_high','row_low','row_ng','row_grow'])
(r/'SOURCE_PREFIX.lean.txt').write_text(prefix)
old=decls['same_next_carries_111_reflected_111_rows'];new=old
ops=[('same_next_carries_111_reflected_111_rows','same_next_carries_111_reflected_110_rows'),('SeventeenEightNextRows','SeventeenNineNextRows'),('seventeen_eight_next_rows_scalar','seventeen_nine_next_rows_scalar'),('carry (R U L) (L - (i + 1)) = 1','carry (R U L) (L - (i + 1)) = 0'),('(R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1','(R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 0')]
for a,b in ops:assert a in new;new=new.replace(a,b)
(r/'FUTURE_PROOF.lean.txt').write_text(new+'\n')
(r/'FUTURE_PROOF_ADAPTATION.json').write_text(json.dumps({'source':'reference/Previous.lean','name_before':'same_next_carries_111_reflected_111_rows','name_after':'same_next_carries_111_reflected_110_rows','before':old,'after':new,'operations':[{'before':a,'after':b}for a,b in ops]},indent=2)+'\n')
