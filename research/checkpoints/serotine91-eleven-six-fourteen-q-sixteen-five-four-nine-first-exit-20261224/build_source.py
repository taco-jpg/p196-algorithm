from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
s=c['header']+'\n'.join(d['declaration']+' := by\n'+d['body'] for d in c['declarations'])+'\nend '+c['module']+'\n\n'+''.join('#print axioms '+e+'\n' for e in c['endpoints'])
a=c['auditHeader']+'\n'.join(c['examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in c['endpoints'])
(p/'ElevenSixFourteenQSixteenFiveFourNineFirstExit.lean.txt').write_text(s)
(p/'ImportedAudit.lean.txt').write_text(a)
print(json.dumps({n:{'bytes':len(v.encode()),'sha256':hashlib.sha256(v.encode()).hexdigest()} for n,v in [('source',s),('audit',a)]}))
