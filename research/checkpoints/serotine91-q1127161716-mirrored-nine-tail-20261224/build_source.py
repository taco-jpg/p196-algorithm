from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
source=c['header']+c['helpers']+'\n\n'.join(d['declaration']+' := by\n'+d['body'] for d in c['declarations'])+'\n'+''.join('#print axioms '+e+'\n' for e in c['endpoints'])+'\nend '+c['module']+'\n'
audit=c['auditHeader']+'\n'.join(c['examples'])+'\n'+''.join('#print axioms '+c['module']+'.'+e+'\n' for e in c['endpoints'])
(p/'Q1127161716MirroredNineTailStep.lean.txt').write_text(source)
(p/'ImportedAudit.lean.txt').write_text(audit)
print(json.dumps({n:{'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()} for n,s in [('source',source),('audit',audit)]}))

