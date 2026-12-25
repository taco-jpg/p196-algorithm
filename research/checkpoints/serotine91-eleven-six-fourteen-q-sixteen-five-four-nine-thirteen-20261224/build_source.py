from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
s=c['header']+c['helpers']+c['decl']+' := by\n'+c['body']+'\n#print axioms '+c['name']+'\n\nend '+c['module']+'\n'
a=c['auditHeader']+c['example']+'\n#print axioms '+c['module']+'.'+c['name']+'\n'
(p/'ElevenSixFourteenQSixteenFiveFourNineThirteen.lean.txt').write_text(s)
(p/'ImportedAudit.lean.txt').write_text(a)
print(json.dumps({n:{'bytes':len(v.encode()),'sha256':hashlib.sha256(v.encode()).hexdigest()} for n,v in [('source',s),('audit',a)]}))
