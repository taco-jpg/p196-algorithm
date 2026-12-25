from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
source=c['header']+c['helpers']+c['decl']+' := by\n'+c['body']+'\n#print axioms '+c['name']+'\n\nend '+c['module']+'\n'
audit=c['auditHeader']+c['example']+'\n#print axioms '+c['module']+'.'+c['name']+'\n'
(p/'ElevenSixFourteenQSixteenFiveFourTwelve.lean.txt').write_text(source)
(p/'ImportedAudit.lean.txt').write_text(audit)
print(json.dumps({n:{'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()} for n,s in [('source',source),('audit',audit)]}))

