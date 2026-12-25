import json
from pathlib import Path
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
s=c['header']+c['physical']+c['decl']+':= by\n'+c['body']+'\nend '+c['module']+'\n'
a=c['auditHeader']+c['example'].rstrip()+'\n\n#print axioms '+c['module']+'.'+c['name']+'\n'
m={'module':c['module'],'endpoints':[c['module']+'.'+c['name']],'type_examples':[c['example']],'audit_header':c['auditHeader'],'audit_layout':'batched'}
(p/'ElevenSixFourteenQSixteenFiveNineThirteen.lean.txt').write_text(s)
(p/'ImportedAudit.lean.txt').write_text(a)
(p/'ENDPOINTS.json').write_text(json.dumps(m,ensure_ascii=False,indent=2)+'\n')
