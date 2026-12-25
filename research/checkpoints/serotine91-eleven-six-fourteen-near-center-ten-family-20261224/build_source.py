import json
from pathlib import Path
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
(p/c['source_filename']).write_text(''.join(c['sections']))
m=c['metadata']
(p/'ImportedAudit.lean.txt').write_text(m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']))
