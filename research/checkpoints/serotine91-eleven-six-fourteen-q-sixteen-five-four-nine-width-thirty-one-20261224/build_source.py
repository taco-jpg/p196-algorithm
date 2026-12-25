from pathlib import Path
import json
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
s=''.join(c['sections'][k] for k in c['section_order'])
m=c['metadata']
a=m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints'])
(p/c['source_filename']).write_text(s)
(p/'ImportedAudit.lean.txt').write_text(a)
