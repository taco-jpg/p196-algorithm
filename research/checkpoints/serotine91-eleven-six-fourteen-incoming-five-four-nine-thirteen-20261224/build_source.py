#!/usr/bin/env python3
from pathlib import Path
import json
p=Path(__file__).resolve().parent
c=json.loads((p/'CONSTRUCTION.json').read_text())
s=''.join(c[k] for k in ['header','copied_helpers','private_proof','canonical_adapter','declaration','body','footer'])
(p/c['target']).write_text(s)
m=c['metadata'];a=m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in m['endpoints'])
(p/'ImportedAudit.lean.txt').write_text(a)
(p/'ENDPOINTS.json').write_text(json.dumps(m,ensure_ascii=False,indent=2)+'\n')
