#!/usr/bin/env python3
"""Read-only exact source-inverse audit; no Lean or formula evaluation."""
import hashlib,json
from pathlib import Path
p=Path(__file__).resolve().parent
d=json.loads((p/'source_derivation.json').read_text())
m=json.loads((p/'source_manifest.json').read_text())
b=(p/'history/SavedRup20170Original.lean.txt').read_bytes()
if hashlib.sha256(b).hexdigest()!=d['accepted_template_sha256']: raise ValueError('Original pin')
header='import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse\nimport P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings\n\n'
parts={}
for row in d['instances']:
 s=b.decode()
 for r in row['changes']:
  if s.count(r['before'])!=r['occurrences']: raise ValueError('Forward count')
  s=s.replace(r['before'],r['after'])
 if hashlib.sha256(s.encode()).hexdigest()!=row['source_sha256']: raise ValueError('Instance pin')
 parts[row['saved_action_id']]=s
 for r in reversed(row['changes']):
  if s.count(r['after'])!=r['occurrences']: raise ValueError('Inverse count')
  s=s.replace(r['after'],r['before'])
 if s.encode()!=b: raise ValueError('Inverse bytes')
for row in m['modules']:
 s=header+'\n'.join(parts[i][len(header):] for i in row['saved_ids'])
 f=p/'sources'/Path(*row['module'].split('.')).with_suffix('.lean')
 if s.encode()!=f.read_bytes() or hashlib.sha256(s.encode()).hexdigest()!=row['sha256']:
  raise ValueError('Grouped source differs')
print('EXACT_32_SOURCE_INVERSES_ONLY_NO_PROOF')
