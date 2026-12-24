#!/usr/bin/env python3
"""Read-only inverse audit of this exact six-edit source derivation."""
import hashlib,json
from pathlib import Path
p=Path(__file__).resolve().parent
d=json.loads((p/'source_derivation.json').read_text())
b=(p/'history/SavedRup20169Original.lean.txt').read_bytes()
if hashlib.sha256(b).hexdigest()!=d['original_sha256']: raise ValueError('Original source differs')
s=b.decode()
for r in d['changes']:
 if s.count(r['before'])!=r['occurrences']: raise ValueError('Edit count differs')
 s=s.replace(r['before'],r['after'])
actual=(p/'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20170Original.lean').read_bytes()
if s.encode()!=actual or hashlib.sha256(actual).hexdigest()!=d['source_sha256']:
 raise ValueError('Derived source differs')
for r in reversed(d['changes']):
 if s.count(r['after'])!=r['occurrences']: raise ValueError('Inverse count differs')
 s=s.replace(r['after'],r['before'])
if s.encode()!=b: raise ValueError('Inverse differs')
print('EXACT_SOURCE_INVERSE_ONLY_NO_PROOF')
