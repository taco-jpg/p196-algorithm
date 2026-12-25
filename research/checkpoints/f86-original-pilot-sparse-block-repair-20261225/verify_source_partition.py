#!/usr/bin/env python3
"""Static proof-source/partition audit only; never runs Lean or a numeric predicate."""
from pathlib import Path
import difflib,hashlib,json,re
P=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
pins=json.loads((P/'SOURCE_INPUT_PINS.json').read_bytes())
for name,pin in pins.items():
 f=P/name;b=f.read_bytes()
 if len(b)==pin['bytes']+1 and sha(b[:-1])==pin['sha256']:
  f.write_bytes(b[:-1]);b=b[:-1]
 assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],name
old=(P/'prior/Pilot129.lean.txt').read_text()
new=(P/'Pilot129.lean.txt').read_text()
part=json.loads((P/'BLOCK_PARTITION.json').read_bytes())
assert re.findall(r'^import .+$',old,re.M)==re.findall(r'^import .+$',new,re.M)
assert re.findall(r'^set_option .+$',old,re.M)==re.findall(r'^set_option .+$',new,re.M)
assert not re.search(r'\b(?:sorry|axiom|unsafe|native_decide)\b',new)
ns='namespace PeriodicCapReturn.Full684QuadCertificate.Cut2'
oldprefix=old[old.index(ns):old.index('theorem row129_checked')]
newprefix=new[new.index(ns):new.index('private def pilotEntryCheck')]
assert oldprefix==newprefix
oldtail=old[old.index('theorem row129_checked'):]
newtail=new[new.index('theorem row129_checked'):].replace(
 'pilotRows periodEntries 2 129 sparse_row129_checked',
 'pilotRows periodEntries 2 129 (by decide)')
assert oldtail==newtail
needle='nodeAtB pilotCertificate 2 129\n    (PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.unpackedCode e.code)'
assert needle in new
pat=r'private theorem (pilot_block_\d+) :\n    Phase129\.entries\.all pilotEntryCheck (\d+) (\d+)=true := by decide'
matches=re.findall(pat,new)
assert len(matches)==47==new.count(':= by decide')
leaf={name:(int(lo),int(hi)) for name,lo,hi in matches}
expected={r['name']:(r['lo'],r['hi']) for r in part['half_open_intervals']}
assert leaf==expected and len(leaf)==len(matches)
ordered=list(leaf.values())
assert ordered[0][0]==0 and ordered[-1][1]==1473
assert all(0<hi-lo<=32 for lo,hi in ordered)
assert all(a[1]==b[0] for a,b in zip(ordered,ordered[1:]))
assert sum(hi-lo for lo,hi in ordered)==1473
assert 'private theorem pilotEntries_size : Phase129.entries.size=1473 := rfl' in new
expr=new[new.index('  exact\n',new.index('private theorem sparse_row129_checked'))+len('  exact\n'):new.index('\n\ntheorem row129_checked')]
tokens=re.findall(r'\(|\)|[A-Za-z_][A-Za-z0-9_.]*|\d+',expr)
pos=0;visited=[]
def parse():
 global pos
 tok=tokens[pos];pos+=1
 if tok in leaf:
  visited.append(tok);return leaf[tok]
 assert tok=='('
 assert tokens[pos:pos+3]==['all_range_join','Phase129.entries','pilotEntryCheck']
 pos+=3
 lo,mid,hi=map(int,tokens[pos:pos+3]);pos+=3
 left=parse();right=parse()
 assert left==(lo,mid) and right==(mid,hi)
 assert tokens[pos]==')';pos+=1
 return (lo,hi)
assert parse()==(0,1473) and pos==len(tokens)
assert len(visited)==47 and set(visited)==set(leaf)
assert len((P/'Full684QuadCut2Pilot129.md').read_text().splitlines())==13
diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),
 fromfile='prior/Pilot129.lean.txt',tofile='Pilot129.lean.txt'))
with (P/'source_delta.patch').open('x') as f:f.write(diff)
receipt={
 'status':'PASS_STATIC_SOURCE_INVERSE_AND_EXACT_INTERVAL_COVERAGE_ONLY',
 'old_source_sha256':sha(old.encode()),'new_source_sha256':sha(new.encode()),
 'source_delta_sha256':sha(diff.encode()),'piece_count':47,'range':[0,1473],
 'maximum_entries_per_piece':32,'balanced_join_leaves_exactly_once':True,
 'public_statement_imports_options_and_original_definitions_unchanged':True,
 'full_certificate_inside_each_nodeAtB':True,
 'source_data_or_physical_predicate_recomputed':False,
 'Lean_compilation_or_kernel_replay_performed':False,
 'mathematical_acceptance':False,'P196_resolved':False,
 'auditor_source_sha256':sha(Path(__file__).read_bytes())}
raw=(json.dumps(receipt,indent=2,sort_keys=True)+'\n').encode()
with (P/'STATIC_SOURCE_AUDIT.json').open('xb') as f:f.write(raw)
print(json.dumps({'source':receipt['new_source_sha256'],'receipt_sha256':sha(raw),'receipt_bytes':len(raw),'delta_bytes':len(diff.encode())}))

