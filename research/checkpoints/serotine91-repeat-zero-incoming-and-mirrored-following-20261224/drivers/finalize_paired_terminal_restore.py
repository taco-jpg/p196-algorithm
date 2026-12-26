from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/paired_terminal_restore';records=json.loads((D/'ACCEPTED_RECORDS.json').read_text())
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
providers=[D/'work',R/'research_cache/actual_mirrored_paired_exit_native/attempt2/work',R/'research_cache/mirrored_seventeen_restoration/work']
bindings={};needed={}
for a in records.values():
 s=a['dependency_snapshot']['value'];needed.update(s['original_dependencies'])
 for t in s['accepted_prior_targets']:needed[t['module']]=t
for module,expected in needed.items():
 rel=Path(module.replace('.','/'));found=[]
 for root in providers:
  src=(root/rel).with_suffix('.lean');obj=(root/rel).with_suffix('.olean')
  if src.exists() and obj.exists():
   sp=P(src.read_bytes());op=P(obj.read_bytes());assert sp['sha256']==expected['source_sha256'] and op['sha256']==expected['object_sha256'],module
   item=dict(source_path=str(src),object_path=str(obj),source=sp,object=op)
   if 'trace_sha256' in expected:
    tr=(root/rel).with_suffix('.trace')
    if tr.exists():
     tp=P(tr.read_bytes());assert tp['sha256']==expected['trace_sha256'];item['trace']=tp;item['trace_path']=str(tr)
   found.append(item)
 assert found,module;bindings[module]=dict(expected=expected,actual_copies=found)
closure=set()
def visit(module):
 if module in closure:return
 closure.add(module)
 candidates=[(p/Path(module.replace('.','/'))).with_suffix('.lean') for p in providers];src=next(p for p in candidates if p.exists())
 for dep in re.findall(r'^import\s+(\S+)',src.read_text(),re.M):
  if dep.startswith('P196.'):visit(dep)
for a in records.values():visit(a['module'])
assert closure<=set(bindings)|{a['module'] for a in records.values()}
value=dict(schema='p196-accepted-paired-terminal-exact-restoration-v1',status='PASS_EXACT_OLD_SOURCE_OBJECT_AND_ALL_ORIGINAL_PROVIDER_BINDINGS',accepted_state='a86f36bc27d4d5ce7ec0c7a0c2c2d9e43c04daaf',accepted_carrier='12f9b046bdc586af0f6b0376bbeae8983007a561',root_admission='196ca5ea8c3d57516b86449293795b2a29535df8',restored=[dict(module=a['module'],source=a['source'],object=a['object']) for a in records.values()],original_records=P((D/'ACCEPTED_RECORDS.json').read_bytes()),all_original_bindings=bindings,actual_import_closure=sorted(closure),old_native=0,old_replay=0,qualification='Whole old source/object bytes were restored and matched to accepted original records. All original provider identities, including Foundation source/object/trace where held, are checked without executing old targets.')
(D/'RESTORATION.json').write_text(json.dumps(value,indent=2)+'\n');print(json.dumps(dict(restoration=P((D/'RESTORATION.json').read_bytes()),restored=2,original_bindings=len(bindings),import_closure=len(closure),old_native=0)))
