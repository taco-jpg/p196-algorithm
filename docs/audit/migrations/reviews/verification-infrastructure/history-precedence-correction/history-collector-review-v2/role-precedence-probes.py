#!/usr/bin/env python3
"""Independent, metadata-only source-selection probes against the frozen auditor."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest import mock

ROOT=Path(__file__).resolve().parent
INPUT=ROOT/'input'
sys.dont_write_bytecode=True
sys.path.insert(0,str(INPUT/'frozen-tools'))
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path)
 module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
before=load('history_before_review',INPUT/'before/tools/checkpoint_history.py')
after=load('history_after_review',INPUT/'after/tools/checkpoint_history.py')
auditor=load('checkpoint_auditor_review',INPUT/'frozen-tools/audit_checkpoints.py')
auditor_bytes=(INPUT/'frozen-tools/audit_checkpoints.py').read_bytes()
A='1'*40; B='2'*40
SOURCE_ROW={'sha256':'0'*64,'bytes':1}
NAMED_ROW={'path':'proof.bin',**SOURCE_ROW}

def fixture(value,name,moves=()):
 temp=tempfile.TemporaryDirectory(prefix='p196-history-role-review-')
 root=Path(temp.name)
 contents={
  'tools/audit_checkpoints.py':auditor_bytes,
  'docs/history/physical_migration.json':json.dumps({'schema_version':1,
       'base_commit':'4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1','moves':list(moves)}).encode(),
  name:json.dumps(value).encode(),
  str(Path(name).parent/'proof.bin'):b'x',
  'docs/audit/preservation_changes.json':b'"'+b'x'*175162+b'"',
 }
 for relative,raw in contents.items():
  p=root/relative;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
 return temp,root

def collected(module,root,name):
 with mock.patch.object(module.subprocess,'check_output',return_value=(name+'\0').encode()):
  return module.required_commits(root)

def audit_lookups(root,name,role=None):
 lookups=[]
 def command(args,**kwargs):
  assert args[:2]==['git','show'],args
  lookups.append(args[2])
  return subprocess.CompletedProcess(args,1,b'',b'fixture: pinned history unavailable')
 with mock.patch.object(auditor,'ROOT',root),mock.patch.object(auditor,'DATA',root/'docs/audit'),mock.patch.object(auditor.subprocess,'run',side_effect=command):
  result=auditor._run_snapshot(False,inventory=[name],selected_manifests=[name],include_summary=False,
       validator_roles={name:role or name})
 return lookups,result

cases=[
 ('generic source_files precedence',{'source_commit':A,'verified_source_commit':B,'source_files':{'proof.bin':SOURCE_ROW},'sources':{'label':NAMED_ROW}},'manifest.json',A),
 ('malformed source_files falls through to named sources',{'source_commit':A,'verified_source_commit':B,'source_files':{'proof.bin':{'sha256':'invalid'}},'sources':{'label':NAMED_ROW}},'manifest.json',B),
 ('source_files does not use verified fallback',{'verified_source_commit':B,'source_files':{'proof.bin':SOURCE_ROW},'sources':{'label':NAMED_ROW}},'manifest.json',None),
 ('named sources does not use source_commit fallback',{'source_commit':A,'sources':{'label':NAMED_ROW}},'manifest.json',None),
 ('ordinary files dict precedes source_files',{'source_commit':A,'files':{'proof.bin':SOURCE_ROW},'source_files':{'proof.bin':SOURCE_ROW}},'manifest.json',None),
 ('ordinary files list precedes source_files',{'source_commit':A,'files':[NAMED_ROW],'source_files':{'proof.bin':SOURCE_ROW}},'manifest.json',None),
 ('valid strict additive map permits source_files',{'schema':'p196-labelled21-query-source-manifest-v1','source_commit':A,'files':{'proof.bin':SOURCE_ROW},'source_files':{'proof.bin':SOURCE_ROW}},'manifest.json',A),
 ('transport entries consume metadata before source_files',{'entries':[],'source_commit':A,'source_files':{'proof.bin':SOURCE_ROW}},'manifest.json',None),
 ('progress role consumes metadata before source_files',{'role':'partial-build-progress; not a theorem or verification receipt','source_commit':A,'source_files':{'proof.bin':SOURCE_ROW}},'manifest.json',None),
 ('named source_manifest generic source_files precedence',{'source_commit':A,'verified_source_commit':B,'source_files':{'proof.bin':SOURCE_ROW}},'source_manifest.json',A),
]
rows=[]
for label,value,basename,expected in cases:
 name='research/role/'+basename
 temp,root=fixture(value,name)
 try:
  commits=collected(after,root,name);lookups,observed=audit_lookups(root,name)
  actual={item.split(':',1)[0] for item in lookups}
  assert actual==({expected} if expected else set()),(label,actual,expected)
  required={value for value in commits if value in {A,B}}
  rows.append({'case':label,'auditor_required':sorted(actual),'collector_selected':sorted(required),
               'all_auditor_contexts_collected':actual<=required,'no_unused_fixture_contexts':required==actual,
               'auditor_snapshot_lookups':lookups,'auditor_record_roles':[row['role'] for row in observed['records']]})
 finally:temp.cleanup()

value={'source_commit':A,'verified_source_commit':B,'source_files':{'proof.bin':SOURCE_ROW}}
old='reports/research/Example/manifest.json';new='research/role/source_manifest.json'
temp,root=fixture(value,new,[{'old_path':old,'new_path':new}])
try:
 commits=collected(after,root,new);lookups,_=audit_lookups(root,new,old)
 original_role={'old_path':old,'new_path':new,'selected_role':after.selected_manifests({'moves':[{'old_path':old,'new_path':new}]},{new})[new],
                'auditor_snapshot_lookups':lookups,'source_commit_collected':A in commits,'unused_verified_commit_collected':B in commits}
 assert original_role['selected_role']==old and A in commits and B not in commits
finally:temp.cleanup()

raw=(INPUT/'evidence/aaec-right-gate-original.json').read_bytes();aaec=json.loads(raw)
name='reports/research/AAECCanonicalRightGate/manifest.json'
temp,root=fixture(aaec,name)
try:
 old=collected(before,root,name);new=collected(after,root,name);lookups,result=audit_lookups(root,name)
 preservation=[row for row in result['records'] if row['declared_path']=='docs/audit/preservation_changes.json']
 aaec_result={'manifest_sha256':hashlib.sha256(raw).hexdigest(),'manifest_bytes':len(raw),
  'source_commit':aaec['source_commit'],'source_file_count':len(aaec['source_files']),
  'before_collected':aaec['source_commit'] in old,'after_collected':aaec['source_commit'] in new,
  'auditor_snapshot_lookups':lookups,'preservation_record':preservation,
  'fixture_preservation_bytes':175164,'original_preservation_bytes':aaec['source_files']['docs/audit/preservation_changes.json']['bytes']}
 assert not aaec_result['before_collected'] and aaec_result['after_collected']
 assert aaec['source_commit']+':docs/audit/preservation_changes.json' in lookups
finally:temp.cleanup()

before_tree=ast.parse((INPUT/'before/tools/checkpoint_history.py').read_bytes())
after_tree=ast.parse((INPUT/'after/tools/checkpoint_history.py').read_bytes())
functions=lambda tree:{node.name:ast.dump(node,include_attributes=False) for node in tree.body if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))}
old_functions,new_functions=functions(before_tree),functions(after_tree)
unchanged={name:old_functions[name]==new_functions[name] for name in ('identity','write_receipt','ensure_commit','main')}
assert all(unchanged.values())
result={'schema_version':1,'generic_role_cases':rows,'original_path_role_probe':original_role,
        'actual_aaec_manifest':aaec_result,'unchanged_function_ast':unchanged,
        'network_executed':False,'native_executed':False,'full_historical_audit_executed':False,
        'scope':'Collection and scoped auditor source-role dispatch only; unavailable-history rows are expected synthetic outcomes.'}
(ROOT/'role-precedence-probes.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'generic_role_cases':rows,'aaec_before_collected':aaec_result['before_collected'],
                  'aaec_after_collected':aaec_result['after_collected'],'original_role_retained':original_role,
                  'unchanged_function_ast':unchanged},indent=2))
