#!/usr/bin/env python3
"""Freeze new source/evidence bytes; no encoder, proof, old control or query."""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess
import yaml
HERE=Path(__file__).resolve().parent;WORK=HERE.parents[1];PACKET=HERE/'packet'
OLDROOT=WORK/'inactive_profile_constructor/derivative';OLD=OLDROOT/'packet'
PARENT='d9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'
PREDECESSOR='7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'
REPLACED={'dfa196_search/'+n for n in ['run_actual196_direct36_profile.py','direct36_profile_records.py','prefix_exclusion_direct36_profile.py','direct36_profile_binding.json']}
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def read(p):return json.loads(p.read_bytes())
def bound(p,h):
 need(p.is_file() and not p.is_symlink(),'Regular pinned file required: '+str(p));b=p.read_bytes();need(sha(b)==h,'Pinned bytes differ: '+str(p));return b
def put(p,b):
 need(not p.is_symlink() and (not p.exists() or p.read_bytes()==b),'Changed frozen output: '+str(p));p.parent.mkdir(parents=True,exist_ok=True)
 if not p.exists():p.write_bytes(b)
def source_union(args,old,delta,proof):
 groups=[('unchanged36profile',OLD/'source',[r for r in old['files'] if r['path'] not in REPLACED]),
  ('new36reverse',PACKET/'source',delta['files']),
  ('accepted1_4',args.proof_root/'source',[{'path':n,**v} for n,v in proof['source_files'].items()])]
 need([len(g[2]) for g in groups]==[229,6,29],'Source union input counts')
 union={};origins={};overlaps=[]
 for label,root,rows in groups:
  need(len(rows)==len({r['path'] for r in rows}),'Duplicate source path')
  for r in rows:
   n=r['path'];p=Path(n);need(not p.is_absolute() and '..' not in p.parts,'Unsafe path')
   b=bound(root/p,r['sha256']);need(len(b)==r['bytes'],'Source size')
   if n.endswith('.py'):ast.parse(b,filename=n)
   if n in union:need(union[n]==b,'Conflicting overlap');overlaps.append(n)
   union[n]=b;origins.setdefault(n,[]).append(label)
 need(len(union)==263 and overlaps==['dfa196_search/reverse_profile_gate.py'],'Exact263-source union')
 for n,b in union.items():put(PACKET/'source'/n,b)
 need({str(p.relative_to(PACKET/'source')) for p in (PACKET/'source').rglob('*') if p.is_file()}==set(union),'Unexpected source')
 rows=[{'path':n,'bytes':len(b),'sha256':sha(b),'origins':origins[n]} for n,b in sorted(union.items())]
 put(PACKET/'source_overlay_readback.json',enc({'status':'PASS_EXACT_INERT_SOURCE_OVERLAY','source_files':263,'source_groups':44,'files':rows,'overlaps':overlaps,'proof_calls':0,'native_queries':0}))
 return rows
def operations():
 root=PACKET;ops=read(root/'operations_derivation.json');need(ops['status']=='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW' and len(ops['files'])==5,'Five inert wrappers required')
 contract=read(root/'operations_contract.json');need(sha((root/'operations_contract.json').read_bytes())==ops['operations_contract_sha256'],'Exact operations contract')
 need(contract['source_files']==263 and contract['source_groups']==44 and contract['combined_proof_bindings']==211,'Complete inventory contract')
 need(contract['resources']=={'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512},'Unchanged limits')
 checks=[];bash_count=0
 for row in ops['files']:
  n=row['path'];b=bound(root/n,row['sha256']);need(len(b)==row['bytes'],'Operation size');text=b.decode();inverse=text;delta=ops['deltas'][n]
  need(delta['child_sha256']==row['sha256'] and delta['inverse']=='EXACT','Declared exact operation inverse')
  for e in reversed(delta['edits']):
   need(inverse.count(e['after'])==e['occurrences'],'Inverse occurrence count');inverse=inverse.replace(e['after'],e['before'])
  original=bound(OLD/delta['parent_path'],delta['parent_sha256']);need(inverse.encode()==original,'Exact original wrapper inverse')
  if n.endswith('.py'):ast.parse(b,filename=n)
  else:
   y=yaml.load(text,Loader=yaml.BaseLoader)
   need(y['on']['push']['branches']==['research/41ada-actual196-direct36-reverse-profile'] and y['concurrency']['cancel-in-progress']=='false','Owned workflow scope')
   for job in y['jobs'].values():
    need(job['if']=='github.run_attempt == 1','First-attempt guard')
    for step in job['steps']:
     if 'run' in step:subprocess.run(['bash','-n'],input=step['run'].encode(),check=True,capture_output=True);bash_count+=1
   need('            reproduction/actual196_direct36_profile_41ada\n' in text and '            reproduction/actual196_direct36_reverse_profile_41ada\n' in text,'Parent/new checkouts')
  checks.append({**row,'parent_path':delta['parent_path'],'parent_sha256':delta['parent_sha256'],'inverse':'EXACT'})
 for path in (HERE/'operations_history').rglob('*'):
  if path.is_file():put(PACKET/'operations_history'/path.relative_to(HERE/'operations_history'),path.read_bytes())
 put(PACKET/'operations_static_checks.json',enc({'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES','files':checks,'bash_syntax_blocks':bash_count,'proof_calls':0,'native_queries':0}))
 return contract
def provenance(args):
 names=['incoming_profile_pin.json','incoming_profile_proof_readback.json','anchored_successor_pin.json','anchored_successor_proof_readback.json','reachable_cutoff_pin.json','reachable_cutoff_proof_readback.json','inactive_tail_pin.json','inactive_tail_proof_readback.json','inactive_tail_binding_manifest.json','inactive_profile_pin.json','inactive_profile_proof_readback.json','inactive_profile_binding_manifest.json']
 copies={n:OLD/n for n in names}
 copies.update({'reverse_profile_pin.json':args.proof_root/'reverse_profile_pin.json','reverse_profile_proof_readback.json':args.proof_readback,
  'reverse_profile_binding_manifest.json':args.proof_root/'binding_manifest.json','reviews/reverse_profile_gate.json':args.proof_review,
  'reviews/reverse_profile_adapter.json':args.adapter_review,'reviews/reverse_profile_controls.json':args.control_review,
  'reverse_profile_controls/result.json':args.controls,'reverse_profile_controls/run_reverse_collector_controls.py':args.control_source,
  'source_history/derive_source.py':HERE/'derive_source.py','source_history/derive_operations.py':HERE/'derive_operations.py',
  'source_history/assemble_packet.py':Path(__file__),'source_history/author_assembler.py':HERE/'author_assembler.py',
  'source_history/assembler_derivation.json':HERE/'operations_history/assembler_derivation.json',
  'history/original36profile/manifest.json':OLD/'manifest.json','history/original36profile/preparation_pass.json':OLDROOT/'preparation_result/preparation_pass.json',
  'history/original36profile/source_review.json':OLDROOT/'review/full_packet_attempt_0001/source_review.json',
  'predecessor_readback.json':OLDROOT/'terminal_result/original_terminal_readback.json'})
 for folder in ['new_adapter_controls','reachable_run_copy','inactive_tail_controls','inactive_tail_run_copy','inactive_profile_controls','inactive_profile_run_copy','reviews']:
  for p in (OLD/folder).rglob('*'):
   if p.is_file():copies[folder+'/'+str(p.relative_to(OLD/folder))]=p
 for p in (HERE/'source_history').rglob('*'):
  if p.is_file():copies['source_history/'+str(p.relative_to(HERE/'source_history'))]=p
 for p in OLD.rglob('*'):
  if p.is_file() and not str(p.relative_to(OLD)).startswith('source/'):
   copies['history/original36profile/'+str(p.relative_to(OLD))]=p
 for n in REPLACED:copies['history/original36profile/sources/'+str(Path(n).relative_to('dfa196_search'))]=OLD/'source'/n
 for n in ['reverse_profile_gate_pin.json','reverse_profile_gate_identity.json']:copies['reverse_profile_run_copy/'+n]=args.proof_readback.parent/'copied_run'/n
 for n,p in copies.items():put(PACKET/n,p.read_bytes())
 need(sha((PACKET/'predecessor_readback.json').read_bytes())==PREDECESSOR,'Original terminal result')
def main():
 p=argparse.ArgumentParser()
 for n in ['proof-root','proof-readback','proof-review','controls','control-source','control-review','adapter-review']:p.add_argument('--'+n,type=Path,required=True)
 args=p.parse_args();need(not (PACKET/'manifest.json').exists(),'Preserve completed packet assembly')
 old=json.loads(bound(OLD/'manifest.json',PARENT));delta_raw=(PACKET/'source_derivation.json').read_bytes();delta=json.loads(delta_raw)
 proof_raw=args.proof_readback.read_bytes();proof=json.loads(proof_raw);pin_raw=(args.proof_root/'reverse_profile_pin.json').read_bytes()
 controls_raw=args.controls.read_bytes();controls=json.loads(controls_raw)
 need(proof['status']=='PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK' and proof['module_count']==1 and proof['endpoint_count']==4 and
      proof['source_file_count']==len(proof['source_files'])==29 and proof['copied_file_count']==len(proof['copied_files'])==31 and
      proof['original_inputs_unchanged'] is True,'Actual new1/4 metadata result')
 need(delta['proof_pin_sha256']==proof['pin_sha256']==sha(pin_raw) and delta['proof_guard_sha256']==proof['guard_sha256'] and
      delta['proof_readback_sha256']==sha(proof_raw) and delta['controls_sha256']==sha(controls_raw),'Exact derivation inputs')
 need(controls['status']=='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS' and controls['input_files_unchanged'] is True and
      controls['old_controls_repeated']==controls['solver_calls']==controls['native_queries']==controls['Lean_calls']==0 and
      controls['script_sha256']==sha(args.control_source.read_bytes()) and controls['control_review_sha256']==sha(args.control_review.read_bytes()),
      'Complete original new-control execution required')
 source_rows=source_union(args,old,delta,proof);contract=operations();provenance(args)
 manifest={k:v for k,v in old.items() if k!='files'}
 manifest.update(schema='p196-reverse-profile-direct36-v1',states=36,parent_states=36,
  parent_source_commit='743d8932ba21192f39e7b144edfb29d93678dea9',structural_predecessor_result_commit='6d45f5632b63da5b23c742340c41149969bc393e',
  structural_predecessor_is_not_sample_probe_lineage=True,reverse_profile_order=True,reverse_profile_lean_status='FULL_PASS_1_SOURCE_4_ENDPOINTS',
  reverse_profile_clauses=90720,reverse_profile_new_variables=0,reverse_profile_literals=524880,reverse_profile_maximum_clause_length=12,
  prepare_source_sha256=sha((PACKET/'prepare.py').read_bytes()),source_derivation_sha256=sha(delta_raw),predecessor_readback_sha256=PREDECESSOR,
  reverse_profile_proof_pin_sha256=sha(pin_raw),reverse_profile_proof_readback_sha256=sha(proof_raw),reverse_profile_controls_sha256=sha(controls_raw),
  reverse_profile_adapter_controls={'path':'reverse_profile_controls/result.json','sha256':sha(controls_raw),
   'program_path':'reverse_profile_controls/run_reverse_collector_controls.py','program_sha256':sha(args.control_source.read_bytes()),
   'source_review_path':'reviews/reverse_profile_controls.json','source_review_sha256':sha(args.control_review.read_bytes()),
   'completed_once_before_packet':True,'repeated_here':False},files=[{k:r[k] for k in ['path','bytes','sha256']} for r in source_rows])
 for key,value in contract['manifest_updates'].items():need(manifest[key]==value,'Manifest and operations contract differ: '+key)
 put(PACKET/'manifest.json',enc(manifest))
 put(PACKET/'README.md',b'# Distinct36 canonical reverse-collector constructor\n\nThis inert packet preserves every original196 closure, safety, seed, 6805 refinements, 213 prefix exclusions, native proof capture and independent candidate check. The five inherited proof groups remain exact; separate accepted ProfileCollectorReverse1/4 supplies canonical reverse implications with the same supported witnesses. At N36 the new block adds 90720 clauses and 524880 literals, with no new variables or cutoff choice. The prior original36_profile query ended UNKNOWN and is not repeated. The structural predecessor remains separate from the original sample/probe lineage. No invariant, full numeric-CNF equivalence or P196 decision is asserted.\n')
 rows=[]
 for path in sorted(PACKET.rglob('*')):
  if path.is_file():
   b=path.read_bytes();rows.append({'path':str(path.relative_to(PACKET)),'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
 summary={'status':'PASS_EXACT_SOURCE_PACKET_FROZEN','source_files':263,'source_groups':44,'packet_files':len(rows),'packet_bytes':sum(x['bytes'] for x in rows),
  'manifest_sha256':sha((PACKET/'manifest.json').read_bytes()),'native_queries':0,'proof_calls':0,'controls_repeated':False,'P196':'UNRESOLVED'}
 put(HERE/'packet_inventory.json',enc(rows));put(HERE/'packet_freeze_readback.json',enc(summary));print(json.dumps(summary))
if __name__=='__main__':main()
