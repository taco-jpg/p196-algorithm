#!/usr/bin/env python3
"""Freeze new source/evidence bytes; no encoder, proof, old control or query."""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess
import yaml
HERE=Path(__file__).resolve().parent;WORK=HERE.parents[1];PACKET=HERE/'packet'
OLDROOT=WORK/'inactive_tail_constructor/derivative';OLD=OLDROOT/'packet'
PARENT='db1bb8f3bfa7faf3b9ad4b92368545bc3cef4b85e331d761b419231909abfc11'
PREDECESSOR='8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'
REPLACED={'dfa196_search/'+n for n in ['run_actual196_direct36_tail.py','direct36_tail_records.py','prefix_exclusion_direct36_tail.py','direct36_tail_binding.json']}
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
 groups=[('unchanged36tail',OLD/'source',[r for r in old['files'] if r['path'] not in REPLACED]),
  ('new36profile',PACKET/'source',delta['files']),
  ('accepted1_9',args.proof_root/'source',[{'path':n,**v} for n,v in proof['source_files'].items()])]
 need([len(g[2]) for g in groups]==[200,7,27],'Source union input counts')
 union={};origins={};overlaps=[]
 for label,root,rows in groups:
  need(len(rows)==len({r['path'] for r in rows}),'Duplicate source path')
  for r in rows:
   n=r['path'];p=Path(n);need(not p.is_absolute() and '..' not in p.parts,'Unsafe path')
   b=bound(root/p,r['sha256']);need(len(b)==r['bytes'],'Source size')
   if n.endswith('.py'):ast.parse(b,filename=n)
   if n in union:need(union[n]==b,'Conflicting overlap');overlaps.append(n)
   union[n]=b;origins.setdefault(n,[]).append(label)
 need(len(union)==233 and overlaps==['dfa196_search/inactive_profile_gate.py'],'Exact233-source union')
 for n,b in union.items():put(PACKET/'source'/n,b)
 need({str(p.relative_to(PACKET/'source')) for p in (PACKET/'source').rglob('*') if p.is_file()}==set(union),'Unexpected source')
 rows=[{'path':n,'bytes':len(b),'sha256':sha(b),'origins':origins[n]} for n,b in sorted(union.items())]
 put(PACKET/'source_overlay_readback.json',enc({'status':'PASS_EXACT_INERT_SOURCE_OVERLAY','source_files':233,'source_groups':40,'files':rows,'overlaps':overlaps,'proof_calls':0,'native_queries':0}))
 return rows
def operations():
 root=PACKET;ops=read(root/'operations_derivation.json');need(ops['status']=='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW' and len(ops['files'])==5,'Five inert wrappers required')
 contract=read(root/'operations_contract.json');need(sha((root/'operations_contract.json').read_bytes())==ops['operations_contract_sha256'],'Exact operations contract')
 need(contract['source_files']==233 and contract['source_groups']==40 and contract['combined_proof_bindings']==182,'Complete inventory contract')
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
   need(y['on']['push']['branches']==['research/41ada-actual196-direct36-profile'] and y['concurrency']['cancel-in-progress']=='false','Owned workflow scope')
   for job in y['jobs'].values():
    need(job['if']=='github.run_attempt == 1','First-attempt guard')
    for step in job['steps']:
     if 'run' in step:subprocess.run(['bash','-n'],input=step['run'].encode(),check=True,capture_output=True);bash_count+=1
   need('            reproduction/actual196_direct36_tail_41ada\n' in text and '            reproduction/actual196_direct36_profile_41ada\n' in text,'Parent/new checkouts')
  checks.append({**row,'parent_path':delta['parent_path'],'parent_sha256':delta['parent_sha256'],'inverse':'EXACT'})
 for path in (HERE/'operations_history').rglob('*'):
  if path.is_file():put(PACKET/'operations_history'/path.relative_to(HERE/'operations_history'),path.read_bytes())
 put(PACKET/'operations_static_checks.json',enc({'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES','files':checks,'bash_syntax_blocks':bash_count,'proof_calls':0,'native_queries':0}))
 return contract
def provenance(args):
 names=['incoming_profile_pin.json','incoming_profile_proof_readback.json','anchored_successor_pin.json','anchored_successor_proof_readback.json','reachable_cutoff_pin.json','reachable_cutoff_proof_readback.json','inactive_tail_pin.json','inactive_tail_proof_readback.json','inactive_tail_binding_manifest.json']
 copies={n:OLD/n for n in names}
 copies.update({'inactive_profile_pin.json':args.proof_root/'inactive_profile_pin.json','inactive_profile_proof_readback.json':args.proof_readback,
  'inactive_profile_binding_manifest.json':args.proof_root/'binding_manifest.json','reviews/inactive_profile_gate.json':args.proof_root/'independent_source_review.json',
  'reviews/inactive_profile_adapter.json':HERE.parent/'narrow_independent_review.json','reviews/inactive_collector_adapter.json':HERE.parent/'review/independent_collector_source_review.json',
  'reviews/inactive_profile_controls.json':args.control_review,'inactive_profile_controls/result.json':args.controls,'inactive_profile_controls/run_new_guard_controls.py':args.control_source,
  'source_history/derive_source.py':HERE/'derive_source.py','source_history/derive_operations.py':HERE/'derive_operations.py','source_history/assemble_packet.py':Path(__file__),
  'history/original36tail/manifest.json':OLD/'manifest.json','history/original36tail/preparation_pass.json':OLDROOT/'preparation_result/preparation_pass.json',
  'history/original36tail/source_review.json':OLDROOT/'final_review/source_review.json','predecessor_readback.json':OLDROOT/'terminal_intake/run_51707123790/original_terminal_readback.json'})
 for folder in ['new_adapter_controls','reachable_run_copy','inactive_tail_controls','inactive_tail_run_copy','reviews']:
  for p in (OLD/folder).rglob('*'):
   if p.is_file():copies[folder+'/'+str(p.relative_to(OLD/folder))]=p
 for p in (HERE/'source_history').rglob('*'):
  if p.is_file():copies['source_history/'+str(p.relative_to(HERE/'source_history'))]=p
 for p in OLD.rglob('*'):
  if p.is_file() and not str(p.relative_to(OLD)).startswith('source/'):
   copies['history/original36tail/'+str(p.relative_to(OLD))]=p
 for n in REPLACED:copies['history/original36tail/sources/'+str(Path(n).relative_to('dfa196_search'))]=OLD/'source'/n
 for n in ['inactive_profile_gate_pin.json','inactive_profile_gate_identity.json']:copies['inactive_profile_run_copy/'+n]=args.proof_readback.parent/'copied_run'/n
 for n,p in copies.items():put(PACKET/n,p.read_bytes())
 need(sha((PACKET/'predecessor_readback.json').read_bytes())==PREDECESSOR,'Original terminal result')
def main():
 p=argparse.ArgumentParser()
 for n in ['proof-root','proof-readback','controls','control-source','control-review']:p.add_argument('--'+n,type=Path,required=True)
 args=p.parse_args();need(not (PACKET/'manifest.json').exists(),'Preserve completed packet assembly')
 old=json.loads(bound(OLD/'manifest.json',PARENT));delta_raw=(PACKET/'source_derivation.json').read_bytes();delta=json.loads(delta_raw)
 proof_raw=args.proof_readback.read_bytes();proof=json.loads(proof_raw);pin_raw=(args.proof_root/'inactive_profile_pin.json').read_bytes()
 controls_raw=args.controls.read_bytes();controls=json.loads(controls_raw)
 need(proof['status']=='PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK' and proof['module_count']==1 and proof['endpoint_count']==9 and
      proof['source_file_count']==len(proof['source_files'])==27 and proof['copied_file_count']==len(proof['copied_files'])==29 and
      proof['original_inputs_unchanged'] is True,'Actual new1/9 metadata result')
 need(delta['proof_pin_sha256']==proof['pin_sha256']==sha(pin_raw) and delta['proof_guard_sha256']==proof['guard_sha256'] and
      delta['proof_readback_sha256']==sha(proof_raw) and delta['controls_sha256']==sha(controls_raw),'Exact derivation inputs')
 need(controls['status']=='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS' and controls['input_files_unchanged'] is True and
      controls['old_controls_repeated']==controls['solver_calls']==controls['native_queries']==controls['Lean_calls']==0 and
      controls['script_sha256']==sha(args.control_source.read_bytes()) and controls['control_review_sha256']==sha(args.control_review.read_bytes()),
      'Complete original new-control execution required')
 source_rows=source_union(args,old,delta,proof);contract=operations();provenance(args)
 manifest={k:v for k,v in old.items() if k!='files'}
 manifest.update(schema='p196-inactive-profile-direct36-v1',states=36,parent_states=36,
  parent_source_commit='8057a81802cc002d5c627beafe649dc5a03e1ad1',structural_predecessor_result_commit='3dd4a8417e0f67db6f0c6c90a40593ef774f683a',
  structural_predecessor_is_not_sample_probe_lineage=True,inactive_profile_order=True,inactive_collector_order=True,
  inactive_profile_lean_status='FULL_PASS_1_SOURCE_9_ENDPOINTS',
  inactive_profile_clauses=30736,inactive_profile_new_variables=0,inactive_profile_literals=61472,inactive_profile_maximum_clause_length=2,
  inactive_collector_clauses=361552,inactive_collector_new_variables=0,inactive_collector_literals=723104,inactive_collector_maximum_clause_length=2,
  profile_support_added_clauses=392288,profile_support_added_variables=0,cutoff_interval=[20,36],cutoff_fixed_in_advance=False,
  prepare_source_sha256=sha((PACKET/'prepare.py').read_bytes()),source_derivation_sha256=sha(delta_raw),predecessor_readback_sha256=PREDECESSOR,
  inactive_profile_proof_pin_sha256=sha(pin_raw),inactive_profile_proof_readback_sha256=sha(proof_raw),inactive_profile_controls_sha256=sha(controls_raw),
  inactive_profile_adapter_controls={'path':'inactive_profile_controls/result.json','sha256':sha(controls_raw),
   'program_path':'inactive_profile_controls/run_new_guard_controls.py','program_sha256':sha(args.control_source.read_bytes()),
   'source_review_path':'reviews/inactive_profile_controls.json','source_review_sha256':sha(args.control_review.read_bytes()),
   'completed_once_before_packet':True,'repeated_here':False},files=[{k:r[k] for k in ['path','bytes','sha256']} for r in source_rows])
 for key,value in contract['manifest_updates'].items():need(manifest[key]==value,'Manifest and operations contract differ: '+key)
 put(PACKET/'manifest.json',enc(manifest))
 put(PACKET/'README.md',b'# Distinct36 simultaneous supported-witness constructor\n\nThis inert packet retains the full original196 closure, safety, seed, 6805 refinements, 213 prefix exclusions, native proof capture, and independent candidate checks. Accepted ProfileWitness1/9 supplies simultaneous support after the unchanged reachable-prefix and inactive-tail normalizations. At N36 the new support blocks add 392288 binary clauses and no variables; K is unknown in 20..36. The previous original36tail query ended UNKNOWN and is not repeated. No invariant or P196 decision is asserted.\n')
 rows=[]
 for path in sorted(PACKET.rglob('*')):
  if path.is_file():
   b=path.read_bytes();rows.append({'path':str(path.relative_to(PACKET)),'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
 summary={'status':'PASS_EXACT_SOURCE_PACKET_FROZEN','source_files':233,'source_groups':40,'packet_files':len(rows),'packet_bytes':sum(x['bytes'] for x in rows),
  'manifest_sha256':sha((PACKET/'manifest.json').read_bytes()),'native_queries':0,'proof_calls':0,'controls_repeated':False,'P196':'UNRESOLVED'}
 put(HERE/'packet_inventory.json',enc(rows));put(HERE/'packet_freeze_readback.json',enc(summary));print(json.dumps(summary))
if __name__=='__main__':main()
