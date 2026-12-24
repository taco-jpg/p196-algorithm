#!/usr/bin/env python3
"""Bind already accepted records and observed import lines; no proof/intake run."""
from pathlib import Path
import hashlib, importlib.util, json, re

BASE=Path(__file__).resolve().parent.parent
OUT=Path(__file__).resolve().parent
ANCHOR='f98bf49ee17b27b43eac1abc5da8835ca7191971'
STATUS='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS'
REPO='taco-jpg/p196-algorithm'
R93_ARCHIVE={'git_blob':'fabfc5d80648ca37d934cafa5739c5c0956d3c42','bytes':11842707,
 'sha256':'077fa01907d2756231b8b3b13c14178699da47ea00afb1e28e4423bb696fe518',
 'checkpoint_commit':ANCHOR,'checkpoint_path':'research/checkpoints/serotine5-prior11-firsthit/accepted/r93-original-control-evidence.tar.gz'}
FOUNDATION='P196.Foundations.LychrelDigitSums'
CONTROL='P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl'
PREFIX='P196.Actual196NongrowthAdjacency.'
TARGET_ORDER=[PREFIX+'PriorElevenFirstHitCounterexample',PREFIX+'PriorElevenDivisibleFirstHitCounterexample',PREFIX+'BoundedReverseProductTransport',PREFIX+'PriorElevenDivisibleActual196Boundary']
EXPECTED_COMMITS={51672522868:'5ff8402188a34b0a00ea4d8a0f5868776bb6bab0',51675628732:'4952393957165e1c882c190f874db55feed2acee'}
EXCLUDED={
 PREFIX+'CanonicalCopyRow':[PREFIX+'CanonicalCopyRow.canonical_copyDigits'],
 PREFIX+'CanonicalCopyCarry':[PREFIX+'CanonicalCopyCarry.column_copies',PREFIX+'CanonicalCopyCarry.carry_copies'],
 PREFIX+'CanonicalSeparatedCopyTransport':[PREFIX+'CanonicalSeparatedCopyTransport.reverse_mul_ten_pow_add_one',PREFIX+'CanonicalSeparatedCopyTransport.first_hit_mul_ten_pow_add_one_of_canonical']}

def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def json_file(p):return json.loads(Path(p).read_text())
def file_pin(p):
 raw=Path(p).read_bytes();return {'bytes':len(raw),'sha256':sha(raw),'computed_git_blob':blob(raw)}
def save(path,data):Path(path).write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
parser=BASE/'next-gate/lean_source.py'
assert sha(parser.read_bytes())=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec=importlib.util.spec_from_file_location('accepted_import_source_policy',parser)
policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)

def exact_source(path, expected):
 raw=path.read_bytes();assert sha(raw)==expected
 text=raw.decode();imports=policy.imports(text)
 return {'direct_imports':imports,'observed_import_lines':[{'line':i,'text':line} for i,line in enumerate(text.splitlines(),1) if re.match(r'^import\s',line)],'source_bytes':len(raw)}

def literal_checks(text):
 result=[]
 for start in re.finditer(r'(?m)^#check \(',text):
  left=start.end()-1;depth=0;right=None
  for i in range(left,len(text)):
   if text[i]=='(':depth+=1
   elif text[i]==')':
    depth-=1
    if depth==0:right=i+1;break
  assert right is not None
  block=text[start.start():right];inside=text[left+1:right-1]
  endpoint,typ=inside.split(':',1)
  result.append({'endpoint':endpoint.strip(),'literal_type':typ.strip(),'verbatim_audit_check':block})
 return result

run_data={};runs={};modules={};source_paths={};endpoints=[]
for run in EXPECTED_COMMITS:
 d=BASE/'runs'/str(run)
 pub=json_file(d/'publication_manifest.json');meta=json_file(d/'intake_metadata.json')
 accepted=json_file(d/'intake/accepted_targets.json');primary=json_file(d/'intake/original/proof/result.json')
 observed=json_file(d/'intake/observed_members.json')
 assert pub['source_commit']==meta['source_commit']==accepted['source_commit']==primary['source_commit']==EXPECTED_COMMITS[run]
 assert primary['status']==STATUS and primary['errors']==[]
 assert primary['native_proof_invocations']==6 and primary['expected_endpoint_count']==4
 assert primary['old_dependency_builds']==primary['old_dependency_replays']==0
 assert meta['job']['status']=='completed' and meta['job']['conclusion']=='success'
 assert len(accepted['modules'])==2
 run_data[run]=(d,pub,meta,accepted,primary,observed)

 def published(name):
  p=pub['files'][name]
  return {**p,'checkpoint_commit':ANCHOR,'checkpoint_path':pub['proposed_checkpoint_prefix']+name}
 def member(name):
  expected=observed[name]
  key='original/'+name
  if key not in pub['files'] and key+'.txt' in pub['files']:key+='.txt'
  direct=pub['files'].get(key)
  if direct:assert direct['bytes']==expected['bytes'] and direct['sha256']==expected['sha256']
  return {**expected,'git_blob':direct['git_blob'] if direct else None,
          'checkpoint_commit':ANCHOR if direct else None,'checkpoint_path':pub['proposed_checkpoint_prefix']+key if direct else None,
          'original_archive':published('original-artifact.zip'),'original_archive_member':name}

 runtime=published('original/runtime/runtime-receipt.json')
 runs[str(run)]={'source_commit':EXPECTED_COMMITS[run],'workflow_run':run,'workflow_job':meta['workflow_job'],
  'artifact_id':pub['artifact_id'],'original_workflow_job_status':meta['job']['status'],'original_workflow_job_conclusion':meta['job']['conclusion'],
  'whole_native_run_status':primary['status'],'whole_native_run_errors':primary['errors'],
  'whole_native_run_counts':{'modules':2,'literal_typed_endpoints':4,'native_stages':6},
  'original_job_record':meta['job'],'primary_receipt':published('original/proof/result.json'),
  'original_zip':published('original-artifact.zip'),'original_artifact_index':published('original/artifact_files.json'),
  'original_artifact_provenance':published('original/artifact_provenance.json'),
  'original_runtime_receipt':runtime,'original_intake_receipt':published('intake/intake_receipt.json'),
  'original_accepted_targets':published('intake/accepted_targets.json'),'original_intake_metadata':published('intake/metadata.json'),
  'publication_manifest_local_path':str(d/'publication_manifest.json'),'publication_manifest_identity':file_pin(d/'publication_manifest.json'),
  'original_native_reverification_performed_for_handoff':False}
 for candidate in meta['candidates']:
  name=candidate['module'];a=accepted['modules'][name]
  source=d/'intake/original'/a['source_member'];audit=d/'intake/original'/a['audit_member']
  src=exact_source(source,a['source_sha256']);source_paths[name]=source
  audit_raw=audit.read_bytes();assert sha(audit_raw)==a['audit_source_sha256']
  checks=literal_checks(audit_raw.decode())
  assert [c['endpoint'] for c in checks]==candidate['endpoints']
  assert set(a['axioms'])==set(candidate['endpoints']) and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in a['axioms'].values())
  assert not source.with_suffix('.trace').exists()
  assert [r['stage'] for r in a['original_records']]==['compile','replay','audit']
  modules[name]={'role':'accepted_target','original_source_commit':EXPECTED_COMMITS[run],
    'canonical_source_path':'lean/'+name.replace('.','/')+'.lean',**src,
    'source':member(a['source_member']),'object':member(a['object_member']),
    'trace':None,'lake_accepted_key':None,'trace_key_policy':'Original strict native object has no Lake trace or synthetic accepted key.',
    'literal_audit':member(a['audit_member']),'literal_type_checks':checks,'endpoint_order':candidate['endpoints'],
    'observed_axioms':a['axioms'],'native_status':a['status'],'primary_receipt':published('original/proof/result.json'),
    'original_native_records':a['original_records'],
    'logs':{stage:member(v['path']) for stage,v in a['logs'].items()},
    'workflow_run':run,'workflow_job':meta['workflow_job'],'artifact_id':pub['artifact_id'],
    'native_acceptance_basis':'Reuse of the already successful exact-source original artifact intake; no gate is repeated.'}
  assert modules[name]['source']['sha256']==a['source_sha256'] and modules[name]['source']['bytes']==a['source_bytes']
  assert modules[name]['object']['sha256']==a['object_sha256'] and modules[name]['object']['bytes']==a['object_bytes']
  assert modules[name]['literal_audit']['sha256']==a['audit_source_sha256'] and modules[name]['literal_audit']['bytes']==a['audit_bytes']
  for stage,p in modules[name]['logs'].items():
   assert p['sha256']==a['logs'][stage]['sha256'] and p['bytes']==a['logs'][stage]['bytes']
  endpoints.extend(candidate['endpoints'])

# Existing R93 archive already carried both passive inputs into both whole runs.
old_manifest=json_file(BASE/'runs/51675628732/intake/original/proof/controls/accepted_inputs.json')
old_items={x['module']:x for x in old_manifest['modules'] if x['module'] in (FOUNDATION,CONTROL)}
old_root=BASE/'runs/51672522868/intake/original/proof/work'
def old_member(p):
 return {'bytes':p['bytes'],'sha256':p['sha256'],'git_blob':None,
         'original_archive':R93_ARCHIVE,'original_archive_member':p['member']}
control_raw=(BASE/'accepted/original_control_receipt.json').read_bytes()
assert blob(control_raw)=='d9b015e6b58fcb8f48b3b1677c2a6cbb1d71a4f7'
control_receipt=json.loads(control_raw)
for name in (FOUNDATION,CONTROL):
 item=old_items[name];path=old_root/(name.replace('.','/')+'.lean');src=exact_source(path,item['source']['sha256']);source_paths[name]=path
 entry={'role':'existing_accepted_dependency','original_source_commit':('92af573a93dc23479019fd189ca711318fb086a1' if name==FOUNDATION else 'e3db666bf83aaca3e7da4b6cb17d04968a7b1229'),
  'canonical_source_path':'lean/'+name.replace('.','/')+'.lean',**src,
  'source':old_member(item['source']),'object':old_member(item['object']),
  'trace':old_member(item['trace']) if 'trace' in item else None,
  'lake_accepted_key':item.get('accepted_key'),'original_import_evidence':item['evidence'],
  'original_import_manifest':runs['51675628732']['original_zip'],
  'original_import_manifest_member':'proof/controls/accepted_inputs.json',
  'native_acceptance_basis':'Existing historical accepted dependency reused by both prior11 runs; no rebuild or replay requested.'}
 if name==CONTROL:
  entry['primary_receipt']={'git_blob':blob(control_raw),'bytes':len(control_raw),'sha256':sha(control_raw),
   'original_archive':R93_ARCHIVE,'original_archive_member':'r93-evidence/gate/result.json'}
  entry['original_control_run']=51665790594
  entry['original_control_evidence_commit']='bbf2b5fecc870a922eaf0a12e64f16d829fcf2d7'
  entry['native_status']=control_receipt['status']
  entry['original_native_records']=control_receipt['records']
  entry['logs']={r['stage']:{'bytes':r['log_bytes'],'sha256':r['log_sha256'],
   'original_archive':R93_ARCHIVE,'original_archive_member':'r93-evidence/gate/'+r['log']} for r in control_receipt['records']}
  entry['existing_dependency_endpoint_axioms']=control_receipt['axioms']
  entry['trace_key_policy']='Original native source/object/receipt binding; trace and Lake accepted key remain null.'
 else:
  entry['primary_receipt']={'git_blob':'fe957dc781a172e73ced728f21e2f10a62d5a337','bytes':4009636,
   'sha256':'8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d',
   'original_archive':R93_ARCHIVE,'original_archive_member':item['evidence'][0]['file']['member']}
  entry['native_status']='ORIGINAL_CANONICAL_REPORT_PASSED'
  entry['trace_key_policy']='Genuine historical Lake trace and accepted key retained unchanged.'
 modules[name]=entry

assert set(modules)==set(TARGET_ORDER+[FOUNDATION,CONTROL]) and len(endpoints)==len(set(endpoints))==8
order=[];seen=set()
def visit(name):
 if name in seen:return
 for dependency in modules[name]['direct_imports']:
  if dependency.startswith('P196.'):
   assert dependency in modules;visit(dependency)
  else:assert dependency=='Std'
 seen.add(name);order.append(name)
for name in TARGET_ORDER:visit(name)
assert len(order)==6
handoff={'schema':'p196-accepted-eight-canonical-integration-handoff-v1',
 'status':'READY_FOR_COORDINATOR_SOURCE_INTEGRATION_NO_CANONICAL_MUTATION',
 'repository':REPO,'evidence_anchor':ANCHOR,'p196_status':'UNDECIDED',
 'scope':{'accepted_new_modules':4,'accepted_typed_endpoints':8,'existing_dependency_modules':2,'minimal_reachable_modules':6,'original_native_stages':12,
          'native_calls_in_this_handoff':0,'artifact_downloads_in_this_handoff':0,'intake_repeats':0,'accepted_lean_source_edits':0,'main_ref_or_pr_mutations':0},
 'canonical_integration_status':'NOT_PERFORMED_BY_THIS_HANDOFF','original_runs':runs,
 'target_order':TARGET_ORDER,'full_reachable_import_order':order,'external_imports':['Std'],
 'endpoint_order':endpoints,'allowed_axioms':['propext','Classical.choice','Quot.sound'],
 'observed_endpoint_axiom_sets':{ep:modules[ep.rsplit('.',1)[0]]['observed_axioms'][ep] for ep in endpoints},
 'modules':modules,'old_r93_archive':R93_ARCHIVE,
 'excluded_pending_native_modules':{n:{'status':'PENDING_NATIVE_EXCLUDED','endpoints':eps,'accepted_object':None} for n,eps in EXCLUDED.items()},
 'integration_cautions':['Retain exact module identities, source bytes and literal full-type audit statements.',
  'The four new native objects and old R93 control have no synthetic Lake trace or accepted key.',
  'Historical whole-run PASS and prior successful intake are preserved; this metadata assembly does not repeat verification.',
  'Canonical publication and current-main collision checks remain coordinator-owned.',
  'The five pending copy/row/carry endpoints are excluded from all accepted counts.'],
 'assembly_inputs':{'publication_manifests':[runs[str(r)]['publication_manifest_identity'] for r in EXPECTED_COMMITS],
  'source_import_parser_sha256':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
  'direct_imports_observed_from_exact_sources':True,'raw_objects_and_logs_not_recomputed':True}}
save(OUT/'integration_handoff.json',handoff)
readme='''# Accepted eight-endpoint integration handoff

This handoff binds four accepted Lean modules with eight literal typed endpoints. Both original native runs completed their entire six-stage gate with PASS: strict compilation, official replay of each emitted object, 和 imported typed axiom audit. The source commits remain `5ff8402188a34b0a00ea4d8a0f5868776bb6bab0` 和 `4952393957165e1c882c190f874db55feed2acee`. Original evidence is anchored at `f98bf49ee17b27b43eac1abc5da8835ca7191971`.

| Accepted module suffix | Endpoints | Original run |
|---|---:|---:|
| PriorElevenFirstHitCounterexample | 2 | 51672522868 |
| PriorElevenDivisibleFirstHitCounterexample | 2 | 51672522868 |
| BoundedReverseProductTransport | 3 | 51675628732 |
| PriorElevenDivisibleActual196Boundary | 1 | 51675628732 |

All four modules use namespace `P196.Actual196NongrowthAdjacency`. The first two certify counterexamples to universal pullback claims, including an eleven-divisible witness. The boundary result excludes that witness from the actual196 orbit. The three transport results retain their bounded reverse-product hypotheses. These results do not decide P196.

## Exact dependency closure

Actual source import lines give exactly six reachable P196 modules: the four targets plus `P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl` 和 `P196.Foundations.LychrelDigitSums`. Foundation imports `Std`. The two counterexample modules import the control; the boundary imports the divisible counterexample; the transport imports Foundation. The JSON preserves the observed import lines 和 a complete topological order.

## Evidence 和 object reuse

`integration_handoff.json` contains every full literal audit type, all eight endpoint names, source/object/audit/log pins, original native records, whole-run primary receipts, existing successful intake references, archive member paths, 和 original source commits. All eight observed axiom sets are `[propext, Quot.sound]`; the permitted policy remains `[propext, Classical.choice, Quot.sound]`.

The two run51672522868 objects remain available through original ZIP blob `ecaab0d5e5bbde5da99abcf457c660c7cced72c0`; the two run51675628732 objects also have directly published raw blobs. The old control 和 Foundation are in original R93 archive blob `fabfc5d80648ca37d934cafa5739c5c0956d3c42`, with exact member names in the JSON. Its original control receipt is `d9b015e6b58fcb8f48b3b1677c2a6cbb1d71a4f7`; the Foundation report is `fe957dc781a172e73ced728f21e2f10a62d5a337`.

The four new native objects 和 the old control have no Lake trace or synthetic accepted key. Their original compile/replay/audit receipts establish acceptance. Foundation retains its genuine historical trace 和 accepted key.

## Scope boundary

The five endpoints in `CanonicalCopyRow`, `CanonicalCopyCarry`, 和 `CanonicalSeparatedCopyTransport` remain explicitly excluded pending native verification. This handoff performs no download, intake repeat, proof run, accepted Lean source edit, main/ref update, or PR action. Current-main reconciliation 和 canonical publication remain coordinator-owned.
'''
(OUT/'README.md').write_text(readme)
files={n:file_pin(OUT/n) for n in ['integration_handoff.json','README.md','assemble_handoff.py']}
save(OUT/'assembly_receipt.json',{'schema':1,'status':'DATA_ONLY_HANDOFF_ASSEMBLED','files':files,
 'accepted_targets':4,'typed_endpoints':8,'reachable_modules':6,'pending_endpoints_excluded':5,
 'new_proof_calls':0,'new_intake_calls':0,'new_downloads':0,'accepted_lean_source_edits':0,'ref_mutations':0})
print(json.dumps({'files':files,'target_modules':4,'typed_endpoints':8,'closure':order,'proof_calls':0},sort_keys=True))
