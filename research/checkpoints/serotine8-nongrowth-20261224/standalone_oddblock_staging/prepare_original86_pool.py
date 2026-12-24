#!/usr/bin/env python3
"""Prepare exact original86 dependency evidence without running any proof tool."""
from pathlib import Path,PurePosixPath
import copy,hashlib,importlib.util,io,json,sys,tarfile
sys.dont_write_bytecode=True
ROOT=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
CP=ROOT/'research/checkpoints/serotine8-nongrowth-20261224'
BASE=CP/'standalone_original1110_staging'
STAGE=CP/'standalone_oddblock_staging'
def ident(raw):
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def relative(p):return p.relative_to(ROOT).as_posix()
def require(ok,msg):
 if not ok:raise ValueError(msg)
def dump(p,v):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,sort_keys=True,indent=2)+'\n')
def exact(p,pin):
 require(p.is_file() and not p.is_symlink(),'Ordinary input '+str(p))
 b=p.read_bytes();actual=ident(b)
 require(all(actual[k]==v for k,v in pin.items() if k in actual),'Input identity '+str(p))
 return b
def put(p,b):
 require(not p.exists(),'Fresh destination '+str(p));p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
base_manifest=BASE/'packet/dependency_manifest.json'
base_raw=exact(base_manifest,{'bytes':125396,'sha256':'5ef9146269b19fb3288debc30b92570030bc726d35aa503de8ff5da42f7d8a2b'})
old=json.loads(base_raw);rows=copy.deepcopy(old['module_bindings'])
require(len(rows)==old['module_count']==old['original_module_count']==82,'Original82 manifest scope')
original_archives=json.loads((BASE/'original_archives.json').read_bytes())
require(len(original_archives)==4,'Four original archive specs')
helper=BASE/'packet/helpers/lean_source.py'
exact(helper,{'sha256':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'})
spec=importlib.util.spec_from_file_location('original86_source_parser',helper)
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
accepted=BASE/'accepted_native_01'
source_commit='8f5f0c315dba1027c583ba2cec0045900be6955a'
proof_commit='8dd9619bff4f26bb273cb1f21f0467f6acc1c51a'
source_inputs={}
old_pair_checks=[];trace_count=0;official_trace_keys=0
for row in rows:
 source=BASE/'preflight'/row['source_path'];obj=BASE/'preflight'/row['object_path']
 src=exact(source,{'bytes':row['source_bytes'],'sha256':row['source_sha256']})
 ob=exact(obj,{'bytes':row['object_bytes'],'sha256':row['object_sha256']})
 require(parser.imports(src.decode())==row['all_imports'],'Old original import identity '+row['module'])
 source_inputs[row['module']]=src
 if row.get('trace_path'):
  tr=exact(BASE/'preflight'/row['trace_path'],{'bytes':row['trace_bytes'],'sha256':row['trace_sha256']})
  key=hashlib.sha256(b'leanprover/lean4:v4.19.0'+ob+tr).hexdigest()
  require(key==row['computed_original_object_trace_key'],'Original trace key')
  if row.get('original_official_accepted_key'):
   require(key==row['original_official_accepted_key'],'Original official accepted key');official_trace_keys+=1
  trace_count+=1
 old_pair_checks.append({'module':row['module'],'source_sha256':row['source_sha256'],'object_sha256':row['object_sha256'],'trace_sha256':row.get('trace_sha256')})
require(trace_count==75 and official_trace_keys==33,'Unchanged genuine trace credit')
bundle_pin={'bytes':361474,'sha256':'54d63d8d3048ae25c49435a1bc215d2240cf48aff8af4d56827e58722030b8c7','git_blob':'e1c1ee1e3ecd946caeafb5eb408a66078195b52f'}
bundle=exact(accepted/'published/accepted_new_module_cache.tar.gz',bundle_pin)
manifest_raw=exact(accepted/'published/accepted_new_module_cache_manifest.json',{'bytes':9399,'sha256':'15415eaf47b21b13ab6652736d4a6542797945b9e7e6d1a9cdc9fed70ab8a533','git_blob':'29d2447da8ba5b972e6eaeb63e53841cb5ce63a9'})
verification_raw=exact(accepted/'published/verification.json',{'bytes':16831,'sha256':'94db8362faf412b5c02bbe5c620ad4cec73ea2d73561c9b0dbf9aed552ba27c2','git_blob':'91d6d3088a5d04622c55e754223adc0fbb3e05db'})
manifest=json.loads(manifest_raw);result=json.loads(verification_raw);intake=json.loads((accepted/'artifact_intake.json').read_bytes())
require(result['status']=='FOUR_SOURCE_SIX_ENDPOINT_STRICT_STANDALONE_PASS','Original new4 acceptance')
require(result['source_commit']==source_commit and intake['permanent_proof_commit']==proof_commit,'Original source/receipt')
require(result['new_module_count']==4 and result['new_endpoint_count']==6 and result['native_processes']==9,'Original new4 exact scope')
require(result['original_module_count']==82 and result['old_compiles']==result['old_replays']==0,'Original82 credit')
expected={x['path']:x for x in manifest['archive_members']}
require(len(expected)==len(manifest['archive_members'])==32,'Original cache members')
members={}
with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as archive:
 for item in archive:
  rel=PurePosixPath(item.name);require(item.isfile() and not rel.is_absolute() and '..' not in rel.parts and str(rel)==item.name,'Safe original member')
  require(item.name in expected and item.name not in members,'Exact original member set')
  data=archive.extractfile(item).read();require(all(ident(data)[k]==expected[item.name][k] for k in ('bytes','sha256')),'Original member hash')
  members[item.name]=data
require(set(members)==set(expected),'All original cache members')
require(members['evidence/result.json']==verification_raw,'Exact actual result')
control=json.loads(members['evidence/control.json'])
require(ident(members['evidence/control.json'])['sha256']==result['control_sha256']=='4b24d52daeb849b13b9f59b2b01487db27add128ee627d0eb6b38d683a98034f','Original control')
require(not any(n.endswith('.trace') for n in members),'No fabricated standalone traces')
aud=members['ImportedExpandedAudit.lean'];audit_record=members['cohort_audit/evidence/audit.json'];audit_log=members['cohort_audit/evidence/audit.log']
require(ident(aud)['sha256']==result['audit_source_sha256'],'Original full-type audit')
new_rows=[];prefix='accepted_imports/original1110/'
accepted_by_module={x['module']:x for x in result['targets']}
for t in control['targets']:
 module=t['module'];rel=module.replace('.','/');src=members['sources/'+rel+'.lean'];obj=members['lib/'+rel+'.olean'];ar=accepted_by_module[module]
 require(all(ident(src)[k]==t[k] for k in ('bytes','sha256','git_blob')),'Original new4 source')
 require(ident(obj)['sha256']==ar['object_sha256'] and len(obj)==ar['object_bytes'],'Original new4 object')
 imports=parser.imports(src.decode());require(imports==t['imports'],'Original new4 imports')
 compile_name='targets/'+module+'/evidence/compile.json';replay_name='targets/'+module+'/evidence/replay.json'
 compile_record=json.loads(members[compile_name]);replay_record=json.loads(members[replay_name])
 require(compile_record['status']==replay_record['status']=='PASS' and compile_record['exit_code']==replay_record['exit_code']==0,'Original new4 stages')
 require(compile_record['object_sha256']==replay_record['input_object_sha256']==replay_record['object_sha256']==ar['object_sha256'],'Original same-object replay')
 require('-DwarningAsError=true' in compile_record['command'],'Original strict compilation')
 row={'module':module,'origin':'original1110_accepted_strict_standalone','status':'original_strict_compile_official_same_object_replay_expanded_audit_bound',
  'credit':'Original accepted complete-original1110 proof credit retained; no new dependency compilation or replay',
  'source_path':prefix+'sources/'+rel+'.lean','source_bytes':len(src),'source_sha256':ident(src)['sha256'],'source_git_blob':ident(src)['git_blob'],
  'object_path':prefix+'lib/'+rel+'.olean','object_bytes':len(obj),'object_sha256':ident(obj)['sha256'],
  'trace_present':False,'trace_path':None,'trace_sha256':None,'trace_bytes':None,'computed_original_object_trace_key':None,'original_official_accepted_key':None,
  'all_imports':imports,'imports':[x for x in imports if x.startswith('P196.')],'external_imports':[x for x in imports if not x.startswith('P196.')],
  'endpoints':ar['endpoints'],'observed_axioms':{e:result['axioms'][e] for e in ar['endpoints']},
  'legacy_compile_warning_as_error_claim':True,'original_source_commit':source_commit,'original_proof_commit':proof_commit,
  'original_run':51680522118,'original_job':159754563642,'original_actions_artifact':17805694587,'original_cache_git_blob':bundle_pin['git_blob'],
  'original_compile_receipt_path':prefix+compile_name,'original_compile_receipt_sha256':ident(members[compile_name])['sha256'],
  'original_official_replay_receipt_path':prefix+replay_name,'original_official_replay_receipt_sha256':ident(members[replay_name])['sha256'],
  'original_expanded_audit_source_path':prefix+'ImportedExpandedAudit.lean','original_expanded_audit_source_sha256':ident(aud)['sha256'],
  'original_imported_audit_receipt_path':prefix+'cohort_audit/evidence/audit.json','original_imported_audit_receipt_sha256':ident(audit_record)['sha256'],
  'original_imported_audit_log_sha256':ident(audit_log)['sha256']}
 new_rows.append(row);source_inputs[module]=src
require(len(new_rows)==4 and not({r['module'] for r in rows}&{r['module'] for r in new_rows}),'Exactly four disjoint accepted modules')
rows+=new_rows;all_modules={r['module'] for r in rows}
require(len(rows)==len(all_modules)==86,'Exact86')
missing=sorted({imp for row in rows for imp in row['all_imports'] if imp not in all_modules and imp not in ('Std','Init','Lean')})
require(not missing,'Complete86 project import closure')
require(sum(bool(r.get('trace_path')) for r in rows)==75 and sum(not r.get('trace_path') for r in rows)==11,'Exact trace presence')
# The four existing archive inputs remain byte-identical.
archive_input_checks=[]
for a in original_archives:
 src=CP/'standalone0110_staging/accepted32_original_import_cache.tar.gz' if a['kind']=='accepted32' else BASE/'packet'/a['archive_path']
 raw=exact(src,a['pin']);archive_input_checks.append({'kind':a['kind'],'source_repository_path':relative(src),**ident(raw)})
new_archive={'kind':'accepted_original1110','archive_path':'bundles/original1110/accepted_new_module_cache.tar.gz',
 'manifest_path':'bundles/original1110/accepted_new_module_cache_manifest.json','destination':'accepted_imports/original1110',
 'pin':bundle_pin,'original_receipt_commit':proof_commit,'original_source_commit':source_commit,'original_run':51680522118,
 'remote_path':'reports/research/Direct196Original1110/cohorts/'+source_commit+'/accepted_new_module_cache.tar.gz'}
archives=copy.deepcopy(original_archives)+[new_archive]
require(len(archives)==5,'Five exact original archives')
pool=copy.deepcopy(old)
pool.update({'schema':'p196-original86-accepted-dependency-pool-v1','status':'EXACT_EXISTING82_PLUS_ACCEPTED_ORIGINAL1110_FOUR_NO_NEW_NATIVE_WORK',
 'module_count':86,'original_module_count':86,'module_bindings':rows,'pre_and_post_native_source_object_snapshot_entries':172,
 'original1110_strict_standalone_dependencies':4,'genuine_original_trace_pairs':75,'trace_free_original_standalone_modules':11,
 'original82_manifest':{'path':'manifests/original82_dependency_manifest.json',**ident(base_raw)},
 'restoration':'Restore all five exact archives at their specified destinations, then materialize original objects into one shared module root. Do not concatenate separate P196 object roots.',
 'receipt_policy':'The added four entries retain original complete-original1110 official same-object replay and full imported-type audit receipts. No Lake trace or trace-derived acceptance key is synthesized.'})
pool['object_search_roots']=copy.deepcopy(old['object_search_roots'])+['accepted_imports/original1110/lib']
require(pool['module_bindings'][:82]==old['module_bindings'],'Original82 row preservation')
require(not STAGE.exists(),'Fresh owned staging directory')
STAGE.mkdir();packet=STAGE/'packet';packet.mkdir()
copied=[]
for directory in ('bundles','manifests','helpers'):
 for src in sorted((BASE/'packet'/directory).rglob('*')):
  require(not src.is_symlink(),'No copied symlink')
  if src.is_file():
   rel=src.relative_to(BASE/'packet');raw=src.read_bytes();put(packet/rel,raw);copied.append({'path':rel.as_posix(),**ident(raw)})
put(packet/'manifests/original82_dependency_manifest.json',base_raw)
for name,raw in [('accepted_new_module_cache.tar.gz',bundle),('accepted_new_module_cache_manifest.json',manifest_raw),('verification.json',verification_raw)]:
 put(packet/'bundles/original1110'/name,raw)
dump(packet/'dependency_manifest.json',pool);dump(STAGE/'original_archives.json',archives)
require(not any((packet/name).exists() for name in ('gate.py','control.json','publish_receipt.py','ImportedExpandedAudit.lean','sources')),'No future controller/source scope')
summary={'schema':'p196-original86-dependency-intake-v1','status':'EXACT_ORIGINAL86_INPUT_POOL_PREPARED_NO_NATIVE',
 'original_modules':86,'source_object_entries':172,'genuine_original_trace_pairs':75,'accurately_absent_trace_modules':11,
 'original_object_trace_pairs_hashed':75,'original_official_trace_keys_matched':33,
 'original82_rows_verbatim_preserved':True,'new_accepted_original1110_modules':[r['module'] for r in new_rows],
 'source_object_pairs_hashed':86,'complete_import_closure':True,'missing_imports':[],
 'previous82_manifest':{'source_repository_path':relative(base_manifest),**ident(base_raw)},
 'old82_source_object_bindings':old_pair_checks,'new4_original_bindings':new_rows,
 'unchanged_copied_assets':copied,'original_archive_inputs':archive_input_checks+[{'kind':'accepted_original1110','source_repository_path':relative(accepted/'published/accepted_new_module_cache.tar.gz'),**bundle_pin}],
 'new4_cache_manifest':ident(manifest_raw),'new4_original_verification':ident(verification_raw),'new4_cache_members_verified':32,
 'original_new4_source_commit':source_commit,'original_new4_proof_receipt_commit':proof_commit,'original_new4_run':51680522118,
 'new_pool_manifest':{'path':relative(packet/'dependency_manifest.json'),**ident((packet/'dependency_manifest.json').read_bytes())},
 'original_archives':{'path':relative(STAGE/'original_archives.json'),**ident((STAGE/'original_archives.json').read_bytes())},
 'external_original32_archive_path':relative(CP/'standalone0110_staging/accepted32_original_import_cache.tar.gz'),
 'future_consumer':'Root-owned NongrowthOddBlockModFour and Original1110ImageOddBlock cohort; source/controller/audit assembly remains separate.',
 'preparation_kind':'Metadata hashing and exact input copies only; no new unified runtime tree or native gate executed.',
 'proof_tools_executed':0,'native_compilations':0,'official_replays':0,'network_fetches':0,'reference_mutations':0,
 'original_receipt_bytes_rewritten':False,'active_source_or_workflow_changes':False}
dump(STAGE/'original86_intake.json',summary)
print(json.dumps({'status':summary['status'],'packet_file_count':len([x for x in packet.rglob('*') if x.is_file()]),
 'manifest':ident((packet/'dependency_manifest.json').read_bytes()),'archives':ident((STAGE/'original_archives.json').read_bytes()),
 'intake':ident((STAGE/'original86_intake.json').read_bytes()),'original_modules':86,'source_object_entries':172,
 'trace_pairs':75,'absent_traces':11,'native_processes':0},indent=2))
