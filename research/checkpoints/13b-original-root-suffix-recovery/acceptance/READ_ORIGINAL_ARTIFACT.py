import json,hashlib,io,zipfile,urllib.request,stat,sys,re
from pathlib import Path,PurePosixPath
s=json.loads(sys.stdin.read());base=Path('/tmp/p196_publication_original_root_suffix_accepted');base.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(name,obj):
 p=base/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n');return sha(p.read_bytes())
assert not (base/'ACTUAL_BYTE_INTAKE.json').exists(),'completed intake must not repeat'
archive=base/s['file_name']
if archive.exists():raw=archive.read_bytes()
else:
 with urllib.request.urlopen(s['url'],timeout=60) as r:raw=r.read(s['archive_bytes']+1)
 assert len(raw)==s['archive_bytes'] and sha(raw)==s['archive_sha256']
 archive.write_bytes(raw)
assert len(raw)==s['archive_bytes'] and sha(raw)==s['archive_sha256']
original=base/'original';original.mkdir(exist_ok=True);members=[]
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 infos=z.infolist();assert len({i.filename for i in infos})==len(infos);assert sum(i.file_size for i in infos)<25000000
 for i in infos:
  n=PurePosixPath(i.filename);assert not n.is_absolute() and '..' not in n.parts and not stat.S_ISLNK(i.external_attr>>16) and not i.is_dir()
  data=z.read(i);p=original/Path(*n.parts);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data);members.append({'path':i.filename,'bytes':len(data),'sha256':sha(data)})
member_hash=save('MEMBER_SHA256.json',members)
report_raw=(original/'verification.json').read_bytes();log_raw=(original/'verification.log').read_bytes();wrapper_raw=(original/'wrapper_receipt.json').read_bytes()
report=json.loads(report_raw);wrapper=json.loads(wrapper_raw);ic=json.loads((original/'input_check.json').read_bytes());inputs=json.loads((original/'inputs.json').read_bytes())
assert sha(report_raw)==s['wrapper']['official_report_sha256'] and sha(log_raw)==s['wrapper']['log_sha256']
assert wrapper==s['wrapper'] and sha(wrapper_raw)==s['wrapper_projection_sha256']
assert sha((original/'inputs.json').read_bytes())==s['input_sha256']
assert ic['module_count']==75 and ic['head']==s['head']
assert inputs['source_closure']==s['source_closure'] and inputs['unchanged_policy_sha256']==s['policy_pins']
assert report['source_commit']==s['head'] and report['status']=='passed'
assert report['requested_build_modules']==['P196.N228ClosingTail.RootSuffix'] and report['requested_audit_projects']==['OriginalRootSuffix']
assert report['verification_script_sha256']==s['policy_pins']['tools/verify.py']
assert report['verification_support_sha256']['lean_source.py']==s['policy_pins']['tools/lean_source.py']
for name in ('rules','build','kernel_replay','axioms'):assert report['phases'][name]['status']=='passed',name
assert wrapper['status']=='PASS' and wrapper['exit_code']==0
assert len(wrapper['cpu_affinity'])==1 and wrapper['virtual_memory_limit_bytes']==8589934592 and wrapper['per_process_cpu_limit_seconds']==1200
assert wrapper['per_native_process_wall_limit_seconds']==1210 and wrapper['whole_gate_wall_limit_seconds']==19500
pins=report['source_modules_sha256'];sources=[]
for module,p in s['source_closure'].items():
 data=(original/'source'/p['path']).read_bytes();actual=pins[module];got=actual['sha256'] if isinstance(actual,dict) else actual
 assert sha(data)==p['sha256']==ic['modules'][module]['sha256']==got,module
 sources.append({'module':module,'path':p['path'],'sha256':p['sha256'],'bytes':len(data)})
sources_hash=save('SOURCE_BINDINGS.json',sources)
module='P196.N228ClosingTail.RootSuffix';objpath='objects/P196/N228ClosingTail/RootSuffix.olean';obj=(original/objpath).read_bytes();ow=wrapper['objects'][module]
assert ow['object_exists'] and len(obj)==ow['object_bytes']>0 and sha(obj)==ow['object_sha256']
assert ow['source_sha256']==s['source_sha256']
kr=report['phases']['kernel_replay'];assert kr['requested_replay_count']==1 and kr['module_count']==1 and kr['accepted_unchanged_count']==0 and kr['incomplete_count']==0
assert list(kr['accepted_module_keys'])==[module] and isinstance(kr['accepted_module_keys'][module],str)
audit=report['endpoint_audits']['OriginalRootSuffix'];assert audit['requested']==s['endpoints']
assert set(audit['observed_axioms'])==set(s['endpoints'])
inventory=[];log=log_raw.decode()
for ep in s['endpoints']:
 actual=audit['observed_axioms'][ep];assert set(actual)<={'propext','Classical.choice','Quot.sound'}
 found=re.findall(re.escape("'"+ep+"'")+r" depends on axioms: \[([^\]]*)\]",log)
 assert found,ep+' absent from original log'
 parsed=[[x.strip() for x in item.split(',') if x.strip()] for item in found]
 assert all(x==actual for x in parsed),ep
 inventory.append({'endpoint':ep,'axioms':actual,'report_observed':True,'original_log_observed':True,'original_log_occurrences':len(found)})
invhash=save('AXIOM_INVENTORIES.json',inventory)
selected={k:v for k,v in report.items() if k!='source_modules_sha256'}
selected['selected_source_modules_sha256']={m:pins[m] for m in s['source_closure']}
selected['projection_scope']={'status':'EXACT_SELECTED_SOURCE_PROJECTION_NOT_FULL_GLOBAL_REPORT','full_report_sha256':sha(report_raw),'full_report_bytes':len(report_raw),'global_source_count':len(pins),'selected_source_count':75,'full_original_report_retained':'original/verification.json and original ZIP'}
selectedhash=save('SELECTED_ORIGINAL_REPORT.json',selected)
ob={'module':module,'source_sha256':s['source_sha256'],'object_path':objpath,'object_sha256':sha(obj),'object_bytes':len(obj),'object_header_first32_hex':obj[:32].hex(),'replay_key':kr['accepted_module_keys'][module],'fresh_official_replay':True,'accepted_unchanged_count':0}
obhash=save('OBJECT_REPLAY_BINDING.json',ob)
rec={'schema':'p196-root-suffix-original-successful-artifact-intake-v1','status':'PASS_COMPLETE_ORIGINAL_BYTES_SOURCE_OBJECT_FRESH_REPLAY_AND_AXIOMS','source_commit':s['head'],'run_id':51723781211,'job_id':159896454703,'artifact_id':17824781603,'file_id':s['file_id'],'archive_name':s['file_name'],'archive_sha256':s['archive_sha256'],'archive_bytes':len(raw),'member_count':len(members),'member_inventory_sha256':member_hash,'source_count':75,'source_bindings_sha256':sources_hash,'object':ob,'object_binding_sha256':obhash,'official_report_sha256':sha(report_raw),'official_report_bytes':len(report_raw),'global_repository_source_count':len(pins),'selected_report_sha256':selectedhash,'original_log_sha256':sha(log_raw),'original_wrapper_sha256':sha(wrapper_raw),'input_sha256':s['input_sha256'],'input_check_sha256':sha((original/'input_check.json').read_bytes()),'seconds':wrapper['seconds'],'phases':{k:v['status'] for k,v in report['phases'].items()},'axiom_inventories_sha256':invhash,'registered_endpoints':3,'log_visible_inventories':3,'report_only_inventories':0,'artifact_download_count':1,'archive_pass_count':1,'compiler_repetitions':0,'query_runs':0,'historical_native_attempt_label':wrapper['native_attempt_status'],'historical_label_scope':'Preserved pre-execution metadata; actual original four phases/object/fresh replay/three inventories establish this completed run.','whole_workflow_pass':False,'later_maintenance_failure':'Missing tools/audit_checkpoints.py after successful official verification and tooling regressions.','P196_verdict':'UNRESOLVED'}
intakehash=save('ACTUAL_BYTE_INTAKE.json',rec)
print(json.dumps({'status':rec['status'],'path':str(base),'member_count':len(members),'source_count':75,'object':ob,'seconds':wrapper['seconds'],'phases':rec['phases'],'inventories':inventory,'intake_sha256':intakehash,'report_sha256':sha(report_raw),'report_bytes':len(report_raw),'global_sources':len(pins),'selected_report_sha256':selectedhash}))
