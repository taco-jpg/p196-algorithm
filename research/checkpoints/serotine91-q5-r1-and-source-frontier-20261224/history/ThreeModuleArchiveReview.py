#!/usr/bin/env python3
"""Data-only independent acceptance checks for the original three-module archive."""
import hashlib, importlib.util, json, math, pathlib, re, sys, zipfile
sys.dont_write_bytecode = True
ROOT=pathlib.Path('/home/agent/p196-r129-q5-original')
ORIGINAL=ROOT/'original'
CANDIDATE='81154427969a0acc8748fa99bc3351c10ca050a4'
RUN='51898184375'
PREFIX='r91-q5-nine-cohort'
CHECKS=[]
def require(value,label):
    if not value: raise AssertionError(label)
    CHECKS.append(label)
def digest(raw): return hashlib.sha256(raw).hexdigest()
def pin(raw):
    return {'bytes':len(raw),'sha256':digest(raw),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def raw(path): return (ORIGINAL/path).read_bytes()
def parsed(path): return json.loads(raw(path))
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
archive=(ROOT/'P196_R91_Q5_Nine_Original_51898184375.zip').read_bytes()
require(len(archive)==18783434 and digest(archive)=='13fcb8f23c6fc8e3886467bcbcf0bf99fce071ede76c291794f6400114a4127d','original provider archive exact bytes')
with zipfile.ZipFile(ROOT/'P196_R91_Q5_Nine_Original_51898184375.zip') as z:
    require(len(z.infolist())==158 and z.testzip() is None,'all158 original archive member CRCs')
    for info in z.infolist():
        require(raw(info.filename)==z.read(info),'exact archive materialization '+info.filename)
frozen=PREFIX+'-prepare/frozen-payload/'
manifest_raw=raw(frozen+'payload_manifest.json')
require(digest(manifest_raw)=='8c9ec3da2a14d2ad207853d814294f62199084ea559d5028369de699eace6536','exact Root-reviewed frozen manifest')
manifest=json.loads(manifest_raw)
require(len(manifest['files'])==51,'complete51 member payload manifest')
for path,desc in manifest['files'].items():
    require({k:pin(raw(frozen+path))[k] for k in ('bytes','sha256')}==desc,'exact frozen payload '+path)
packet=PREFIX+'-prepare/packet/'
control_raw=raw(packet+'control.json'); control=json.loads(control_raw)
require(len(control_raw)==34850 and digest(control_raw)=='f47e08acfbae871c00e3ce8939a27b211d94850fdc3bc46719cde754fb4ec146','exact reviewed prepared control')
actual_files={p.relative_to(ORIGINAL/packet).as_posix() for p in (ORIGINAL/packet).rglob('*') if p.is_file()}
require(actual_files==set(control['files'])|{'control.json'},'whole prepared packet membership')
for path,desc in control['files'].items():
    require({k:pin(raw(packet+path))[k] for k in ('bytes','sha256')}==desc,'exact prepared input '+path)
run_control_raw=raw(PREFIX+'-run/control.json'); run_control=json.loads(run_control_raw)
require(run_control==control,'whole run control parsed values equal prepared control')
require(run_control_raw==(json.dumps(control,indent=2)+'\n').encode(),'exact original ASCII serialized run control')
require(parsed(PREFIX+'-preflight/control.json')==control,'same control passed to data-only preflight')
require(parsed(PREFIX+'-preflight/result.json')['native_processes']==0,'preflight had zero proof processes')
helper=load('r129_reviewed_helper',ORIGINAL/packet/'successor_gate.py')
policy=load('r129_reviewed_source_policy',ORIGINAL/packet/'lean_source.py')
require(helper.NATIVE_PROCESSES==0,'inspection imports leave native counter zero')
rows=control['modules']
names=['P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore','P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap','P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance']
require([row['module'] for row in rows]==names,'exact ordered three new modules')
foundation='P196.Foundations.LychrelDigitSums'; inlet='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
require(set(control['dependencies'])=={foundation,inlet} and control['dependency_compilations']==control['dependency_replays']==0,'exact two copied old dependencies with zero old native')
for module,desc in control['dependencies'].items():
    path=module.replace('.','/')
    for extension,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
        if key not in desc: continue
        for base in [packet+'work/',PREFIX+'-run/work/']:
            require(digest(raw(base+path+extension))==desc[key],'exact original dependency '+base+path+extension)
require(control['dependencies'][foundation]['object_sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4','original accepted Foundation object')
require(control['dependencies'][inlet]['object_sha256']=='934795a59716e1f325895d37e8877b595a6cefe83385df0860790a5e363df961','original accepted Inlet object')
approval=raw(packet+'provenance/inlet/root_acceptance')
require(digest(approval)=='9b11ca61e0fbaad8a19be541f264e2b3661f2fdc65a2bb6f65bb63d29885c0a2','same exact independent Inlet full2 approval')
copy=parsed(packet+'provenance/INLET_COPY_RECEIPT.json')
require(copy['status']=='EXACT_ORIGINAL_INLET_R1_FULL2_VALIDATED_COPY_ONLY' and copy['native_processes']==copy['dependency_compilations']==copy['dependency_replays']==0,'actual full2 Inlet copy-only receipt')
runtime=parsed(PREFIX+'-runtime-receipt.json')
require(runtime['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH' and runtime['artifact_id']==17786433755 and runtime['artifact_sha256']=='5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8','exact original accepted runtime')
require(runtime['manifest_sha256']==control['runtime']['manifest_sha256'] and runtime['export_receipt_sha256']==control['runtime']['export_receipt_sha256'],'same runtime manifest/export receipt')
require(runtime['native_processes_launched']==runtime['runtime_builds']==runtime['p196_compilations']==runtime['p196_replays']==0,'runtime hydration launches no proofs or build')
outcomes=parsed(PREFIX+'-job-outcomes.json')
require(outcomes['source_commit']==CANDIDATE and outcomes['workflow_run']==RUN and outcomes['workflow_attempt']=='1' and outcomes['branch']=='research/serotine91-q5-nine-reviewed-cohort-verify-20261224','actual original candidate run attempt branch')
require(set(outcomes['outcomes'].values())=={'success'} and not outcomes['canonical_acceptance_claimed'] and not outcomes['publisher_executed'],'actual all-step success without premature acceptance')
result=parsed(PREFIX+'-run/result.json')
require(result['status']=='THREE_MODULES_THREE_ENDPOINTS_PASS' and result['source_commit']==CANDIDATE and result['workflow_run']==RUN,'original terminal full3 result')
require(result['native_processes']==9 and result['dependency_compilations']==result['dependency_replays']==0 and len(result['accepted_modules'])==3,'exact9 new stages and zero old')
require(result['endpoints']==[n for row in rows for n in row['endpoints']],'all intended endpoints preserved')
accepted=[]; prior=[]; limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
work='/home/runner/work/_temp/'+PREFIX+'-run/work'
available=set(control['dependencies']); project_sources={}
for index,row in enumerate(rows):
    name=row['module']; short=name.split('.')[-1]; module_path=name.replace('.','/')
    base=PREFIX+'-run/modules/'+str(index).zfill(2)+'-'+short+'/'
    body=raw(PREFIX+'-run/work/'+module_path+'.lean'); obj=raw(PREFIX+'-run/work/'+module_path+'.olean'); audit=raw(base+'ImportedAudit.lean')
    require(pin(body)['sha256']==row['source_sha256'] and len(body)==row['source_bytes'],'exact reviewed source '+short)
    require(body==raw(packet+'work/'+module_path+'.lean') and not (ORIGINAL/(packet+'work/'+module_path+'.olean')).exists(),'new target source exact and object absent in prepared packet '+short)
    require(set(row['imports'])<=available,'accepted topological imports '+short); available.add(name)
    helper.validate_source(body,policy,row['imports']); helper.validate_source(audit,policy,[name])
    require(True,'actual reviewed source policy '+short)
    expected_audit=row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints'])
    require(audit.decode()==expected_audit and digest(audit)==row['audit_sha256'] and len(audit)==row['audit_bytes'],'literal complete imported type and axiom audit '+short)
    require(len(row['endpoints'])==len(row['type_examples'])==1,'whole full1 '+short)
    require(parsed(base+'evidence/control.json')==row,'whole original module control '+short)
    reuse_raw=raw(base+'evidence/dependency-reuse.json'); reuse=json.loads(reuse_raw)
    require(reuse=={'original_dependencies':control['dependencies'],'accepted_prior_targets':prior,'dependency_compilations':0,'dependency_replays':0},'same accepted prefix and zero old execution '+short)
    records=[]
    for stage in ['compile','replay','audit']:
        rec=parsed(base+'evidence/'+stage+'.json'); records.append(rec)
        src=work+'/'+module_path+'.lean'; object_path=work+'/'+module_path+'.olean'; audit_path='/home/runner/work/_temp/'+base+'ImportedAudit.lean'
        command={'compile':[compiler,'-DwarningAsError=true','-j1','-o',object_path,src],'replay':[checker,'-v',name],'audit':[compiler,'-DwarningAsError=true','-j1',audit_path]}[stage]
        require(rec['stage']==stage and rec['status']=='PASS' and rec['exit_code']==0,'actual original PASS '+short+' '+stage)
        require(rec['command']==command and rec['cwd']==work and rec['LEAN_PATH']==work and rec['LEAN_NUM_THREADS']=='1' and rec['limits']==limits,'exact runtime command and limits '+short+' '+stage)
        require(rec['source_sha256']==digest(body) and rec['audit_source_sha256']==digest(audit) and rec['object_sha256']==digest(obj) and rec['object_bytes']==len(obj),'actual same source audit object '+short+' '+stage)
        require(rec['log_sha256']==digest(raw(base+'evidence/'+stage+'.log')) and rec['dependency_reuse_sha256']==digest(reuse_raw),'original raw log and reuse bindings '+short+' '+stage)
        require(math.isfinite(rec['seconds']) and rec['seconds']>=0,'valid actual duration '+short+' '+stage)
        require(('input_object_sha256' not in rec) if stage=='compile' else rec['input_object_sha256']==digest(obj),'new compile or same-object replay '+short+' '+stage)
    raw_result=raw(base+'result.json'); module_result=json.loads(raw_result); selected=result['accepted_modules'][index]
    require(all(selected[k]==v for k,v in module_result.items()) and selected['result_sha256']==digest(raw_result) and selected['result_path']=='modules/'+str(index).zfill(2)+'-'+short+'/result.json','exact selected original module result '+short)
    require(module_result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS' and module_result['module']==name and module_result['records']==records,'full three original stages '+short)
    for key,value in [('source_sha256',digest(body)),('object_sha256',digest(obj)),('object_bytes',len(obj)),('audit_sha256',digest(audit)),('control_sha256',digest(control_raw)),('driver_sha256',digest(raw(packet+'q5_nine_cohort_gate.py'))),('source_commit',CANDIDATE),('workflow_run',RUN),('native_processes',3),('full_type_examples',1),('dependency_compilations',0),('dependency_replays',0),('endpoints',row['endpoints']),('explicit_type_examples',row['type_examples']),('original_source_packet_blob',row['source_origin']['packet_blob']),('independent_source_review_blob',row['source_origin']['review_blob'])]:
        require(module_result[key]==value,'original module binding '+short+' '+key)
    axioms=helper.parse_axioms(raw(base+'evidence/audit.log').decode(),row['endpoints'])
    require(axioms==module_result['axioms'] and all(set(a)<= {'propext','Classical.choice','Quot.sound'} for a in axioms.values()),'complete endpoint standard-axiom audit '+short)
    accepted.append({'status':'ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT','group':module_result['mathematical_group'],'module':name,'source_candidate':CANDIDATE,'run':int(RUN),'attempt':1,'job':160455161338,'source':pin(body),'object':pin(obj),'audit':pin(audit),'result':pin(raw_result),'endpoints':row['endpoints'],'full_types':row['type_examples'],'records':records,'axioms':axioms,'imports':row['imports'],'original_result_path':base+'result.json','proof_reruns':0})
    prior.append({'module':name,'source_sha256':digest(body),'object_sha256':digest(obj),'result_sha256':digest(raw_result)})
require(len(available)==5,'whole five-module import closure')
progress=parsed(PREFIX+'-run/progress.json')
require(progress['status']=='ALL_MODULES_ACCEPTED' and progress['accepted_modules']==result['accepted_modules'] and progress['native_processes']==9 and progress['next_module'] is None,'terminal progress agrees with all original results')
require(helper.NATIVE_PROCESSES==0,'Root independent review executes zero native proofs')
report={'schema':'p196-r129-original-three-native-acceptance-v1','status':'PASS_EXACT_ORIGINAL_FULL3_ARCHIVE_BINDINGS','owned_groups_before':154,'owned_groups_after':157,'archive':pin(archive),'artifact_id':17892332387,'library_file_id':'libfile_5f63971f0a58819197717e485cf5324b','original_log_requests':2,'original_log_bytes_acquired':0,'original_log_request_failures':['Transport closed','Transport closed'],'original_archive_acquisitions':1,'source_candidate':CANDIDATE,'workflow_run':int(RUN),'job':160455161338,'check_count':len(CHECKS),'checks':CHECKS,'accepted':accepted,'prepared_control':pin(control_raw),'run_control':pin(run_control_raw),'runtime_receipt':runtime,'native_processes_executed_by_review':0,'limitations':['Full decoded workflow job log unavailable after two transport errors; all original stage logs, receipts, sources and objects are preserved in the exact artifact.','This acceptance verifies conditional public theorem types; original196 occurrence and P196 resolution remain unproved.']}
report_raw=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode()
(ROOT/'ROOT_ORIGINAL_ACCEPTANCE.json').write_bytes(report_raw)
print(json.dumps({'status':report['status'],'checks':len(CHECKS),'accepted':[(a['group'],a['module']) for a in accepted],'report':pin(report_raw),'owned_after':157}))
