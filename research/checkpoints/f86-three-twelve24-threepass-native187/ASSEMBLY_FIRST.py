from pathlib import Path
from decimal import Decimal
import base64,hashlib,json,re,shutil
root=Path('/workspace/scratch/uniform-three-twelve24-five-native-cache-retry184')
out=Path('/workspace/scratch/root516-three-twelve24-native187')
packet=out/'packet';packet.mkdir(parents=True,exist_ok=False)
raw=(root/'LEAN_VERIFICATION.json').read_bytes();r=json.loads(raw);checks=[]
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(name,value):
 checks.append({'name':name,'pass':bool(value)})
 if not value:raise AssertionError(name)
module='ThreeTwelveCarryBalanceReturn';obj=root/'objects'/(module+'.olean');binding=pin(obj)
check('Three-stage complete',r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['native_processes_started']==3 and len(r['stages'])==3)
check('Exact selected source',r['source_commit']=='a614020f259c6de2f2fc9740f4ddca77d26cf3ef' and r['source_readback']=='d1d4b8a4f2b54e2b3a5bcfb6c020091b8c0c6f8a')
check('Current grant',r['prelaunch_publication']['commit']=='edde84aa215df4fc40a4e9b9d0311913687bb8f4' and r['prelaunch_publication']['readback']=='21ab1cf3a368507aca98326b433783b40efe17dc')
check('Exact compiled object',binding=={'bytes':1696488,'sha256':'86b1ac123a6cd95c6cf366af0892db94ae30b2ded4e74dd00728c035ac7b5c2f','git_blob_sha1':'bbd56d9f3a76c491b75ce886e4ba0073ed87efb5','mode':'100644'} and r['generated_objects']=={module:binding})
check('Accepted parents never repeated',r['accepted_parent_stages_rerun']==0)
check('Bounded limits',r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
for key in ['source','audit']:
 x=r['sources'][key];check('Exact '+key,pin(x['path'])==x['binding'])
for stage,kind in zip(r['stages'],['compile','official_replay','literal_audit']):
 check(kind+' identity',stage['stage']==kind and stage['module']==module)
 check(kind+' successful exit',stage['returncode']==0 and stage['timed_out'] is False)
 check(kind+' exact object',stage['object']==binding)
 check(kind+' exact raw log',pin(root/stage['log'])==stage['log_binding'])
 check(kind+' exact raw resources',pin(root/stage['resource_file'])==stage['resource_binding'])
 check(kind+' input postcheck',stage['input_postcheck']=={'input_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
 check(kind+' resource limits',stage['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
 text=(root/stage['log']).read_text()
 if kind=='official_replay':
  check('Default official kernel replay',stage['command']==['/dev/shm/p196-root468-runtime184/checker/.lake/build/bin/lean4checker',module] and text=='' and stage['query_reports']==[])
 else:
  query='P196.Research.'+module+'.same_three_twelve_low011_high000_return' if kind=='compile' else 'literal_same_three_twelve_low011_high000_return'
  pattern="'"+re.escape(query)+r"'\s+depends on axioms:\s*\[([^\]]*)\]\s*"
  m=re.fullmatch(pattern,text);check(kind+' whole axiom log',m is not None)
  axs={x.strip() for x in m.group(1).split(',') if x.strip()}
  check(kind+' allowed foundational axioms',axs<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text)
  check(kind+' query exact',stage['query_reports']==[{'name':query,'axioms':sorted(axs)}])
  check(kind+' standard compiler options',stage['command'][:6]==['/dev/shm/p196-root468-runtime184/lean4/bin/lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'])
check('Cost exact',sum((Decimal(s['seconds']) for s in r['stages']),Decimal(0))==Decimal('34.380041981')==Decimal(r['current_charge_seconds']))
check('Column cumulative exact',Decimal(r['prior_consumed_seconds'])==Decimal('1673.6552456819926') and Decimal(r['prior_consumed_seconds'])+Decimal(r['current_charge_seconds'])==Decimal(r['all_column50_seconds'])==Decimal('1708.0352876629926'))
check('Original closure remains open',r['P196']=='UNDECIDED' and r['full_original196_endpoint_compiled'] is False and r['canonical_pool_admission'] is False)
names=['verify_three_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','RUNTIME_HOSTING.json','LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','NATIVE_STDOUT_187.txt','NATIVE_STDERR_187.txt']
names += [s[k] for s in r['stages'] for k in ['log','resource_file']]
for name in names:
 p=packet/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((root/name).read_bytes())
for x in r['sources'].values():
 p=packet/'source'/x['relative_path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(Path(x['path']).read_bytes())
control=Path('/workspace/scratch/root516-supplier24-controls187')
for name in ['EXEC_LAUNCH_RECEIPT.json','EXEC_TERMINAL_RECEIPT.json','ACTIVATION_INSTALL_REVIEW.json','INSTALLER_FIRST_FAILURE.json','INSTALLER_FIRST.py','install_controls.py']:
 (packet/name).write_bytes((control/name).read_bytes())
encoded=base64.b64encode(obj.read_bytes()).decode()+'\n';(packet/(module+'.olean.b64')).write_text(encoded)
object_transport={'schema':187,'module':module,'encoding':'base64','file':module+'.olean.b64','decoded_binding':binding,'exact_local_object_path':str(obj),'native_status':r['status'],'replay_skips':0}
(packet/'COMPILED_OBJECT.json').write_text(json.dumps(object_transport,indent=2)+'\n')
review={'schema':187,'status':'PASS_ROOT_EXACT_SUPPLIER24_NATIVE_REVIEW','source_commit':r['source_commit'],'source_readback':r['source_readback'],'native_session':6770,'checks':checks,'passed':len(checks),'failed':0,'object':binding,'public_arity':24,'removed_caller_premises':1,'replacement_premises':0,'source_changes':0,'accepted_parent_stage_repeats':0,'charge_seconds':r['current_charge_seconds'],'column_seconds':r['all_column50_seconds'],'prior_native_failure_retained':'f0e5ef6e6f927ab4133bef2faa16da7fc0b7ad63','full_original196_endpoint_compiled':False,'canonical_pool_admission':False,'P196':'UNDECIDED'}
(packet/'ROOT_NATIVE_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
manifest={str(p.relative_to(packet)):pin(p) for p in sorted(packet.rglob('*')) if p.is_file()}
(out/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'files':len(manifest),'bytes':sum(x['bytes'] for x in manifest.values()),'column_seconds':r['all_column50_seconds']}))
