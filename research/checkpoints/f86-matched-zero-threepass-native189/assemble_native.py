from pathlib import Path
from decimal import Decimal
import ast,base64,hashlib,json,re,shutil
base=Path(__file__).resolve().parent
spec=json.loads((base/'ASSEMBLY_SPEC.json').read_text())
root=Path(spec['operative']);control=Path(spec['control'])
raw=(root/'LEAN_VERIFICATION.json').read_bytes();report=json.loads(raw)
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
checks=[]
def check(name,value):
 checks.append({'name':name,'pass':bool(value)})
 if not value:raise AssertionError(name)
def pin_bytes(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):return pin_bytes(Path(p).read_bytes())
module=spec['module'];obj=root/'objects'/(module+'.olean')
check('All three stages passed',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(report['stages'])==3 and report['native_processes_started']==3)
check('Exact source commit and readback',report['source_commit']==spec['source_commit']==inputs['source_commit'] and report['source_readback']==spec['source_readback']==inputs['source_readback'])
check('Exact complete input binding',report['input_bindings']==pin(root/'INPUT_BINDINGS.json') and inputs['component_order']==[module])
check('Exact enabled grant and source controls',report['prelaunch_publication']==publication and publication['commit']==spec['grant'] and publication['readback']==spec['grant_readback'] and report['prelaunch_authority']==pin(root/'PRELAUNCH_AUTHORITY.json') and authority['native_enabled'])
check('Exact current516 fence7 grant',authority['agent']==516 and authority['fence']==7)
check('One exact target object',set(report['generated_objects'])=={module} and pin(obj)==report['generated_objects'][module])
check('No accepted stages repeated',report['accepted_parent_stages_rerun']==0)
check('Bounded resources',report['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
for key in ['source','audit']:
 check('Exact '+key,report['sources'][key]==inputs['sources'][key] and pin(inputs['sources'][key]['path'])==inputs['sources'][key]['binding']==spec['source_bindings'][key])
source_queries=re.findall(r'^#print axioms (\S+)\s*$',Path(inputs['sources']['source']['path']).read_text(),re.M)
audit_queries=re.findall(r'^#print axioms (\S+)\s*$',Path(inputs['sources']['audit']['path']).read_text(),re.M)
expected_queries=[['P196.Research.'+module+'.'+q if '.' not in q else q for q in source_queries],[],audit_queries]
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
lean='/dev/shm/p196-root468-runtime184/lean4/bin/lean'
checker='/dev/shm/p196-root468-runtime184/checker/.lake/build/bin/lean4checker'
commands=[[lean,*flags,'-o',str(obj),inputs['sources']['source']['relative_path']],[checker,module],[lean,*flags,inputs['sources']['audit']['relative_path']]]
charge=Decimal(0)
for index,(stage,kind) in enumerate(zip(report['stages'],['compile','official_replay','literal_audit'])):
 check(kind+' identity',stage['module']==module and stage['stage']==kind and stage['label']==f'{index+1:02d}_'+kind)
 check(kind+' successful exit',stage['returncode']==0 and not stage['timed_out'])
 check(kind+' exact command and cwd',stage['command']==commands[index] and stage['cwd']==str(root/'source'))
 check(kind+' exact object',stage['object']==report['generated_objects'][module])
 check(kind+' raw log binding',pin(root/stage['log'])==stage['log_binding'])
 check(kind+' raw resource binding',pin(root/stage['resource_file'])==stage['resource_binding'])
 check(kind+' resource limits',stage['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
 check(kind+' complete postcheck',stage['input_postcheck']=={'input_objects':spec['input_count'],'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
 check(kind+' exact query list',[x['name'] for x in stage['query_reports']]==expected_queries[index])
 log=(root/stage['log']).read_text();pos=0
 for query in stage['query_reports']:
  match=re.compile("'"+re.escape(query['name'])+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(log,pos)
  check(kind+' query log '+query['name'],match is not None)
  axioms=sorted(x.strip() for x in (match.group(1) or '').split(',') if x.strip())
  check(kind+' foundational axioms '+query['name'],axioms==query['axioms'] and set(axioms)<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in log)
  pos=match.end()
 check(kind+' entire log consumed',pos==len(log))
 charge+=Decimal(stage['seconds'])
check('Exact new charge',str(charge)==report['current_charge_seconds']==spec['charge'])
check('Exact cumulative serialized ledger',Decimal(spec['prior'])+charge==Decimal(spec['column']) and report['prior_consumed_seconds']==spec['prior'] and report['all_column50_seconds']==spec['column'])
check('Original closure remains open',report['P196']=='UNDECIDED' and report['full_original196_endpoint_compiled'] is False and report['canonical_pool_admission'] is False)
review={'schema':spec['schema'],'status':'PASS_ROOT_EXACT_THREE_STAGE_NATIVE_REVIEW','module':module,'public_arities':spec['arities'],'source_commit':spec['source_commit'],'source_readback':spec['source_readback'],'native_session':spec['session'],'checks':checks,'passed':len(checks),'failed':0,'object':pin(obj),'charge_seconds':str(charge),'column_seconds':spec['column'],'source_changes':0,'accepted_parent_stage_repeats':0,'canonical_pool_admission':False,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
packet=base/'packet';packet.mkdir(exist_ok=False)
for name in ['LEAN_VERIFICATION.json','INPUT_BINDINGS.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','PRIOR_ATTEMPT_HISTORY.json','ROOT_CURRENT_CONTROL_REVIEW.json','ACTIVATION_CONSUMED.json','verify_three_stages.py']:
 shutil.copyfile(root/name,packet/name)
for s in report['stages']:
 for k in ['log','resource_file']:shutil.copyfile(root/s[k],packet/s[k])
for name in spec.get('additional_files',[]):shutil.copyfile(root/name,packet/name)
for key in ['source','audit']:
 q=packet/'source'/inputs['sources'][key]['relative_path'];q.parent.mkdir(exist_ok=True);shutil.copyfile(inputs['sources'][key]['path'],q)
for name in ['EXEC_LAUNCH_RECEIPT.json','EXEC_TERMINAL_RECEIPT.json','ACTIVATION_INSTALL_REVIEW.json','install_controls.py',spec['stdout'],spec['stderr']]:
 shutil.copyfile(control/name,packet/name)
for name in ['ASSEMBLY_SPEC.json','assemble_native.py']:
 shutil.copyfile(base/name,packet/name)
(packet/(module+'.olean.b64')).write_text(base64.b64encode(obj.read_bytes()).decode()+'\n')
(packet/'COMPILED_OBJECT.json').write_text(json.dumps({'module':module,'object':pin(obj),'physical_path':str(obj),'encoding':'base64','encoded_file':module+'.olean.b64','acceptance':'all3 exact stages passed; no canonical-pool admission'},indent=2)+'\n')
(packet/'ROOT_NATIVE_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
manifest={str(p.relative_to(packet)):pin(p) for p in sorted(packet.rglob('*')) if p.is_file()}
(base/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'files':len(manifest),'object':review['object'],'column':spec['column']}))
