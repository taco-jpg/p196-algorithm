#!/usr/bin/env python3
"""Read-only actual-artifact review. No Lean, checker, subprocess, network or remote action."""
from pathlib import Path,PurePosixPath
import hashlib,json,re,sys,zipfile
from datetime import datetime
def guard(e,a):
    if e in {'subprocess.Popen','os.system','os.posix_spawn','os.fork','os.forkpty','os.exec','socket.connect','socket.getaddrinfo','http.client.connect'}:raise RuntimeError('METADATA_REVIEW_FORBIDS '+e)
sys.addaudithook(guard);sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;E=R/'extracted';ROOT=R.parent
PIN=ROOT.parent/'manager88_k1_loaded11_hosted_gate/repair-v2'
MODULE='P196.K1WindowRetention.LoadedTables';STEM=MODULE.replace('.','/')
SOURCE='39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d'
OBJECT='1e068726f8aaf3008fd52760ba5933c0e914a2109ccfb6683afad5fe3f99849c'
CARRIER='487a661c3d2cf2c0848ed63fdf033e71049622f2'
MANIFEST='341bbfa9b63c558010f5179897be44cf0abc983d8a9694fbe52a13be00f32a49'
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p):
    p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def j(p):return json.loads(Path(p).read_text())
def ck(n,x):
    if not x:raise RuntimeError(n)
    checks.append(n)
archive=ref(R/'original_artifact.zip')
ck('exact actual artifact archive',archive['bytes']==17281644 and archive['sha256']=='c478a0fe898a9820a013e33ab2d653db84be3c4cf846bb9e212b4ef578089924')
members=[]
with zipfile.ZipFile(R/'original_artifact.zip') as z:
    ck('exact seventy unique members',len(z.namelist())==len(set(z.namelist()))==70)
    for n in z.namelist():
        p=PurePosixPath(n);ck('safe archive member '+n,not p.is_absolute() and '..' not in p.parts and '\\' not in n)
        raw=z.read(n);local=E/n
        ck('exact extracted artifact member '+n,local.is_file() and local.read_bytes()==raw)
        members.append({'member':n,'bytes':len(raw),'sha256':sha(raw)})
c=j(E/'packet-source/manifest.json');result=j(E/'result.json');accept=j(E/'loaded11-acceptance.json')
before=j(E/'before-bindings.json');after=j(E/'after-bindings.json');axiom=j(E/'axiom-audit.json');deps=j(E/'dependency-bindings.json')
ck('actual manifest pin',ref(E/'packet-source/manifest.json')['sha256']==result['manifest_sha256']==MANIFEST)
ck('actual reviewed retry controller',ref(E/'packet-source/gate.py')['sha256']==c['controls']['gate.py']=='06a7d376d9e87e3ac9a73f6e9c408354567099a0cccb9df6277e14e16961056d')
ck('actual reviewed retry workflow',ref(E/'workflow.yml.txt')['sha256']=='51fbacd020e544d3964eadfe122277b466aeca2b5971fe195a503b346420ed16')
for name,want in {**c['controls'],**c['input_files']}.items():
    ck('executed frozen packet file '+name,ref(E/'packet-source'/name)['sha256']==want)
ck('actual complete result accepted',result['status']=='PASSED_LOADED11_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS' and result['failure'] is None)
ck('actual run and source identity',result['carrier_commit']==CARRIER and result['allocation']=='github-actions:51680732175:1')
ck('exact native scope and counts',result['scope']==[MODULE] and result['native_processes_started']==result['stages']==3 and result['dependency_compilations']==result['dependency_replays']==0)
ck('acceptance record complete',accept['status']=='COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS_ACCEPTED' and accept['module']==MODULE and accept['source_sha256']==SOURCE and accept['object_sha256']==OBJECT)
known=j(ROOT/'CANONICAL_INTEGRATION_HANDOFF_68.json')
known_pairs={x['module']:x for x in known['accepted_primitive_inputs']+known['accepted_producers']}
pairs=c['expected_dependency_bindings'];names=[p['module'] for p in pairs]
ck('exact six original dependency scope',len(names)==len(set(names))==6 and deps['project_modules']==names and deps['modules']==pairs)
sources={};objects={}
for p in pairs:
    m=p['module'];stem=m.replace('.','/');s=ref(E/('sources/'+stem+'.lean.txt'));o=ref(E/('objects/'+stem+'.olean'))
    ck('actual old source '+m,s['sha256']==p['source_sha256']==known_pairs[m]['source_sha256'] and s['bytes']==p['source_bytes'])
    ck('actual old object '+m,o['sha256']==p['object_sha256']==known_pairs[m]['object_sha256'] and o['bytes']==p['object_bytes'])
    sources[m]=s['sha256'];objects[m]=o['sha256']
ck('dependency report exact',deps['sources']==sources and deps['objects']==objects and deps['dependency_compilations']==deps['dependency_replays']==0)
target_source=ref(E/('sources/'+STEM+'.lean.txt'));target_object=ref(E/('objects/'+STEM+'.olean'))
ck('actual accepted target source',target_source['sha256']==c['target']['sha256']==SOURCE and target_source['bytes']==10528)
ck('actual accepted target object',target_object['sha256']==result['target_object_sha256']==OBJECT)
all_sources={**sources,MODULE:SOURCE};all_objects={**objects,MODULE:OBJECT}
ck('exact actual source/object payload sets',{str(p.relative_to(E/'sources')) for p in (E/'sources').rglob('*.lean.txt')}=={m.replace('.','/')+'.lean.txt' for m in all_sources} and {str(p.relative_to(E/'objects')) for p in (E/'objects').rglob('*.olean')}=={m.replace('.','/')+'.olean' for m in all_objects})
ck('all sources unchanged before and after',before['sources']==after['sources']==result['source_hashes']==all_sources)
ck('target absent before compile and old objects unchanged',before['objects']==objects and MODULE not in before['objects'])
ck('exact final object union',after['objects']==result['object_hashes']==axiom['objects']==all_objects)
ck('acceptance retains exact six input pairs',accept['dependency_source_hashes']==sources and accept['dependency_object_hashes']==objects)
auditsha='42a58e204bcb91c342baaf4e74a6408f6e495717499c3b4cb7e3f6332edd8cdf'
ck('unchanged full intended audit actual bytes',ref(E/'ImportedAudit.lean.txt')['sha256']==ref(E/'packet-source/ImportedAudit.lean.txt')['sha256']==before['audit_sha256']==after['audit_sha256']==accept['executed_audit_sha256']==auditsha)
ck('unchanged original intended audit',ref(E/'packet-source/LoadedTablesImportedAudit.lean.txt')['sha256']=='de29f53902023f5e75657fcaf561d52233575be6147848f59ddc1078ceebf72b')

policy={'allowed_axioms':['propext','Classical.choice','Quot.sound'],'memory_bytes':2147483648,'stage_wall_seconds':30,'threads':1}
ck('frozen strict resource policy',c['policy']==policy and c['native_flags']==FLAGS and c['whole_native_wall_seconds']==120 and c['cleanup_grace_seconds']==10)
runtime=j(E/'runtime-bindings.json');original_runtime=j(ROOT/'word_run_51667777737/extracted/runtime-bindings.json')
ck('actual runtime manifest identity',ref(E/'runtime_manifest.json')['sha256']==runtime['manifest_sha256']==c['runtime']['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
ck('same original selected runtime inventory',runtime['selected']==original_runtime['selected'])
selected={x['path']:x for x in runtime['selected']}
ck('official checker source pin',runtime['checker_commit']==c['runtime']['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
ck('actual compiler binding pin',selected[c['runtime']['lean_path']]['sha256']==c['runtime']['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
ck('actual checker binding pin',selected[c['runtime']['checker_path']]['sha256']==c['runtime']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
ck('same runtime provider transport',runtime['providers'][-1]['provider']==c['archives']['runtime'] and runtime['providers'][-1]['sha256']==c['archives']['runtime']['sha256']=='5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8')
runtime_summary={'receipt':ref(E/'runtime-bindings.json'),'manifest':ref(E/'runtime_manifest.json'),'selected_count':len(selected),'compiler':selected[c['runtime']['lean_path']],'checker':selected[c['runtime']['checker_path']],'provider':runtime['providers'][-1],'binary_payload_rehashed_by_review':False}
stages=[];rawlogs={}
cwd='/home/runner/work/_temp/p196-r88-loaded11-51680732175/work'
tools=str(PurePosixPath(cwd).parent/'tools')
commands=[
[tools+'/'+c['runtime']['lean_path'],*FLAGS,'-o',STEM+'.olean',STEM+'.lean'],
[tools+'/'+c['runtime']['checker_path'],'--verbose',MODULE],
[tools+'/'+c['runtime']['lean_path'],*FLAGS,'ImportedAudit.lean']]
labels=['01-compile','02-replay','03-imported-audit']
for i,(label,kind,cmd) in enumerate(zip(labels,['compile','replay','audit'],commands)):
    rp=E/(label+'.json');lp=E/'logs'/(label+'.log');r=j(rp);raw=lp.read_text();rawlogs[label]=raw
    ck('actual successful native stage '+label,r['status']=='PASSED' and r['exit_code']==0 and r['timed_out'] is False and r['error_class'] is None and 'integrity_error' not in r)
    ck('actual exact native argv '+label,r['command']==cmd and r['cwd']==cwd and r['kind']==kind and r['module']==MODULE and r['stage']==label)
    ck('actual stage resources '+label,r['policy']==policy and len(r['cpu_affinity'])==1 and 0<=r['seconds']<30)
    ck('actual raw log binding '+label,ref(lp)['sha256']==r['log_sha256'])
    ck('no error warning sorry diagnostics '+label,not re.search(r'\b(?:warning|error):|\bsorryAx\b|\bsorry\b|\badmit\b',raw))
    ck('actual source context '+label,r['source_hashes']==all_sources)
    ck('same object context '+label,r['prior_objects']==(objects if i==0 else all_objects))
    ck('receipt accepted and embedded unchanged '+label,accept['receipts'][label]==ref(rp)['sha256'] and result['stage_receipts'][i]==r)
    if i==0:ck('new compiled object binding',r['produced_object_sha256']==OBJECT)
    stages.append({'receipt':ref(rp),'log':ref(lp),'stage':label,'kind':kind,'command':r['command'],'cwd':r['cwd'],'seconds':r['seconds'],'exit_code':r['exit_code'],'cpu_affinity':r['cpu_affinity'],'policy':r['policy'],'started_at_utc':r['started_at_utc'],'finished_at_utc':r['finished_at_utc']})
ck('exact stage receipt set',len(result['stage_receipts'])==len(accept['receipts'])==3 and set(accept['receipts'])==set(labels))
ck('actual official replay target log',rawlogs['02-replay']=='replaying P196.K1WindowRetention.LoadedTables\n')
ck('actual stage chronological order',all(datetime.fromisoformat(stages[i]['finished_at_utc'])<=datetime.fromisoformat(stages[i+1]['started_at_utc']) for i in range(2)))
phase_seconds=(datetime.fromisoformat(stages[-1]['finished_at_utc'])-datetime.fromisoformat(stages[0]['started_at_utc'])).total_seconds()
ck('actual native phase within total budget',0<=phase_seconds<120)
def axioms(raw):
    found={}
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms",raw,re.S):
        name=m.group(1) or m.group(3);ck('unique axiom report '+name,name not in found)
        found[name]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
    return found
compile_axioms=axioms(rawlogs['01-compile']);observed=axioms(rawlogs['03-imported-audit'])
ends=c['endpoints'];audit=(E/'ImportedAudit.lean.txt').read_text()
ck('eleven exact intended examples',len(re.findall(r'(?m)^example\b',audit))==len(ends)==len(set(ends))==11)
ck('eleven exact original axiom requests',re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',audit)==ends)
ck('eleven exact full type commands',re.findall(r'(?m)^#check @([\w.]+)\s*$',audit)==ends)
ck('actual compile and imported axioms agree',compile_axioms==observed and set(observed)==set(ends))
ck('all actual axioms allowed',all(set(v)<=ALLOWED for v in observed.values()))
ck('all acceptance axiom records agree',axiom['status']=='PASSED' and axiom['expected']==ends and axiom['observed']==observed==result['imported_axioms']==accept['observed_axioms'] and set(axiom['allowed'])==ALLOWED)
printed=list(re.finditer(r'(?m)^@?([A-Za-z_]\w*)\s*:',rawlogs['03-imported-audit']))
ck('eleven actual printed full types',[m.group(1) for m in printed]==[n.rsplit('.',1)[1] for n in ends])
types=[]
for i,m in enumerate(printed):
    text=rawlogs['03-imported-audit'][m.start():printed[i+1].start() if i+1<len(printed) else len(rawlogs['03-imported-audit'])].strip()
    ck('printed full type has binders '+m.group(1),'∀' in text)
    types.append({'theorem':ends[i],'printed_type':text,'observed_axioms':observed[ends[i]]})
workflow=j(E/'workflow-outcomes.json')
ck('actual workflow outcomes passed',workflow['carrier_commit']==CARRIER and workflow['run_id']=='51680732175' and workflow['controls']==workflow['gate']=='success')
start=j(E/'start.json')
ck('actual start allocation and manifest',start['carrier_commit']==CARRIER and start['run_id']=='51680732175' and start['allocation']=='github-actions:51680732175:1' and start['manifest_sha256']==MANIFEST)
F=ROOT/'loaded11_run_51679592695/extracted';failed=j(F/'result.json');bad=j(F/'01-compile.json')
ctx=c['repair_context']
ck('original failed result remains exact',ref(F/'result.json')['sha256']==ctx['original_failed_result_sha256']=='34c74cdd35fb5c1811d7d1d91df8ea3bed82b64cab52568967d48405e7a1d4c3')
ck('original failed stage remains exact',ref(F/'01-compile.json')['sha256']==ctx['original_failed_compile_receipt_sha256']=='3c6e2bf13cd33bf78bcec01b2cb9d09d157d9565857004168447b463f82e806f' and ref(F/'logs/01-compile.log')['sha256']==ctx['original_failed_compile_log_sha256'])
ck('first attempt remains failed without target acceptance',failed['status']=='FAILED_OR_INCOMPLETE' and failed['native_processes_started']==failed['stages']==1 and failed['target_object_sha256'] is None and bad['exit_code']==1)
ck('no first attempt replay audit relabeling',not (F/'02-replay.json').exists() and not (F/'03-imported-audit.json').exists())
ck('retry source relation explicit',ctx['original_source_sha256']=='01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb' and ctx['selected_repaired_source_sha256']==SOURCE and ctx['original_failed_run_id']==51679592695)
ck('scope and historical qualification retained',result['canonical_integration'] is False and result['original_decimal_196_status']=='UNDECIDED' and result['historical_qualification']==c['historical_qualification'] and 'Norm compilation omitted warningAsError' in c['historical_qualification'])
report={'status':'PASS_ACTUAL_LOADED11_RETRY_ACCEPTANCE','reviewer':'manager88 loaded11_gate_prepare independent artifact review','run_id':51680732175,'job_id_supplied_by_parent':159755254187,'artifact_id':17806153052,'source_commit':CARRIER,
'artifact':archive,'artifact_members':members,'target_source':target_source,'target_object':target_object,'manifest':ref(E/'packet-source/manifest.json'),'controller':ref(E/'packet-source/gate.py'),'workflow':ref(E/'workflow.yml.txt'),
'actual_stage_count':3,'actual_native_phase_seconds':phase_seconds,'actual_stages':stages,'six_dependency_pairs':pairs,'all_sources_unchanged':True,'same_target_object_replayed_and_audited':True,'before_bindings':ref(E/'before-bindings.json'),'after_bindings':ref(E/'after-bindings.json'),
'runtime_bindings':runtime_summary,'full_expected_type_examples':11,'actual_printed_full_types':11,'actual_imported_axiom_reports':11,'observed_axioms':observed,'printed_types':types,
'acceptance_receipt':ref(E/'loaded11-acceptance.json'),'result':ref(E/'result.json'),'axiom_audit':ref(E/'axiom-audit.json'),
'original_failure':{'run_id':51679592695,'status':'FAILED_NO_TARGET_ACCEPTANCE','result':ref(F/'result.json'),'compile_receipt':ref(F/'01-compile.json'),'compile_log':ref(F/'logs/01-compile.log'),'replay_started':False,'imported_audit_started':False},
'verified_scope':'Eleven loaded-table adapter contracts under their original complete hypotheses, including normalization, lookup/frame legality, length/crop/anchor bounds and conditional continuation retention.',
'nonclaims':['No parsing, C++ overflow, physical-table/carry agreement, coverage or orbit196 instantiation is established by this review.','No whole-repository canonical integration is claimed.','Runtime hashes are checked against actual recorded bindings and pinned original manifest; this metadata review did not refetch or rehash remote runtime payloads.'],
'historical_qualification':c['historical_qualification'],'canonical_integration':False,'original_decimal_196_status':'UNDECIDED','checks_passed':len(checks),'checks':checks,
'new_native_processes_started_by_reviewer':0,'network_calls_by_reviewer':0,'remote_mutations_by_reviewer':0,'old_dependency_proofs_repeated':False,'review_executable_sha256':ref(Path(__file__))['sha256']}
dest=R/'INDEPENDENT_ACTUAL_REVIEW.json';dest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'review':ref(dest),'review_executable':ref(Path(__file__)),'source_sha256':SOURCE,'object_sha256':OBJECT,'stage_seconds':[s['seconds'] for s in stages],'actual_phase_seconds':phase_seconds}))

