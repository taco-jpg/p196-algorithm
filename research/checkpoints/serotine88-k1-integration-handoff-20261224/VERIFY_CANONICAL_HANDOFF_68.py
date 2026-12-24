"""Metadata-only inventory of accepted proof artifacts; never launches Lean."""
from pathlib import Path
import hashlib,io,json,re,sys,tarfile,zipfile
R=Path('/workspace/scratch/075963184f49/manager88-k1-window-retention')
def guard(event,args):
    if event in {'subprocess.Popen','os.system','os.posix_spawn','os.fork','os.forkpty','os.exec','socket.connect'}:
        raise RuntimeError('METADATA_ONLY_NO_PROCESS_OR_NETWORK')
sys.addaudithook(guard)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def save(p,x):Path(p).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
checks=[]
def ck(label,ok):
    if not ok:raise RuntimeError(label)
    checks.append(label)
def ref(p):
    p=Path(p);b=p.read_bytes()
    return {'path':str(p),'relative_to_handoff':str(p.relative_to(R)),'bytes':len(b),'sha256':sha(b)}
S=R/'window_run_51663476753';N=R/'window_run_51664678232'
W0=R/'word_run_51667777737';W=R/'word40_final_run_51675599017';D=R/'dfs16_run_51677622413'
folders={'scans_original':S,'nat12':N,'word_producers':W0,'word40_final_audit':W,'dfs16':D}
specs={
'scans_original':(51663476753,17800415047,'717c36fe0ebc393bc7efdc84c86c30e926c0c65d','068041eb51a1ff0ede49f22b7eb2a0e8960ea85b5f71e803520999a6dfc5bc6d'),
'nat12':(51664678232,17800477645,'398d0305dfc2cb10f3fdb3547ce757022f0ceec6','046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f'),
'word_producers':(51667777737,17801671683,'1d0ecb7a8bf3e6c5631b97e5eb3b858a16c6e674','f8ddf2fa7516b4a256b57b501f19cefa0d689573d2b043158e239e985f1b6567'),
'word40_final_audit':(51675599017,17805210148,'5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258','fb268ffea7dfa4233a432d66da381cc7fc7e079e0fc8330376e11a3cbbdc97e7'),
'dfs16':(51677622413,17804753805,'333b8fefd1a37f79904b29818e2e9badc1c08b88','22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe')}
archives={};zips={}
for name,p in folders.items():
    run,art,commit,h=specs[name];record=ref(p/'original_artifact.zip')
    ck(name+' archive hash',record['sha256']==h)
    z=zipfile.ZipFile(p/'original_artifact.zip');zips[name]=z
    ck(name+' unique members',len(z.namelist())==len(set(z.namelist())))
    archives[name]={**record,'run_id':run,'artifact_id':art,'source_commit':commit,'member_count':len(z.namelist()),
      'parent_review':ref(p/'PARENT_REVIEW.json'),'native_execution_in_this_handoff':0}
ck('DFS exact parent review',ref(D/'PARENT_REVIEW.json')['sha256']=='39a4f1892911ca2148d009de9dbed4af32660fd6675049902d06552dc90e5c9f')
def artifact_file(name,member,want=None):
    p=folders[name]/'extracted'/member;r=ref(p)
    ck(name+' archived byte identity '+member,zips[name].read(member)==p.read_bytes())
    if want is not None:ck(name+' pinned hash '+member,r['sha256']==want)
    r.update(artifact=name,archive_member=member);return r
def accepted_stage(name,label,module=None):
    receipt=artifact_file(name,label+'.json');d=read(receipt['path'])
    ck(name+' passed '+label,d['status'] in ['PASSED','passed'] and d['exit_code']==0 and not d.get('timed_out',d.get('wall_timeout',False)) and not d.get('error_class'))
    logmember=('logs/'+label+'.log') if name!='dfs16' else ('target/'+d['log'])
    log=artifact_file(name,logmember,d['log_sha256'])
    if module:ck(name+' stage module '+label,d.get('module',module)==module)
    return {'receipt':receipt,'log':log,'command':d['command'],'seconds':d['seconds'],'kind':d.get('kind',d.get('label')),'policy':d.get('policy',{'address_space_bytes':d.get('address_space_bytes'),'wall_seconds_limit':d.get('wall_seconds_limit'),'cpu_affinity':d.get('cpu_affinity')})}
nm=read(N/'extracted/manifest.json');wm=read(W/'extracted/manifest.json');w0m=read(W0/'extracted/manifest.json');dm=read(D/'extracted/manifest.json')
nr=read(N/'extracted/result.json');wr=read(W/'extracted/result.json');dr=read(D/'extracted/target/strict-object-verification.json')
ck('Nat final accepted',nr['status']=='PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS' and nr['native_processes_started']==7)
ck('Word final accepted audit only',wr['status']=='PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS' and wr['native_processes_started']==1 and all(wr[k]==0 for k in ['producer_compilations','producer_replays','dependency_compilations','dependency_replays']))
ck('DFS accepted same object',dr['status']=='passed' and dr['same_object_replayed'] and dr['object_sha256']==dr['replayed_object_sha256'])
ck('DFS original import pairs unchanged',dr['import_pairs_before']==dr['import_pairs_after'])
allowed={'propext','Classical.choice','Quot.sound'}
def parse_axioms(text):
    out={}
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms",text,re.S):
        n=m.group(1) or m.group(3)
        ck('unique actual axiom query '+n,n not in out)
        out[n]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
    return out
audits={}
for label,name,source,receipt,observed,ends in [
('nat12','nat12','ImportedAudit.lean.txt','imported-audit',read(N/'extracted/axiom-audit.json')['observed'],nm['endpoints']),
('word40','word40_final_audit','ImportedAudit.lean.txt','imported-audit',read(W/'extracted/axiom-audit.json')['observed'],wm['endpoints']),
('dfs16','dfs16','target/AuditTarget.lean','target/imported-types-and-axioms',dr['imported_axioms'],dr['endpoints'])]:
    src=artifact_file(name,source);stage=accepted_stage(name,receipt)
    text=Path(src['path']).read_text();raw=Path(stage['log']['path']).read_text()
    printed=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',text);checks_in_source=re.findall(r'(?m)^#check\s+@?([\w.]+)\s*$',text)
    examples=len(re.findall(r'(?m)^example\b',text))
    ck(label+' endpoint order',printed==ends)
    ck(label+' actual endpoint axiom set',parse_axioms(raw)==observed and set(observed)==set(ends))
    ck(label+' allowed axioms',all(set(v)<=allowed for v in observed.values()))
    ck(label+' expected audit format',(examples,len(checks_in_source))=={'nat12':(0,12),'word40':(40,40),'dfs16':(16,0)}[label])
    audits[label]={'source':src,'stage':stage,'theorem_names':ends,'observed_axioms':observed,'expected_type_examples':examples,'full_type_check_commands':len(checks_in_source),'axiom_query_count':len(printed),'audit_kind':{'nat12':'Original full #check displays and axiom audit; no expected-type examples claimed.','word40':'Forty corrected explicit-binder intended-type examples, forty original #checks, forty axiom queries.','dfs16':'Sixteen full expected-type examples and sixteen axiom queries; no printed full-type display claim.'}[label]}
ck('exact 68 distinct audited theorem names',len(set(n for a in audits.values() for n in a['theorem_names']))==sum(len(a['theorem_names']) for a in audits.values())==68)

producers=[];primitives=[];theorems=[]
def pair(module,source_ref,object_ref,source_hash,object_hash,imports):
    ck(module+' exact source',source_ref['sha256']==source_hash)
    ck(module+' exact object',object_ref['sha256']==object_hash)
    actual=re.findall(r'(?m)^import\s+([\w.]+)\s*$',Path(source_ref['path']).read_text())
    ck(module+' exact imports',actual==imports)
    return {'module':module,'source':source_ref,'object':object_ref,'source_sha256':source_hash,'object_sha256':object_hash,
      'imports':imports,'project_imports':[x for x in imports if x.startswith('P196.')],
      'canonical_source_relative_path':module.replace('.','/')+'.lean',
      'object_module_relative_path':module.replace('.','/')+'.olean','source_bytes_verified':True,'object_bytes_verified':True}
for audit_key,targets in [('nat12',nm['targets']),('word40',wm['targets'])]:
    for index,t in enumerate(targets,1):
        m=t['module'];stem=m.replace('.','/')
        sr=artifact_file('word40_final_audit','sources/'+stem+'.lean.txt',t['sha256'])
        expected_object=(nr['target_objects'] if audit_key=='nat12' else wr['target_objects'])[m]
        ob=artifact_file('word40_final_audit','objects/'+stem+'.olean',expected_object)
        rec=pair(m,sr,ob,t['sha256'],expected_object,t['imports'])
        origin='scans_original' if m.endswith('.Scans') else ('nat12' if audit_key=='nat12' else 'word_producers')
        origin_index=1 if origin=='scans_original' else index
        acceptance=artifact_file(origin,f'{origin_index:02d}-module-acceptance.json')
        a=read(acceptance['path']);ck(m+' original acceptance binding',a['status']=='FULLY_ACCEPTED_MODULE' and a['source_sha256']==rec['source_sha256'] and a['object_sha256']==rec['object_sha256'] and a['endpoints']==t['endpoints'])
        stages={}
        for kind in ['compile','replay','imported-audit']:
            stages[kind]=accepted_stage(origin,f'{origin_index:02d}-{kind}',m)
            ck(m+' original stage receipt identity '+kind,stages[kind]['receipt']['sha256']==a['receipts'][kind]['sha256'])
        rec.update(role='accepted_producer',audited_theorem_count=len(t['endpoints']),audited_theorems=t['endpoints'],audit_group=audit_key,
          original_acceptance=acceptance,original_native_stages=stages,producer_origin=origin,
          final_group_audit=audit_key,acceptance_scope='Original same-object compile/replay/module audit plus recorded final group audit.')
        rec['corroborating_source_objects']=[]
        for origin_name in [origin,'word_producers']+(['nat12','dfs16'] if audit_key=='nat12' else []):
            if any(x['artifact']==origin_name for x in rec['corroborating_source_objects']):continue
            sp=('payload/sources/'+stem+'.lean') if origin_name=='dfs16' else ('sources/'+stem+'.lean.txt')
            op=('payload/lib/'+stem+'.olean') if origin_name=='dfs16' else ('objects/'+stem+'.olean')
            rec['corroborating_source_objects'].append({'artifact':origin_name,
              'source':artifact_file(origin_name,sp,rec['source_sha256']),
              'object':artifact_file(origin_name,op,rec['object_sha256'])})
        producers.append(rec)
m='P196.K1WindowRetention.DFS';stem=m.replace('.','/')
source=artifact_file('dfs16','payload/sources/'+stem+'.lean',dr['source_sha256'])
obj=artifact_file('dfs16','payload/lib/'+stem+'.olean',dr['object_sha256'])
imports=re.findall(r'(?m)^import\s+([\w.]+)\s*$',Path(source['path']).read_text())
dfs=pair(m,source,obj,dr['source_sha256'],dr['object_sha256'],imports)
dfs.update(role='accepted_producer',audited_theorem_count=16,audited_theorems=dr['endpoints'],audit_group='dfs16',producer_origin='dfs16',
 original_acceptance=artifact_file('dfs16','target/strict-object-verification.json'),
 original_native_stages={k:accepted_stage('dfs16','target/'+v,m) for k,v in [('compile','strict-compile'),('replay','official-same-object-replay'),('imported-audit','imported-types-and-axioms')]},
 final_group_audit='dfs16',acceptance_scope='Repaired source strictly compiled, exact resulting object replayed, unchanged full16 intended-type audit passed.')
producers.append(dfs)
ck('eight producer modules',len(producers)==8)
for rec in producers:
    text=Path(rec['source']['path']).read_text()
    for n in rec['audited_theorems']:
        ck('actual declaration '+n,bool(re.search(r'\b(?:theorem|lemma)\s+'+re.escape(n.rsplit('.',1)[1])+r'\b',text)))
        theorems.append({'name':n,'module':rec['module'],'source_sha256':rec['source_sha256'],'object_sha256':rec['object_sha256'],
          'source_relative_path':rec['canonical_source_relative_path'],'audit_group':rec['audit_group'],
          'audit_artifact':audits[rec['audit_group']]['source']['artifact'],'observed_axioms':audits[rec['audit_group']]['observed_axioms'][n],
          'producer_origin':rec['producer_origin']})
root7=W/'extracted/dependencies/root7.tar.gz';own=W/'extracted/dependencies/own.zip'
ck('root7 accepted archive hash',ref(root7)['sha256']==wm['archives']['root7']['sha256'])
ck('own accepted archive hash',ref(own)['sha256']==wm['archives']['own']['sha256'])
with tarfile.open(root7,'r:gz') as tar:
    rmraw=tar.extractfile('accepted_dependency_manifest.json').read();rm=json.loads(rmraw)
    ck('root7 accepted manifest',sha(rmraw)==wm['accepted_dependencies']['root7']['manifest_sha256'])
    root7_records={x['module']:x for x in rm['modules']}
    root7_blobs={m:(tar.extractfile(x['source_path']).read(),tar.extractfile(x['object_path']).read()) for m,x in root7_records.items()}
    for f in rm['files']:
        ck('root7 retained file '+f['path'],sha(tar.extractfile(f['path']).read())==f['sha256'])
with zipfile.ZipFile(own) as ownzip:
    om=json.loads(ownzip.read('manifest.json'));orr=json.loads(ownzip.read('result.json'))
    prior_member='prior/51659757464/original-artifact.zip';priorraw=ownzip.read(prior_member)
    ck('primitive original prefix archive',sha(priorraw)==om['reuse']['artifact_sha256'])
    priorzip=zipfile.ZipFile(io.BytesIO(priorraw))
    prior_manifest=json.loads(priorzip.read('manifest.json'))
    clear_member='prior/51659046443/original-artifact.zip';clearraw=priorzip.read(clear_member)
    ck('ClearBit original prefix archive',sha(clearraw)==prior_manifest['reuse']['artifact_sha256'])
    clearzip=zipfile.ZipFile(io.BytesIO(clearraw))
    archives['primitive_root7']={**ref(root7),'kind':'immutable_local-proof checkpoint transported as archive','provider':rm['provider'],'run_id':None,'artifact_id':None,'accepted_manifest_sha256':sha(rmraw),'qualification':rm['original_warning_policy_distinction']}
    archives['primitive_own22']={**ref(own),**wm['archives']['own'],'provider':wm['accepted_dependencies']['own']}
    archives['primitive_own11_prefix']={'kind':'nested_original_actions_artifact','container_archive':'primitive_own22','archive_member':prior_member,
       'bytes':len(priorraw),'sha256':sha(priorraw),**om['reuse']}
    archives['primitive_clearbit_prefix']={'kind':'nested_original_actions_artifact','container_archive':'primitive_own11_prefix','archive_member':clear_member,
       'bytes':len(clearraw),'sha256':sha(clearraw),**prior_manifest['reuse']}
    for key,z in [('primitive_own11_prefix',priorzip),('primitive_clearbit_prefix',clearzip)]:
        result_raw=z.read('result.json');prior_result=json.loads(result_raw)
        archives[key]['original_result']={'sha256':sha(result_raw),'status':prior_result['status'],'failure':prior_result['failure'],
          'accepted_modules':list(prior_result['accepted_targets']),'reused_modules':list(prior_result.get('reused_targets',{}))}
    ck('own primitive final audit accepted',orr['status']=='PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS')
    for t in wm['expected_dependency_bindings'][:6]:
        m=t['module'];stem=m.replace('.','/');sr=artifact_file('word40_final_audit','sources/'+stem+'.lean.txt',t['source_sha256']);ob=artifact_file('word40_final_audit','objects/'+stem+'.olean',t['object_sha256'])
        rec=pair(m,sr,ob,t['source_sha256'],t['object_sha256'],t['imports'])
        rec.update(role='accepted_primitive_input',included_in_68_count=False)
        if m in root7_records:
            original=root7_records[m];sb,obraw=root7_blobs[m]
            ck(m+' root7 source/object bytes',sha(sb)==rec['source_sha256'] and sha(obraw)==rec['object_sha256'])
            rec.update(original_provider='primitive_root7',original_acceptance=original,historical_warning_as_error=original['original_compile']['warning_as_error'])
        else:
            sb=ownzip.read('sources/'+stem+'.lean.txt');obraw=ownzip.read('objects/'+stem+'.olean')
            ck(m+' own22 source/object bytes',sha(sb)==rec['source_sha256'] and sha(obraw)==rec['object_sha256'])
            reused=m in orr['reused_targets'];original=orr['reused_targets'][m]['original_acceptance'] if reused else orr['accepted_targets'][m]
            zz=clearzip if m.endswith('.ClearBit') else (priorzip if reused else ownzip)
            ck(m+' primitive accepted source/object',original['status']=='FULLY_ACCEPTED_MODULE' and original['source_sha256']==rec['source_sha256'] and original['object_sha256']==rec['object_sha256'])
            stage_pins={}
            for kind,pin in original['receipts'].items():
                raw=zz.read(pin['path']);rd=json.loads(raw);log=zz.read('logs/'+rd['stage']+'.log')
                ck(m+' original primitive stage '+kind,sha(raw)==pin['sha256'] and rd['status']=='PASSED' and rd['exit_code']==0 and sha(log)==rd['log_sha256'])
                stage_pins[kind]={'member':pin['path'],'sha256':sha(raw),'log_member':'logs/'+rd['stage']+'.log','log_sha256':sha(log)}
            provider='primitive_clearbit_prefix' if m.endswith('.ClearBit') else ('primitive_own11_prefix' if reused else 'primitive_own22')
            rec.update(original_provider=provider,original_acceptance=original,original_stage_bindings=stage_pins,historical_warning_as_error=True)
        primitives.append(rec)
ck('six primitive input modules',len(primitives)==6)

repair_ref=artifact_file('dfs16','controls/source/REPAIR.json',dm['source_repair_sha256']);repair=read(repair_ref['path'])
old_ref=artifact_file('dfs16','controls/source/DFS.original.lean.txt',dm['original_source_sha256'])
new_ref=artifact_file('dfs16','controls/source/DFS.lean.txt',dr['source_sha256'])
audit_ref=artifact_file('dfs16','controls/source/ImportedAudit.explicit.lean.txt',dr['audit_sha256'])
contracts_ref=artifact_file('dfs16','controls/source/ImportedAudit.explicit.contracts.json',dr['contracts_sha256'])
diff_ref=artifact_file('dfs16','controls/source/proof-repair.diff')
import difflib
old=Path(old_ref['path']).read_text();new=Path(new_ref['path']).read_text()
ol,nl=old.splitlines(),new.splitlines()
edits=[{'tag':tag,'old_lines':[i+1,j],'new_lines':[k+1,l],'old':ol[i:j],'new':nl[k:l]} for tag,i,j,k,l in difflib.SequenceMatcher(None,ol,nl,autojunk=False).get_opcodes() if tag!='equal']
ck('exact four DFS proof-body edits',len(edits)==4 and sum(e['tag']=='replace' and e['old']==['    simp only [putDigit, if_pos rfl]'] and e['new']==['    simp only [putDigit, if_pos rfl, ite_true]'] for e in edits)==1 and sum(e['tag']=='insert' and len(e['new'])==1 and e['new'][0].strip()=='rfl' for e in edits)==3)
headers=[]
for n in dr['endpoints']:
    name=n.rsplit('.',1)[1]
    def header(text):
        match=re.search(r'\btheorem\s+'+re.escape(name)+r'\b',text)
        end=re.search(r':=\s*by\b',text[match.start():])
        return text[match.start():match.start()+end.start()]
    before,after=header(old),header(new)
    ck(n+' repaired complete header unchanged',before==after)
    headers.append({'theorem':n,'unchanged_header_sha256':sha(before.encode())})
ck('DFS repaired source identical to accepted payload',new.encode()==Path(source['path']).read_bytes())
history={
'nat':{'scans_original_run':51663476753,'scans_original_artifact':17800415047,'scans_three_original_stages_passed':True,'original_overall_result':'FAILED_AT_STEP_COMPILE',
'scans_reused_in_successful_nat12':True,'step_horizon_acceptance_run':51664678232,'step_horizon_acceptance_artifact':17800477645,'step_horizon_six_new_producer_stages_passed':True,'nat12_final_audit_new_stage_count':1,'successful_run_total_new_native_stages':7,'scans_recompiled_in_successful_nat12':False,
'first_failure_receipt':artifact_file('scans_original','02-compile.json'),'nat_final_result':artifact_file('nat12','result.json')},
'word':{'original_producer_run':51667777737,'original_producer_artifact':17801671683,'original_passed_producer_stages':12,'original_final_intended_audit_status':'FAILED','original_final_audit_errors':120,
'original_failure_receipt':artifact_file('word_producers','imported-audit.json'),'corrected_final_audit_run':51675599017,'corrected_final_audit_artifact':17805210148,
'new_final_audit_native_stages':1,'new_producer_compilations':0,'new_producer_replays':0,'original_four_objects_reused_unchanged':True,
'corrected_executed_audit_sha256':audits['word40']['source']['sha256'],'correction':'All forty intended propositions retained; explicit outer-binder applications repair the final audit only.',
'original_final_failure_log':artifact_file('word_producers','logs/imported-audit.log'),'final_result':artifact_file('word40_final_audit','result.json')},
'dfs':{'original_failed_run':repair['failed_run'],'original_failed_job':repair['failed_job'],'original_failed_source_commit':repair['failed_source_commit'],
'original_compile_exit':repair['strict_compile_exit'],'original_replay_started':repair['replay_started'],'original_imported_audit_started':repair['imported_audit_started'],
'prior_failure_evidence_checkpoint':dm['prior_failure_evidence_checkpoint'],'first_failure_evidence_status':'Referenced by immutable accepted artifact REPAIR.json; original failed run artifact is not relabeled as accepted.',
'accepted_run':51677622413,'accepted_artifact':17804753805,'accepted_native_stages':3,'repair_record':repair_ref,'repair_diff':diff_ref,'original_source':old_ref,'accepted_repaired_source':new_ref,
'exact_four_proof_body_edits':edits,'all_sixteen_complete_headers_byte_unchanged':headers,'unchanged_audit':audit_ref,'unchanged_contract_ledger':contracts_ref,
'contract_ledger_qualification':dm['contract_ledger_qualification'],'actual_global_acceptance':artifact_file('dfs16','global-verification.json')}}
allmods=primitives+producers;by={m['module']:m for m in allmods}
ck('closed fourteen-module source graph',len(by)==14 and all(d in by for m in allmods for d in m['project_imports']))
ordered=[];pending=set(by)
while pending:
    ready=sorted(m for m in pending if set(by[m]['project_imports'])<=set(ordered))
    ck('acyclic import graph step '+str(len(ordered)),bool(ready))
    ordered.extend(ready);pending.difference_update(ready)
ck('runtime compiler identity consistent',wm['runtime']['lean_sha256']==dm['compiler_sha256']==dr['compiler_sha256'])
ck('official checker identity consistent',wm['runtime']['checker_sha256']==dm['checker_sha256']==dr['checker_sha256'] and wm['runtime']['checker_commit']==dm['checker_source_commit'])
handoff={
'schema':'p196.canonical-integration-handoff68.v1','status':'ACTUAL_ACCEPTED_ARTIFACTS_HASH_VERIFIED_INTEGRATION_PENDING',
'canonical_integration_owner':28,'prepared_by_manager':88,'canonical_integration':False,'original_decimal_196_status':'UNDECIDED',
'accepted_producer_module_count':8,'accepted_primitive_input_module_count':6,'audited_producer_theorem_count':68,
'audit_group_counts':{k:len(a['theorem_names']) for k,a in audits.items()},'primitive_endpoint_counts_excluded_from_68':{'root7':10,'own22':22},
'proof_scope':'Conditional finite-window retention, bounded UInt64 refinement, and DFS leaf-count/exclusion statements under their original complete hypotheses. No decimal-196 resolution or executed 196-instance certificate is asserted.',
'archives':archives,'accepted_producers':producers,'accepted_primitive_inputs':primitives,'audited_theorems':theorems,'group_audits':audits,'acceptance_history':history,
'runtime_identity':{'lean_version':'4.19.0','compiler_sha256':dm['compiler_sha256'],'official_checker_sha256':dm['checker_sha256'],'official_checker_source_commit':dm['checker_source_commit']},
'historical_qualifications':['Norm original compilation omitted warningAsError; its original successful log, official replay and imported audit remain historical evidence.',
'The Nat12 audit prints and checks all twelve complete imported types; it does not contain explicit expected-type examples.',
'DFS16 has sixteen full expected-type examples and axiom queries but no #check full-type displays.',
'DFS16 uses Nat feasibility inside its UInt64 counter. Separate WordDFS guard transport is outside this handoff.',
'DFS contract ledger retains its original producer hash 282ec74e. The accepted repaired source257dc991 is connected by the pinned four-step repair and unchanged complete theorem headers.',
'Historical SOURCE_BINDING entries are preserved as historical metadata; actual runtime source/object pins in this handoff are authoritative.',
'No claim that .olean alone supplies Lake .trace or .ilean companions is made.'],
'integration_plan':{'owner':28,'repository':'taco-jpg/p196-algorithm','topological_order':ordered,
'files':[{'module':x['module'],'source_from':x['source']['path'],'source_to_project_relative':x['canonical_source_relative_path'],'source_sha256':x['source_sha256'],
'accepted_object_from':x['object']['path'],'object_module_relative_path':x['object_module_relative_path'],'object_sha256':x['object_sha256']} for x in [by[n] for n in ordered]],
'steps':['Compare canonical source paths with these pinned bytes; preserve any differing work for owner review.',
'Integrate the eight producer sources and any missing exact six primitive sources in dependency order, with unchanged bytes and complete hypotheses.',
'Retain every original acceptance artifact, failure distinction, same-object receipt and final audit referenced here.',
'If an accepted object cache is installed, copy only actual accepted objects under the canonical object root and preserve exact runtime identity. Do not synthesize .trace, .ilean or other Lake metadata.',
'Record canonical integration commit and the owner-approved integration verification result separately; this handoff does not constitute a canonical build.'],
'main_mutation_performed':False,'new_native_work_performed':False,'fabricated_companions':0},
'outside_this_handoff':['LoadedTables11 pending its separately owned gate; frozen controls remain untouched.','WordDFS7 guard transport.','Physical/canonical carry bridge and actual decimal-196 instantiation.','Explicit no-wrap and coverage premises required by any finite exclusion application.'],
'metadata_verification':{'status':'PASS','check_count':len(checks),'checks':checks,'actual_source_object_pairs_verified':14,'native_processes_started':0,'new_proofs':0,'network_calls':0,'remote_mutations':0,'subprocess_and_network_guard_active':True}}
handoff['archives']['dfs16']['permanent_accepted_evidence_publication']={'commit':'ea360d086bf8641f1d5549949b218065ed67cfa6','tree':'df6f6d4e22d067ba258c0bedafae35752bfcbe28','parent':'333b8fefd1a37f79904b29818e2e9badc1c08b88','repository_path':'research/checkpoints/serotine77-dfs16/accepted/51677622413','serotine_event':4498,'reported_by':'manager88 parent; publication by verifier77','independent_intake_check_count_reported':374,'independent_intake_sha256_prefix_reported':'1b9894ca','original_zip_sha256':archives['dfs16']['sha256'],'remote_readback_repeated_by_this_handoff':False}
save(R/'CANONICAL_INTEGRATION_HANDOFF_68.json',handoff)

lines=['# Canonical integration dependency ledger — 68 audited theorems','',
'**Integration owner: 28. Status: accepted artifact handoff; canonical integration pending. Original decimal196: UNDECIDED.**','',
'CANONICAL_INTEGRATION_HANDOFF_68.json maps all68 full theorem names, source/object SHA-256 values, actual artifact members, original stage receipts, imported audit sources, 和 observed axiom lists. Six primitive input modules are separate from the eight producer modules 和68 producer theorems.','',
'## Producer dependency graph','',
'Module names below use P196.K1WindowRetention. The abbreviation Mask. uses P196.K1MaskNormalization.','',
'| Producer | Theorems | Direct project imports | Producer run | Final audit run |','|---|---:|---|---:|---:|']
def short(n):return n.replace('P196.K1WindowRetention.','').replace('P196.K1MaskNormalization.','Mask.')
for m in producers:
    lines.append('| '+short(m['module'])+' | '+str(m['audited_theorem_count'])+' | '+', '.join(short(x) for x in m['project_imports'])+' | '+str(archives[m['producer_origin']]['run_id'])+' | '+str(archives[audits[m['audit_group']]['source']['artifact']]['run_id'])+' |')
for title,modules in [('Producer identities',producers),('Accepted primitive inputs',primitives)]:
    lines+=['','## '+title,'','| Module | Source SHA-256 | Object SHA-256 |','|---|---|---|']
    for m in modules:lines.append('| '+m['module']+' | '+m['source_sha256']+' | '+m['object_sha256']+' |')
lines+=['','## Acceptance history','',
'- **Nat12:** Scans passed its original three stages in run51663476753/artifact17800415047. That run then failed Step compilation. Run51664678232/artifact17800477645 reused Scans unchanged, accepted Step 和 Horizon through six new stages, 和 passed the final12 audit. That audit uses twelve complete #check displays 和 axiom queries; explicit expected-type examples are not claimed.',
'- **Word40:** run51667777737/artifact17801671683 passed twelve producer stages across Support, WordScans, WordStep, 和 WordHorizon; its final intended-type audit failed. Run51675599017/artifact17805210148 reused the same objects 和 passed one corrected audit containing40 expected-type examples,40 original #check commands, 和40 axiom queries. The continuation compiled/replayed no producer.',
'- **DFS16:** first run51676115262 failed strict compilation; replay 和 imported audit did not start. The accepted repair adds ite_true to one simplification 和 three rfl steps. All16 complete theorem headers, the audit, 和 the original contract ledger remain unchanged. Run51677622413/artifact17804753805 accepted repaired source257dc991 through strict compilation, official same-object replay, 和16 expected-type examples/axiom queries. Full-type #check displays are not claimed.',
'- **Primitive lineage:** Norm, Bounds, 和 Word64 retain provider7 checkpointffbe1ade06e1180f9224126783320072bd4fb139. ClearBit originated in run51659046443/artifact17797572177. PairSum originated in run51659757464/artifact17798471161, which reused ClearBit. Both were reused in run51660737673/artifact17799041000, which accepted PairSumWord64. The earlier runs failed only after their accepted prefixes. Norm’s original compile omitted warningAsError; the historical replay 和 imported audit remain explicit.',
'- **Permanent DFS evidence:** commit ea360d086bf8641f1d5549949b218065ed67cfa6, path research/checkpoints/serotine77-dfs16/accepted/51677622413, retains actual source commit333b, original ZIP22321408, 和 accepted run51677622413. Parent supplied this publication identity from event4498. The handoff also binds root148-check review39a4f189; it does not claim another remote readback.','',
'## Concrete integration','',
'Owner28 can use integration_plan.files as the exact copy map 和 integration_plan.topological_order as the closed14-module dependency order. Copy archival .lean.txt source bytes unchanged to their listed canonical .lean paths. Preserve original artifacts, failures, final audits, 和 same-object receipts in the integration record.','',
'Accepted .olean objects are tied to the pinned Lean4.19.0 compiler 和 official checker. They do not supply Lake .trace or .ilean companions; none are fabricated. Canonical commit/build acceptance requires a separate owner28 record. This handoff performs no main mutation, native work, or duplicated proof.','',
'## Mathematical boundary','',
'These are conditional finite-window retention, bounded UInt64 refinement, 和 DFS count/exclusion results under their complete original hypotheses. DFS16 counts with the Nat feasibility guard; WordDFS guard transport is separate. Actual decimal196 instantiation, physical/canonical carry transport, 和 required no-wrap/coverage premises remain open. Loaded11’s frozen gate is untouched.','',
'## Metadata verification','',
str(len(checks))+' actual metadata checks passed. All14 source/object pairs were hashed against artifact bytes. All68 theorem names were matched to producer declarations 和 actual imported axiom reports. Process 和 network spawning were forbidden.','',
'Handoff SHA-256: '+ref(R/'CANONICAL_INTEGRATION_HANDOFF_68.json')['sha256']+'.','']
ledger='\n'.join(lines)
ledger=re.sub(r'\b(all|All|run|Run|artifact|checkpoint|provider|source|commit|ZIP|root|review|final|containing|closed)(?=[0-9])',r'\1 ',ledger)
ledger=ledger.replace('和68','和 68').replace('和40','和 40').replace('和16','和 16').replace('Lean4.19.0','Lean 4.19.0')
(R/'CANONICAL_INTEGRATION_DEPENDENCY_LEDGER_68.md').write_text(ledger)
print(json.dumps({'status':'PASS_METADATA_ONLY','checks':len(checks),'producer_modules':len(producers),'primitive_inputs':len(primitives),'audited_theorems':len(theorems),'handoff':ref(R/'CANONICAL_INTEGRATION_HANDOFF_68.json'),'ledger':ref(R/'CANONICAL_INTEGRATION_DEPENDENCY_LEDGER_68.md'),'native_processes_started':0}))

