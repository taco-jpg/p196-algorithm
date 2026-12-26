#!/usr/bin/env python3
"""Data-only independent original-prefix verification; no controller import,
native execution, subprocess, network, ref update or final acceptance."""
import ast, hashlib, json, math, pathlib, re, sys

CANDIDATE='884f6d51c1f106dbb0c8ba17a7096813020dd21c'
CUSTODY='281a739d25ce30fda952a5797a1f1d62f47330d5'
PREFIX='reports/research/Direct196Nongrowth/MirroredPhysicalFourR2/51965751021_1'
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredNext'
SHORT='ElevenFiveFourMirroredNext'
FOUNDATION='P196.Foundations.LychrelDigitSums'
QNINE='P196.Direct196Nongrowth.QNineCarryLocalControl'
INLET='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
OLD=[FOUNDATION,QNINE,INLET]
BASE='r91-mirrored-physical-four-prepare/packet/'
RUN='r91-mirrored-physical-four-run/'
MOD=RUN+'modules/00-'+SHORT+'/'
WORK='/home/runner/work/_temp/'+RUN+'work'
RUNTIME='/workspace/scratch/ffba608bf883/native_runtime'
ENDPOINTS=[MODULE+'.physical_mirrored_incoming_next_profile',MODULE+'.physical_mirrored_twelve_exit_bound']
SOURCE_PIN={'bytes':30715,'sha256':'3ded7eee4fd5c81283ab9a10d9dfec8a47219ef06d415a725aca66ce96818f18','git_blob':'c3b01771ef0a47189a484f114bd6bc43ff78f507'}
AUDIT_PIN={'bytes':4331,'sha256':'914b1cf163a4bfb1001587e42043c21f3ecb33ef426680c228fbaa017adf46ed','git_blob':'2004c08913d2c6f01fb08d1d7f41d26b214a5a69'}
OBJECT_PIN={'bytes':2995536,'sha256':'ff505a59d0ed032d99632e30d6e92789a3fdfce77a239d9a958decfe6016cff2','git_blob':'ac49ea571fc0555cda9327f3cb07fe761bc45279'}
CONTROL_PIN={'bytes':47048,'sha256':'5bf729f115f638c8c420ff99ed9321b52dbb5fa70cd75d8602dc481984b4798c','git_blob':'a53078b83e261e9a95ac181eb95a7ca4393dd617'}
MANIFEST_PIN={'bytes':19868,'sha256':'ce59b692da69b6e733ccb121dc8134eee26014366590debc98c3800606a5bcf5','git_blob':'9e24d8f5e688b0d75ded50c72533165031a4ace1'}
PROPOSAL_PIN={'bytes':9011350,'sha256':'a3d75adf0ae304f3f7384448ef1f64610b41586524db624a1a21fe29e49e4167'}
PRIOR_PIN={'bytes':512636,'sha256':'67a8c93c21a38ea15e38ac0419fe31f4b13a34c487d25cb1ba1b1d9903d86368','git_blob':'000eae73f70ce75a9f5f0e153a4adf0ca02ead97'}
REVIEW_PIN={'bytes':32239,'sha256':'1dd755cfcdaec601cfd48511bdfecbf0986a206574979dd63e8eb577e7993043','git_blob':'c758d24409fbeaa2e6afbc26b502077d4d712782'}
SUCCESS='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
AXIOMS=['propext','Classical.choice','Quot.sound']
checks=[]

def pin(value):
    b=value.encode('utf-8') if isinstance(value,str) else value
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def check(name,condition,evidence=None):
    item={'name':name,'passed':bool(condition)}
    if evidence is not None: item['evidence']=evidence
    checks.append(item)
    if not condition: raise AssertionError(name)

def bind(name,body,expected):
    actual=pin(body)
    check(name,all(actual[k]==v for k,v in expected.items()),{'actual':actual,'expected':expected})
    return actual

def tx(raw,path): return raw[path]['raw']
def js(raw,path): return json.loads(tx(raw,path))
def compact(s): return re.sub(r'\s+','',s)
def read(p): return pathlib.Path(p).read_bytes()
def function_text(source,name):
    ns=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name==name]
    check('one inspected function '+name,len(ns)==1)
    return ast.get_source_segment(source,ns[0])

def verify(proposal_path,original_path,candidate_path,object_path,prior_path):
    proposal_raw=read(proposal_path);bind('exact reviewed Physical4 R2 proposal',proposal_raw,PROPOSAL_PIN)
    q=json.loads(proposal_raw);P=q['payload_files']
    check('exact230 reviewed payload',len(P)==230 and q['payload_tree']['root']=='f8338c44b81cab1fec50a65cfe18af90a30582d2')
    prior_raw=read(prior_path);bind('existing complete independent controller report',prior_raw,PRIOR_PIN)
    prior=json.loads(prior_raw)
    check('prior2559+23 PASS retained without recounting',prior['check_count']==2559 and prior['failure_count']==0 and prior['finding_count']==23 and prior['current_payload_tree']==q['payload_tree']['root'])
    original_raw=read(original_path);installed_raw=read(candidate_path)
    original=json.loads(original_raw);installed=json.loads(installed_raw);R=original['raw_files'];I=installed['raw_files']
    bind('exact Root original manifest',original['manifest_raw'],MANIFEST_PIN);m=json.loads(original['manifest_raw'])
    check('exact custody commit and report root',original['custody_commit']==CUSTODY and original['custody_prefix']==PREFIX)
    check('original candidate/run/job/attempt',(m['candidate'],m['run_id'],m['job_id'],m['run_attempt'])==(CANDIDATE,51965751021,160668996244,1))
    check('original aggregate provider failure retained',m['provider_conclusion']=='failure')
    check('original LOG1 ZIP0 closed',m['original_log_reads']==1 and m['archive_reads']==0 and m['complete_original_archive_remains_unacquired'] is True)
    check('Root original decoder provenance retained',m['decoder']=={'git_blob':'7eae57eaf53e3768e6954a45ebeb8651ed819063','checks':812,'frames':264})
    check('Root whole original log locator retained',m['original_log']=={'bytes':4689357,'sha256':'eb9dc0013f0052148f204a1ceb5e471f7e2ab54222f1990256b226c85ab44029','git_blob':'1b731decbbf92c33ad0fd1180d0396ca35a91a71'})
    members={x['path']:x for x in m['members']};exact={p:x for p,x in members.items() if x['status']=='EXACT'};absent={p:x for p,x in members.items() if x['status']=='ABSENT'}
    check('77 unique original allowlist statuses',len(members)==len(m['members'])==77 and len(exact)==46 and len(absent)==31)
    binary_path=RUN+'work/'+MODULE.replace('.','/')+'.olean'
    check('all45 exact text paths present',set(R)==set(exact)-{binary_path} and len(R)==45)
    for path,item in R.items():
        check('safe original path '+path,not pathlib.PurePosixPath(path).is_absolute() and '..' not in pathlib.PurePosixPath(path).parts)
        mp={k:exact[path][k] for k in ('bytes','sha256','git_blob')};bind('saved original bytes '+path,item['raw'],mp)
        check('actual Git custody response '+path,item['returned_blob']==mp['git_blob'] and item['ref']==CUSTODY and item['repository_path']==PREFIX+'/actual/'+path and item['pin']==mp)
    bind('independent saved original object binary readback',read(object_path),OBJECT_PIN)
    check('original manifest object binding',{k:members[binary_path][k] for k in OBJECT_PIN}==OBJECT_PIN)
    br=original['binary_readback'];check('object data-only Git base64 readback',br['returned_blob']==OBJECT_PIN['git_blob'] and br['encoding']=='base64' and br['git_lfs_pointer'] is False)
    check('original new target trace explicitly absent',RUN+'work/'+MODULE.replace('.','/')+'.trace' in absent)
    check('actual candidate metadata',installed['candidate']==installed['commit']['sha']==CANDIDATE)
    wanted={'physical_four_gate.py','prepare_physical_four.py','successor_gate.py','consumer_runtime_hydrate.py','input.json','SOURCE_AUTHORITIES.json','PREPARED_CONTROL.json','payload_manifest.json','WORKFLOW.yml'}
    check('nine actual critical candidate readbacks',set(I)==wanted)
    for name,item in I.items():
        body=q['workflow']['content'] if name=='WORKFLOW.yml' else P[name]
        bind('installed candidate identity '+name,item['raw'],pin(body))
        check('installed candidate exact bytes '+name,item['raw']==body and item['ref']==CANDIDATE and item['returned_blob']==pin(body)['git_blob'])
    prep_raw=tx(R,BASE+'control.json');bind('actual prepared control',prep_raw,CONTROL_PIN)
    check('actual installed current control equals reviewed model',prep_raw==P['PREPARED_CONTROL.json']==I['PREPARED_CONTROL.json']['raw'])
    C=json.loads(prep_raw);planned=json.loads(P['input.json'])
    check('actual input equals reviewed installed input',tx(R,BASE+'provenance/input.json')==P['input.json']==I['input.json']['raw'])
    for field in ('modules','dependencies','accepted_imports','source_authorities','source_origins','toolchain','checker_commit','runtime'):check('prepared input field '+field,C[field]==planned[field])
    for path in ('r91-mirrored-physical-four-preflight/control.json',RUN+'control.json'):
        check('runtime JSON values '+path,js(R,path)==C)
        check('exact ASCII-escaped save serialization '+path,tx(R,path)==json.dumps(C,indent=2)+'\n')
    check('exact prepared UTF8 serialization',prep_raw==json.dumps(C,indent=2,ensure_ascii=False)+'\n')
    check('serialization difference is preserved',tx(R,RUN+'control.json')!=prep_raw)
    check('original four module order and full8 counts',[r['module'] for r in C['modules']]==q['module_order'] and [len(r['endpoints']) for r in C['modules']]==[2,2,2,2])
    check('original old3 map and zero rebuilds',list(C['dependencies'])==OLD and C['dependency_compilations']==C['dependency_replays']==0)
    check('87 member map excludes control',len(C['files'])==87 and 'control.json' not in C['files'])
    check('actual component-sorted file map',list(C['files'])==sorted(C['files'],key=lambda x:pathlib.PurePosixPath(x).parts))
    contexts=json.loads(P['ACCEPTED_CONTEXTS.json']);projection=json.loads(P['PREPARATION_PROJECTION.json'])
    oldpaths={'work/'+name.replace('.','/')+suffix:desc for name,spec in contexts['materials'].items() for suffix,desc in spec['material'].items()}
    member_evidence=[]
    for rel,expected in C['files'].items():
        if BASE+rel in R: ap=pin(tx(R,BASE+rel));origin='EXPORTED_ORIGINAL_TEXT'
        elif rel in oldpaths and not rel.endswith('.lean'):ap=oldpaths[rel];origin='ACTUAL_COPY_RECEIPT_AND_ORIGINAL_ACCEPTED_DESCRIPTOR'
        else:
            if rel in P: body=P[rel]
            elif rel.startswith('provenance/') and rel[11:] in P:body=P[rel[11:]]
            elif rel.startswith('work/') and rel.endswith('.lean'):
                mp=rel[5:];target='sources/'+pathlib.PurePosixPath(mp).stem+'.lean.txt'
                body=P[target] if target in P else P['accepted-source-reference/'+mp+'.txt']
            else:raise AssertionError('Unresolved prepared member '+rel)
            ap=pin(body);origin='EXACT_REVIEWED_PAYLOAD_BOUND_BY_INSTALLED_CONTROL'
        check('prepared member '+rel,all(ap[k]==expected[k] for k in ('bytes','sha256')))
        member_evidence.append({'path':rel,'pin':expected,'verification':origin})
    prep=js(R,'r91-mirrored-physical-four-prepare/preparation.json')
    check('original successful preparation identity',prep['source_commit']==CANDIDATE and prep['workflow_run']=='51965751021' and prep['modules']==q['module_order'])
    check('original preparation manifest/control',prep['control_sha256']==CONTROL_PIN['sha256'] and prep['payload_manifest_sha256']==pin(P['payload_manifest.json'])['sha256'])
    check('old3 seven files copied',prep['copied_old_module_count']==3 and prep['copied_old_file_count']==7)
    for k in ('native_processes','dependency_compilations','dependency_replays','provider_proof_archives_downloaded'):check('preparation zero '+k,prep[k]==0)
    for path,key in [('ACCEPTED_CONTEXT_VALIDATION.json','accepted_context_receipt'),('ACCEPTED_IMPORT_COPY_RECEIPT.json','copy_receipt_projection'),('SOURCE_VALIDATION.json','source_review_receipt')]:check('actual preparation receipt '+path,js(R,BASE+'provenance/'+path)==projection[key])
    ctx=js(R,BASE+'provenance/ACCEPTED_CONTEXT_VALIDATION.json');copies=js(R,BASE+'provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json');srcval=js(R,BASE+'provenance/SOURCE_VALIDATION.json')
    check('copy context exact',copies['contexts']==ctx and ctx['semantic_old_modules']==OLD and ctx['semantic_old_count']==3)
    check('both original one-module accepted contexts',[(x['id'],x['original_module_count'],x['original_endpoint_count'],x['current_old_native_processes']) for x in ctx['original_context_groups']]==[('qnine',1,3,0),('inlet',1,2,0)])
    for obj,name in ((ctx,'context'),(copies,'copy'),(srcval,'source')):
        for k in ('dependency_compilations','dependency_replays','provider_proof_archives_downloaded','native_processes'):check('actual '+name+' zero '+k,obj[k]==0)
    check('seven unique copied members',len(copies['files'])==len({(x['module'],x['suffix']) for x in copies['files']})==7)
    for item in copies['files']:
        spec=contexts['materials'][item['module']]['material'][item['suffix']]
        check('actual copied old member '+item['module']+item['suffix'],all(item[k]==spec[k] for k in ('bytes','sha256','git_blob')))
        k={'.lean':'source_sha256','.olean':'object_sha256','.trace':'trace_sha256'}[item['suffix']]
        check('copy dependency match '+item['module']+item['suffix'],item['sha256']==C['dependencies'][item['module']][k])
    row=C['modules'][0];metadata=json.loads(P['targets/'+SHORT+'/ENDPOINTS.json'])
    source=tx(R,RUN+'work/'+MODULE.replace('.','/')+'.lean');audit=tx(R,MOD+'ImportedAudit.lean')
    bind('original executed source',source,SOURCE_PIN);bind('original executed full2 audit',audit,AUDIT_PIN)
    check('source prepared/executed/reviewed exact',source==tx(R,BASE+'work/'+MODULE.replace('.','/')+'.lean')==P['sources/'+SHORT+'.lean.txt'])
    check('audit prepared/executed/reviewed exact',audit==tx(R,BASE+'audits/'+SHORT+'.lean.txt')==P['audits/'+SHORT+'.lean.txt'])
    check('target0 literal direct import',row['module']==MODULE and row['imports']==[QNINE] and re.findall(r'^import\s+(\S+)',source,re.M)==[QNINE])
    check('Foundation transitive through QNine',re.findall(r'^import\s+(\S+)',P['accepted-source-reference/P196/Direct196Nongrowth/QNineCarryLocalControl.lean.txt'],re.M)==[FOUNDATION])
    check('full2 exact metadata endpoints and examples',row['endpoints']==metadata['endpoints']==ENDPOINTS and row['type_examples']==metadata['type_examples'] and len(row['type_examples'])==2)
    check('exact batched audit layout',(row['audit_header'],row['audit_layout'],row['audit_query_order'])==(metadata['audit_header'],'batched','examples_then_queries'))
    rendered=row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+ep+'\n' for ep in ENDPOINTS)
    check('complete literal audit render equals original',rendered==audit)
    check('exact2 imported examples and named queries',len(re.findall(r'^example\b',audit,re.M))==2 and re.findall(r'^#print axioms (\S+)$',audit,re.M)==ENDPOINTS)
    for option in ('set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000'):check('source and audit option '+option,option in source and option in audit)
    rvraw=P['targets/'+SHORT+'/independent_source_review.json'];bind('genuine current source delta authority',rvraw,REVIEW_PIN);rv=json.loads(rvraw)
    check('current104+11 review no blocker',rv['check_count']==104 and rv['finding_count']==11 and rv['all_checks_pass'] is True and rv['failure_count']==0)
    check('original214+28 authority separately retained',rv['original_full_review']['git_blob']=='69a5d6a0b2071c67df070479c8c7472ba8396126' and rv['original_full_review']['checks']==214 and rv['original_full_review']['findings']==28)
    check('current review source/audit pins',all(rv['source'][k]==SOURCE_PIN[k] for k in ('bytes','sha256')) and all(rv['audit'][k]==AUDIT_PIN[k] for k in ('bytes','sha256')))
    check('actual source-validation current authority',srcval['modules'][0]['module']==MODULE and srcval['modules'][0]['source']==SOURCE_PIN and srcval['modules'][0]['audit']==AUDIT_PIN and srcval['modules'][0]['review_blobs']==[REVIEW_PIN['git_blob']])
    predicate=re.search(r'^def MirroredInletFourRows \(u : Nat → Nat\) \(L p : Nat\) : Prop :=\n([\s\S]*?)(?=\n\n)',source,re.M)
    check('literal predicate body available',predicate is not None)
    inline=' '.join(line.strip()+(';' if line.strip().startswith('let ') else '') for line in predicate.group(1).splitlines())
    fulltypes=[]
    for index,ep in enumerate(ENDPOINTS):
        short=ep.rsplit('.',1)[1];match=re.search(r'^theorem '+re.escape(short)+r'\b([\s\S]*?) := by',source,re.M)
        check('public source header '+short,match is not None);public='example'+match.group(1)
        if index==0:
            check('one predicate use expanded',public.count('MirroredInletFourRows u L p')==1)
            public=public.replace('MirroredInletFourRows u L p','('+inline+')')
        example=row['type_examples'][index];head,proof=example.rsplit(' := by',1)
        check('whole expanded public type '+short,compact(public)==compact(head))
        call=re.fullmatch(r'\s*exact\s+'+re.escape(ep)+r'\s+(.+?)\s*',proof,re.S)
        check('exact public endpoint application '+short,call is not None);args=call.group(1).split()
        check('complete ordered arguments '+short,args==rv['public_argument_names'][index] and len(args)==[32,29][index])
        fulltypes.append({'endpoint':ep,'argument_count':len(args),'argument_names':args,'public_source_header':'theorem '+short+match.group(1),'fully_expanded_example':example,'example_pin':pin(example)})
    check('actual module control equals row',js(R,MOD+'evidence/control.json')==row)
    check('module control serialization exact',tx(R,MOD+'evidence/control.json')==json.dumps(row,indent=2)+'\n')
    reuse=js(R,MOD+'evidence/dependency-reuse.json')
    check('actual original old3 dependency snapshot',reuse['original_dependencies']==C['dependencies'])
    check('original index0 has no earlier new target',reuse['accepted_prior_targets']==[])
    check('actual snapshot zero old compile/replay',reuse['dependency_compilations']==reuse['dependency_replays']==0)
    result=js(R,MOD+'result.json')
    check('actual strict new-module success',result['status']==SUCCESS and result['module']==MODULE)
    fields={'source_sha256':SOURCE_PIN['sha256'],'audit_sha256':AUDIT_PIN['sha256'],'object_sha256':OBJECT_PIN['sha256'],'object_bytes':OBJECT_PIN['bytes'],'control_sha256':CONTROL_PIN['sha256'],'driver_sha256':pin(I['physical_four_gate.py']['raw'])['sha256'],'source_commit':CANDIDATE,'workflow_run':'51965751021','full_type_examples':2,'native_processes':3,'dependency_compilations':0,'dependency_replays':0,'original_source_commit':None,'original_source_packet_blob':'7e19c232bcd654510a53d775c5b2132718a62596','independent_source_review_blob':REVIEW_PIN['git_blob']}
    for k,v in fields.items():check('actual result '+k,result[k]==v)
    check('result full2 complete intended types',result['endpoints']==ENDPOINTS and result['explicit_type_examples']==row['type_examples'])
    check('result source review set exact',result['independent_source_review_blobs']==[REVIEW_PIN['git_blob']])
    sp=WORK+'/'+MODULE.replace('.','/')+'.lean';op=sp[:-5]+'.olean';ap='/home/runner/work/_temp/'+MOD+'ImportedAudit.lean'
    lean=RUNTIME+'/runtime/toolchain/bin/lean';checker=RUNTIME+'/runtime/checker/.lake/build/bin/lean4checker'
    commands={'compile':[lean,'-DwarningAsError=true','-j1','-o',op,sp],'replay':[checker,'-v',MODULE],'audit':[lean,'-DwarningAsError=true','-j1',ap]}
    records=[];stages=[];times=[10.495689235,5.9323354790000025,0.4203271020000017]
    for index,stage in enumerate(('compile','replay','audit')):
        rp=MOD+'evidence/'+stage+'.json';lp=MOD+'evidence/'+stage+'.log';rec=js(R,rp);log=tx(R,lp);records.append(rec)
        fields={'stage':stage,'status':'PASS','exit_code':0,'command':commands[stage],'cwd':WORK,'LEAN_PATH':WORK,'LEAN_NUM_THREADS':'1','limits':LIMITS,'source_sha256':SOURCE_PIN['sha256'],'audit_source_sha256':AUDIT_PIN['sha256'],'dependency_reuse_sha256':pin(tx(R,MOD+'evidence/dependency-reuse.json'))['sha256'],'log_sha256':pin(log)['sha256'],'object_sha256':OBJECT_PIN['sha256'],'object_bytes':OBJECT_PIN['bytes']}
        for k,v in fields.items():check('original '+stage+' '+k,rec[k]==v)
        check('original '+stage+' bounded elapsed seconds',isinstance(rec['seconds'],(int,float)) and math.isfinite(rec['seconds']) and 0<=rec['seconds']<1200 and rec['seconds']==times[index])
        check('original '+stage+' no launch/binding failure',not any(k in rec for k in ('launch_error','binding_error')))
        if stage=='compile':check('no object before original compile','input_object_sha256' not in rec)
        else:check('original '+stage+' exact same input/output object',rec['input_object_sha256']==OBJECT_PIN['sha256']==rec['object_sha256'])
        if stage in ('compile','audit'):
            pattern=re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]",re.S);found=pattern.findall(log);ax={ep:[x.strip() for x in body.split(',') if x.strip()] for ep,body in found}
            check('original '+stage+' exactly both axiom outputs',len(found)==2 and list(ax)==ENDPOINTS)
            for ep in ENDPOINTS:check('original '+stage+' standard axioms '+ep,ax[ep]==AXIOMS)
            check('original '+stage+' no residual diagnostics',pattern.sub('',log).strip()=='')
            check('actual result matches '+stage+' axiom map',result['axioms']==ax)
        else:check('checker exact new-module replay log',log=='replaying '+MODULE+'\n')
        stages.append({'stage':stage,'receipt':{**pin(tx(R,rp)),'path':rp},'log':{**pin(log),'path':lp},'record':rec})
    check('all original stage records identical to result',records==result['records'] and len(records)==3)
    check('autoImplicit option not invented as argv',all(not any('autoImplicit' in x for x in rec['command']) for rec in records))
    runtime=js(R,'r91-mirrored-physical-four-runtime-receipt.json')
    check('exact accepted runtime hydration identity',runtime['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH' and runtime['artifact_id']==17786433755 and runtime['workflow_run']==51633588102)
    fields={'artifact_sha256':'5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8','bundle_sha256':'0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80','manifest_sha256':C['runtime']['manifest_sha256'],'export_receipt_sha256':C['runtime']['export_receipt_sha256'],'destination':RUNTIME,'records_verified':5145,'regular_files_verified':4672,'native_processes_launched':0,'runtime_builds':0,'p196_compilations':0,'p196_replays':0,'proof_acceptance_credit':0}
    for k,v in fields.items():check('actual runtime receipt '+k,runtime[k]==v)
    check('original runtime catalogue failure retained',runtime['source_workflow_catalogue_failure_preserved'] is True and runtime['source_workflow_outcomes']['outcomes']['CATALOG_OUTCOME']=='failure')
    driver=I['physical_four_gate.py']['raw'];helper=I['successor_gate.py']['raw']
    check('installed gate checks runtime before and after',driver.count('h.validate_runtime(args, control)')==2 and driver.index('h.validate_runtime(args, control)')<driver.index('records.append(h.run_stage("compile"'))
    validate=function_text(helper,'validate_runtime')
    check('accepted helper verifies compiler/checker byte pins',"digest(executable) == receipt[key] == manifest[key] == pin[key]" in validate and "control['checker_commit']" in validate)
    body=function_text(helper,'run_stage')
    check('accepted stage helper same object and snapshots',"record.get('input_object_sha256') == record.get('object_sha256')" in body and 'check_snapshots(snapshots)' in body)
    check('exact original accepted helper bytes',pin(helper)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
    check('old identity guard before all native',driver.index('"Old dependency identity mismatch: "')<driver.index('records.append(h.run_stage("compile"'))
    check('post-stage source/dependency snapshots','h.check_snapshots(snapshots)' in driver)
    aggregate=js(R,RUN+'result.json');progress=js(R,RUN+'progress.json');failed=C['modules'][1]['module']
    check('aggregate FAILED at EightOne',aggregate['status']=='FAILED' and aggregate['failed_module']==failed and aggregate['native_processes']==4)
    check('aggregate exact candidate and run',aggregate['source_commit']==CANDIDATE and aggregate['workflow_run']=='51965751021')
    check('exactly one completed prefix',len(aggregate['accepted_modules'])==len(progress['accepted_modules'])==1)
    accepted=aggregate['accepted_modules'][0]
    check('aggregate binds original result bytes',accepted['result_sha256']==pin(tx(R,MOD+'result.json'))['sha256'] and accepted['result_path']=='modules/00-'+SHORT+'/result.json')
    check('aggregate/progress retain whole successful result',{k:v for k,v in accepted.items() if k not in ('result_path','result_sha256')}==result and progress['accepted_modules']==aggregate['accepted_modules'])
    check('last progress retains incomplete aggregate',progress['status']=='IN_PROGRESS' and progress['next_module']==failed and progress['native_processes']==3)
    ff=RUN+'modules/01-'+failed.rsplit('.',1)[1]+'/';fr=js(R,ff+'result.json');fc=js(R,ff+'evidence/compile.json')
    check('failed following module excluded',fr['status']=='FAILED' and fr['module']==failed and fr['completed_records']==[] and fc['exit_code']!=0 and fc['status']=='FAIL')
    for stage in ('replay','audit'):
        for suffix in ('json','log'):check('failed following absent '+stage+'.'+suffix,ff+'evidence/'+stage+'.'+suffix in absent)
    for index in (2,3):
        name=C['modules'][index]['module'];folder=RUN+'modules/'+str(index).zfill(2)+'-'+name.rsplit('.',1)[1]+'/'
        for suffix in ('result.json','evidence/compile.json','evidence/replay.json','evidence/audit.json'):check('unstarted '+name+'/'+suffix,folder+suffix in absent)
    for name in [r['module'] for r in C['modules']][1:]:check('excluded object absent '+name,RUN+'work/'+name.replace('.','/')+'.olean' in absent)
    pf=js(R,'r91-mirrored-physical-four-preflight/result.json')
    check('preflight gives no native acceptance',pf['status']=='PREPARED_ONLY' and pf['native_processes']==0 and pf['accepted_modules']==[])
    outcomes=js(R,'r91-mirrored-physical-four-job-outcomes.json')
    check('job outcomes actual failure scope',outcomes['source_commit']==CANDIDATE and outcomes['workflow_run']=='51965751021' and outcomes['workflow_attempt']=='1' and outcomes['outcomes']=={'PREPARE_OUTCOME':'success','RUNTIME_OUTCOME':'success','NATIVE_OUTCOME':'failure'})
    check('recorder gives no acceptance or publication',outcomes['canonical_acceptance_claimed'] is False and outcomes['publisher_executed'] is False and outcomes['native_processes_launched_by_this_recorder']==0)
    findings=[
      'Only original index0 MirroredNext meets all three original native stages and both complete imported endpoint audits.',
      'The aggregate and provider conclusion remain FAILED at EightOne. Its failed compile and both unstarted targets are excluded.',
      'All45 original exported text paths were independently read from immutable Git custody and matched by size, SHA256 and Git blob identity.',
      'The2995536-byte object received an independent saved-Git base64 readback and byte-level hash verification. No object was executed.',
      'Source30715 and audit4331 match the reviewed source, current installed control and original preparation/execution copies.',
      'The complete32-argument and29-argument intended types are retained. The first audit literally expands all four MirroredInletFourRows arms.',
      'The original compile and audit outputs name exactly both endpoints and only propext, Classical.choice and Quot.sound.',
      'Original compile creates the one object. Replay and audit consume the same original object SHA256 and preserve it unchanged.',
      'All three stage receipts bind exact commands, source, audit, dependency snapshot, log, object, cwd, LEAN_PATH and one thread.',
      'Memory8GiB and CPU/wall1200s remain the recorded limits; this review makes no resource or performance modification.',
      'autoImplicit false is source-local and audit-local. The actual argv contains warningAsError and j1, with no autoImplicit argv switch.',
      'The actual prepared47048-byte UTF8 control and the runtime ASCII-escaped control have identical JSON values and independently checked serializations.',
      'All87 prepared member pins bind to actual exported text, exact reviewed payload bodies, or the seven original accepted-copy identities.',
      'The complete original Foundation/QNine/Inlet context remains copied with zero old compilation and replay.',
      'For target0, QNine is the direct semantic import and Foundation its transitive import. Inlet remains original batch restoration/context only.',
      'Old object/trace pins come from the actual original copy receipt and reviewed accepted descriptors. This review does not fetch or rebuild old binaries.',
      'Runtime is bound through actual hydration evidence and the exact installed helper that checks compiler/checker hashes before and after the target.',
      'Current104+11 delta and original214+28 full source authorities remain separate. Prior controller2559+23 checks are not added to this count.',
      'The entire successful module result is preserved verbatim inside the failed aggregate and last progress, with its original result hash.',
      'The successful target trace and excluded target objects have explicit ABSENT statuses; no bytes are inferred.',
      'Root decoder812/frame264 and saved whole-log custody are retained. This review uses saved Git members and performs no provider log/ZIP acquisition.',
      'This is an independent prefix-admission proposal. Root must issue its separate final acceptance and any registry/ref update.'
    ]
    evidence={p:{**pin(x['raw']),'commit':CUSTODY,'repository_path':PREFIX+'/actual/'+p} for p,x in R.items()}
    obj={**OBJECT_PIN,'commit':CUSTODY,'repository_path':PREFIX+'/actual/'+binary_path,'independent_binary_readback':'EXACT_SAVED_GIT_BASE64_DECODE_HASH_ONLY','trace_status':'EXPLICIT_ABSENT'}
    proposal={'module':MODULE,'original_index':0,'original_candidate':CANDIDATE,'original_run':51965751021,'original_job':160668996244,'original_attempt':1,'source':{**SOURCE_PIN,'path':RUN+'work/'+MODULE.replace('.','/')+'.lean'},'audit':{**AUDIT_PIN,'path':MOD+'ImportedAudit.lean'},'object':obj,'result':{**pin(tx(R,MOD+'result.json')),'path':MOD+'result.json'},'original_result':result,'control':CONTROL_PIN,'module_control':{**pin(tx(R,MOD+'evidence/control.json')),'path':MOD+'evidence/control.json'},'dependency_snapshot':{**pin(tx(R,MOD+'evidence/dependency-reuse.json')),'path':MOD+'evidence/dependency-reuse.json'},'original_dependencies':C['dependencies'],'accepted_prior_targets':[],'full_endpoint_count':2,'full_endpoint_table':fulltypes,'original_stage_table':stages,'standard_axioms':result['axioms'],'semantic_old_modules':[FOUNDATION,QNINE],'original_restoration_only_modules':[INLET],'all_original_old_modules':OLD,'root_final_admission_required':True}
    return {'schema':'p196-independent-physical4-r2-original-prefix1-review-v1','status':'PASS_ORIGINAL_PREFIX1_COMPILE_SAME_OBJECT_REPLAY_FULL2_TYPE_AXIOM_AUDIT_ROOT_ADMISSION_PENDING','reviewer':'/root/verification_route','delegated_by':'/root','scope':{'successful_modules':1,'full_endpoints':2,'original_successful_native_stages':3,'original_old_modules':3,'original_old_native_processes':0,'excluded_failed_modules':1,'excluded_unstarted_modules':2,'new_native_processes':0},'check_count':len(checks),'checks':checks,'failure_count':0,'finding_count':len(findings),'findings':findings,'proposal':proposal,'custody':{'commit':CUSTODY,'tree_from_root_locator':original['custody_tree'],'prefix':PREFIX,'manifest':MANIFEST_PIN,'original_log':m['original_log'],'decoder':m['decoder'],'whole_log_read_by_this_review':False,'log_acquisitions_by_this_review':0,'archive_acquisitions_by_this_review':0,'original_root_acquisition_counters':{'log':1,'archive':0},'exact_exported_members':46,'absent_exported_members':31,'manifest_members':m['members']},'all_original_text_files':evidence,'original_aggregate_result':aggregate,'last_original_progress':progress,'excluded_failed_result':fr,'excluded_failed_compile':fc,'old_original_contexts':contexts,'actual_old_copy_receipt':copies,'actual_context_validation':ctx,'actual_source_validation':srcval,'prepared_member_binding':member_evidence,'actual_runtime_receipt':runtime,'current_source_review':REVIEW_PIN,'existing_controller_review':PRIOR_PIN,'reviewed_proposal':PROPOSAL_PIN,'installed_critical_file_readbacks':{p:{'pin':x['pin'],'path':x['repository_path'],'ref':x['ref']} for p,x in I.items()},'reproduction_inputs':{'original_inputs':pin(original_raw),'candidate_inputs':pin(installed_raw),'proposal':pin(proposal_raw),'prior_controller_review':pin(prior_raw),'new_object':OBJECT_PIN},'executed_program':pin(pathlib.Path(__file__).read_bytes()),'execution':{'data_only_python':True,'native_processes':0,'controller_imports':0,'object_execution':0,'old_dependency_rebuilds':0,'provider_original_requests':0,'network_requests_by_program':0,'ref_mutations':0},'final_authority':{'owner':'/root','root_final_admission':'PENDING_SEPARATE_ROOT_REVIEW_AND_RECORD','registry_increment_applied':False}}

if __name__=='__main__':
    if len(sys.argv)!=7:raise SystemExit('usage: verify_prefix.py proposal.json original_inputs.json candidate_inputs.json MirroredNext.olean prior_controller_review.json output.json')
    output=pathlib.Path(sys.argv[6])
    try:report=verify(*sys.argv[1:6])
    except Exception as error:
        failure={'status':'REVIEW_PROGRAM_FAILED_NO_VERDICT','error':repr(error),'checks':checks,'program':pin(pathlib.Path(__file__).read_bytes())}
        output.with_name('LAST_REVIEW_FAILURE.json').write_text(json.dumps(failure,ensure_ascii=False,indent=2)+'\n')
        raise
    raw=json.dumps(report,ensure_ascii=False,indent=2)+'\n';output.write_text(raw)
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':report['finding_count'],'report':pin(raw)},indent=2))
