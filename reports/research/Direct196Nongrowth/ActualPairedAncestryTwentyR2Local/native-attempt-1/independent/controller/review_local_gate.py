#!/usr/bin/env python3
"""Independent Actual20 R2 local gate review. Data/AST only; never runs proof tools."""
from __future__ import annotations
import argparse, ast, contextlib, copy, hashlib, io, json, pathlib, sys
sys.dont_write_bytecode = True
BASE = pathlib.Path('/workspace/scratch/ab208c869d0b')
HERE = BASE / 'research_cache/actual20_r2_independent_review'
ROOT = BASE / 'research_cache/actual20_r2_local'
BUILD = ROOT / 'build_v1'
ORIGINAL = BASE / 'original_artifacts/actual20_r1_original_full'
SCOPE = {'new_modules':20,'full_endpoints':22,'new_native_stages':60,'old_modules':57,'old_selected_files':119,'old_native_stages':0,'project_closure':77}
LIMITS = {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'jobs':1}
KEYS = ('bytes','sha256','git_blob')
SOURCE_OWNER = 'bf1a113a98a4e93885b6c805819b7da0e41bd261'
SOURCE_BLOB = '577de10fea384c26646ba58b6433158425bfa1cb'
REVIEW_BLOB = '192f31c5ed9177fe6d4f2ed96efdebcfc243130f'
TRANSFER_BLOB = '051ff79aa1be7fdd4c6f3abc3f9358d44087cba0'
PRIOR_REVIEW_BLOB = '10d11c0bd43bbea27d1ce9922f01f8f5aa49b0dd'

def pin(raw):
    if isinstance(raw,str): raw=raw.encode('utf-8')
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def dump(value): return (json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode()
def core(value): return {k:value[k] for k in KEYS}
def spans(text): return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def literal(text,name):
    for n in ast.parse(text).body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets): return ast.literal_eval(n.value)
    raise ValueError('Missing literal '+name)
def ordered(values): return {k:values[k] for k in sorted(values,key=lambda n:tuple(pathlib.PurePosixPath(n).parts))}

def capture():
    """Read current and previously held local bytes; no network, copying or execution."""
    bodies={}; sets={}; counters={'binary_files_hashed':0,'runtime_executables_hashed':0,'native_processes':0}
    def read(path,include=True):
        if not path.is_file() or path.is_symlink(): raise ValueError('Expected regular local input '+str(path))
        raw=path.read_bytes(); p=pin(raw)
        if include:
            text=raw.decode('utf-8'); bodies[p['git_blob']]=text
        else: counters['binary_files_hashed']+=1
        return p
    def directory(label,path,names=None):
        if names is None: names=sorted(q.relative_to(path).as_posix() for q in path.rglob('*') if q.is_file())
        sets[label]={n:read(path/n,pathlib.PurePosixPath(n).suffix not in {'.olean','.trace'}) for n in sorted(names)}
    oldmanifest=json.loads((ORIGINAL/'packet/payload_manifest.json').read_bytes())
    directory('original_payload',ORIGINAL/'packet',set(oldmanifest['files'])|{'payload_manifest.json'})
    directory('current_payload',BUILD/'payload')
    directory('prepared_packet',BUILD/'packet')
    directory('history',BUILD/'history')
    extras={
      'transfer':HERE/'TRANSFER.json','prior_review':HERE/'PRIOR_CONTROLLER_REVIEW.json',
      'source_packet':ROOT/'WIDTH_SOURCE_PACKET.json','source_review':ROOT/'INDEPENDENT_WIDTH_REVIEW.json',
      'builder':ROOT/'build_local_gate.py','source_checker':ROOT/'independent_width_review.py',
      'source_reviewer_history':ROOT/'REVIEWER_HARNESS_HISTORY.json',
      'delta':BUILD/'CONTROLLER_DELTA.json','handoff':BUILD/'ROOT_NATIVE_HANDOFF.json',
      'preparation_report':BUILD/'LOCAL_PREPARATION_REPORT.json','preparation_receipt':BUILD/'PREPARATION_RECEIPT.json',
      'current_control':BUILD/'PREPARED_CONTROL.json','original_control':ORIGINAL/'packet/control.json',
      'old_model':BASE/'research_cache/actual20_r1_controller/build_v1/PREPARED_CONTROL.json',
      'old_validation':ORIGINAL/'packet/evidence/FROZEN_INPUT_VALIDATION.json',
      'old_copy_receipt':ORIGINAL/'packet/evidence/OLD57_COPY_RECEIPT.json',
      'preflight_result':BUILD/'preflight/result.json',
      'restoration':BASE/'runtime_recovery/RUNTIME36_RESTORATION.json',
      'runtime_receipt':ORIGINAL/'runtime-provenance/export_receipt.json',
      'runtime_manifest':ORIGINAL/'runtime-provenance/runtime_manifest.json',
      'original_inventory':ORIGINAL/'ORIGINAL_FILE_INVENTORY.json',
      'original_result':ORIGINAL/'run/result.json',
      'original_module_result':ORIGINAL/'run/modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/result.json',
      'original_compile_receipt':ORIGINAL/'run/modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/evidence/compile.json',
      'original_compile_log':ORIGINAL/'run/modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/evidence/compile.log',
    }
    sets['extras']={k:read(v) for k,v in extras.items()}
    rt=BASE/'runtime_recovery/runtime36'
    executable={k:read(rt/name,False) for k,name in [('compiler','lean4/bin/lean'),('checker','checker/.lake/build/bin/lean4checker')]}
    counters['runtime_executables_hashed']=2
    current=json.loads((BUILD/'PREPARED_CONTROL.json').read_bytes())
    absent={m:not (BUILD/'packet/work'/pathlib.Path(*m.split('.'))).with_suffix('.olean').exists() for m in current['new_order']}
    return {'schema':'p196-independent-actual20-r2-local-review-input-v1','body_pool':bodies,'sets':sets,
      'runtime_executable_readbacks':executable,'new_objects_absent':absent,
      'root_execution_output_absent':not (BUILD/'native-attempt-1').exists(),
      'capture':{'source':'Already preserved original ZIP extraction and frozen local R2 files; no new acquisition.',
        'binary_observation':'All .olean/.trace files in the three enumerated sets were actually hashed. Their bodies are deliberately omitted from this text reproduction.',
        'counters':counters,'provider_original_requests':0,'runtime_binary_executions':0,'native_processes':0}}

def review(data):
    checks=[]; rejects=[]
    def check(name,ok,evidence=None):
        item={'name':name,'passed':bool(ok)}
        if evidence is not None:item['evidence']=evidence
        checks.append(item)
        if not ok:raise ValueError(name)
    def raw(group,name):return data['body_pool'][data['sets'][group][name]['git_blob']]
    def extra(name):return raw('extras',name)
    def obj(name):return json.loads(extra(name))
    def expect_reject(name,call):
        try:call()
        except (ValueError,SystemExit) as e:
            code=e.code if isinstance(e,SystemExit) else None
            rejects.append({'name':name,'rejected':True,'exception':type(e).__name__,'exit_code':code});return
        raise ValueError('Expected rejection '+name)
    check('Input schema',data['schema']=='p196-independent-actual20-r2-local-review-input-v1')
    history=data.get('reviewer_harness_history',{'schema':'p196-reviewer-harness-history-packet-v1','history':{'attempts':[]},'programs':{}})
    for name,entry in history['programs'].items():check('Preserved reviewer-only checker attempt '+name,pin(entry['content'])==entry['pin'])
    for blob,text in sorted(data['body_pool'].items()):check('Complete text body '+blob,pin(text)['git_blob']==blob)
    for group,entries in data['sets'].items():
        for name,p in sorted(entries.items()):
            if p['git_blob'] in data['body_pool']:check('Captured text pin '+group+'/'+name,pin(data['body_pool'][p['git_blob']])==p)
    transfer=obj('transfer'); prior=obj('prior_review'); source=obj('source_packet'); sr=obj('source_review');delta=obj('delta');hand=obj('handoff')
    check('Genuine transfer identity',pin(extra('transfer'))['git_blob']==TRANSFER_BLOB)
    check('Previously genuine independent R1 controller authority',pin(extra('prior_review'))['git_blob']==PRIOR_REVIEW_BLOB and prior['check_count']==1560 and prior['status']=='PASS_INACTIVE_CONTROLLER_DATA_REVIEW_NATIVE_PENDING')
    check('Genuine R2 source and source review authority',pin(extra('source_packet'))['git_blob']==SOURCE_BLOB and pin(extra('source_review'))['git_blob']==REVIEW_BLOB and sr['check_count']==72 and sr['finding_count']==8)
    check('R2 scope agrees at every authority',transfer['scope']=={'new_modules':20,'full_endpoints':22,'new_stages_maximum':60,'accepted_old_modules':57,'accepted_old_selected_files':119,'old_native_stages':0,'closure':77} and hand['scope']==prior['scope']==SCOPE)
    old=json.loads(raw('original_payload','payload_manifest.json'));new=json.loads(raw('current_payload','payload_manifest.json'))
    oldcontrol=obj('original_control');control=obj('current_control')
    oldpins=data['sets']['original_payload'];newpins=data['sets']['current_payload'];staged=data['sets']['prepared_packet']
    check('Original whole prepared control matches independent prior review',pin(extra('original_control'))==prior['prepared_control'] and extra('old_model')==extra('original_control'))
    check('Both strict payloads have exactly197 files',len(oldpins)==len(newpins)==197 and len(old['files'])==len(new['files'])==196)
    check('Payload membership unchanged',set(oldpins)==set(newpins)==set(new['files'])|{'payload_manifest.json'})
    for name,p in sorted(old['files'].items()):check('Original manifest and observed bytes '+name,core(p)==oldpins[name])
    for name,p in sorted(new['files'].items()):check('Current manifest and observed bytes '+name,core(p)==newpins[name])
    changed=[n for n in old['files'] if core(old['files'][n])!=core(new['files'][n])]
    changed_sources=[x['file'] for x in source['changes']]
    expected_changes={'actual_paired_gate.py','frozen_input_binding.py','provenance/BUNDLE_ORIGIN.json','provenance/NEW20_FULL22_PLAN.json',*changed_sources}
    check('Only six existing payload members change',len(changed)==6 and set(changed)==expected_changes,changed)
    check('All manifest metadata outside member pins unchanged',{k:v for k,v in old.items() if k!='files'}=={k:v for k,v in new.items() if k!='files'})
    priorleaf=prior['payload']['leaves_pins']
    if isinstance(priorleaf,list):priorleaf={x['path']:{k:x[k] for k in KEYS} for x in priorleaf}
    check('All197 original leaves bound by prior independent review',set(priorleaf)==set(oldpins))
    for name,p in sorted(oldpins.items()):check('Prior reviewed leaf '+name,core(priorleaf[name])==p)
    for name,p in sorted(data['sets']['history'].items()):check('Original history retained '+name,name in oldpins and oldpins[name]==p if name!='control.json' else p==pin(extra('original_control')))
    recipes=delta['exact_recipes'];check('Exactly three binding literals and five explicit local driver recipes',len(recipes)==8 and sum(x['file']=='frozen_input_binding.py' for x in recipes)==3 and sum(x['file']=='actual_paired_gate.py' for x in recipes)==5)
    reconstructed={n:raw('original_payload',n) for n in ['actual_paired_gate.py','frozen_input_binding.py']}
    for i,r in enumerate(recipes):
        text=reconstructed[r['file']];check('Recipe exact old occurrences '+str(i),text.count(r['before'])==r['count'])
        out=text.replace(r['before'],r['after']);check('Recipe exact reversible inverse '+str(i),out.replace(r['after'],r['before'])==text);reconstructed[r['file']]=out
    for name,text in reconstructed.items():check('Whole exact reconstructed controller '+name,text==raw('current_payload',name))
    bindold=raw('original_payload','frozen_input_binding.py');bindnew=raw('current_payload','frozen_input_binding.py')
    check('Every binding function and class body unchanged',spans(bindold)==spans(bindnew))
    bn={n.targets[0].id:ast.dump(n,include_attributes=False) for n in ast.parse(bindnew).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
    bo={n.targets[0].id:ast.dump(n,include_attributes=False) for n in ast.parse(bindold).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
    check('Only three top-level binding assignments change',{k for k in bo if bo[k]!=bn[k]}=={'PLAN_PIN','CURRENT_SOURCE_BINDINGS','BRANCH'} and set(bo)==set(bn))
    preserved=[]
    for name in sorted(n for n in oldpins if n.endswith('.py')):
        a=raw('original_payload',name);b=raw('current_payload',name);ast.parse(a);ast.parse(b)
        check('Python AST parses '+name,True)
        if name not in {'actual_paired_gate.py','frozen_input_binding.py'}:check('Whole inherited Python bytes '+name,a==b)
        sa,sb=spans(a),spans(b)
        for n in sa:
            if name=='actual_paired_gate.py' and n=='main':continue
            check('Inherited function/class exact '+name+':'+n,sa[n]==sb[n]);preserved.append({'file':name,'name':n,'pin':pin(sa[n])})
    driver=raw('current_payload','actual_paired_gate.py');driverold=raw('original_payload','actual_paired_gate.py')
    def native(s):return s[s.index('            records.append(h.run_stage("compile",'):s.index('            axioms = h.parse_axioms')]
    check('Whole native three-stage invocation block exact',native(driver)==native(driverold) and pin(native(driver))=={'bytes':686,'sha256':'dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5','git_blob':'d710b30e5b33686c0fdab07a1006b7f6aaa08aca'})
    helper=raw('current_payload','successor_gate.py');hs=spans(helper)
    check('Unchanged run_stage2118 and resource-limit function',pin(hs['run_stage']+'\n')['bytes']==2118 and hs['run_stage']==spans(raw('original_payload','successor_gate.py'))['run_stage'] and hs['limits']==spans(raw('original_payload','successor_gate.py'))['limits'])
    check('No environment-based fake hosted identity remains in current driver','GITHUB_ACTIONS' not in driver and 'GITHUB_REF_NAME' not in driver and 'GITHUB_SHA' not in driver and 'GITHUB_RUN_ID' not in driver)
    check('Four honest local result identities',driver.count('"source_commit": None, "execution_environment": "ROOT_OWNED_LOCAL", "local_attempt": output.name,')==4 and driver.count('"workflow_run": None,')==4)
    check('Preparation branch returns before any proof/runtime invocation',driver.index('if args.prepare_only:')<driver.index('h.require(args.execute_local')<driver.index('h.validate_runtime(args, control)')<driver.index('records.append(h.run_stage("compile",'))
    check('Explicit local runtime path, no version subprocess',str(BASE/'runtime_recovery/runtime36') in driver and 'lean4/bin/lean' in driver and '--version' not in driver)
    check('Fresh output and no target object guards retained','not output.exists() and not any(p.is_symlink()' in driver and 'New target object must be absent' in driver and 'New object already present before native execution' in driver)
    check('Complete failure prefix preservation and separate Root admission','Only separately completed three-stage module results form the completed prefix; Root admission remains separate' in driver and '"uncompleted_modules": MODULES[len(accepted):]' in driver and '"completed_records": records' in driver and 'exact stage receipt and raw log retained' in hs['run_stage'])
    check('Only new20 loop reaches native block',driver.count('for index, row in enumerate(rows):')==1 and 'Exactly sixty new native proof stages required' in driver and 'Exactly three stages for this target required' in driver)
    # Test only the isolated argument parser, never the executable gate/main.
    main=next(n for n in ast.parse(driver).body if isinstance(n,ast.FunctionDef) and n.name=='main')
    pars=[]
    for n in main.body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='args' for t in n.targets):break
        pars.append(n)
    pars.append(ast.parse('parsed = parser.parse_args(argv)').body[0]);module=ast.fix_missing_locations(ast.Module(body=pars,type_ignores=[]))
    def parse(argv):
        ns={'argparse':argparse,'Path':pathlib.Path,'__doc__':'Independent parser-only test','argv':argv}
        with contextlib.redirect_stderr(io.StringIO()):exec(compile(module,'<parser-only>','exec'),ns)
        return ns['parsed']
    args=['--packet','/unused','--expected-control','0'*64,'--output','/unused-output']
    expect_reject('Local execution omitted without prepare-only',lambda:parse(args))
    expect_reject('Both local execution and prepare-only rejected',lambda:parse(args+['--execute-local','--prepare-only']))
    expect_reject('Unknown hosted execution flag rejected',lambda:parse(args+['--hosted-execution']))
    check('Explicit prepare-only parser path is non-execution',parse(args+['--prepare-only']).prepare_only is True and parse(args+['--prepare-only']).execute_local is False)
    check('Explicit execute-local parser path distinct',parse(args+['--execute-local']).execute_local is True and parse(args+['--execute-local']).prepare_only is False)
    check('Standard unambiguous execution abbreviation is explicit',parse(args+['--execute']).execute_local is True)
    oldplan=json.loads(raw('original_payload','provenance/NEW20_FULL22_PLAN.json'));newplan=json.loads(raw('current_payload','provenance/NEW20_FULL22_PLAN.json'))
    oldorigin=json.loads(raw('original_payload','provenance/BUNDLE_ORIGIN.json'));neworigin=json.loads(raw('current_payload','provenance/BUNDLE_ORIGIN.json'))
    mapping=copy.deepcopy(oldplan['source_revision']['source_bindings']);rp=copy.deepcopy(oldplan);ro=copy.deepcopy(oldorigin)
    source_table=[]
    check('Exactly two width source modules and six proof spans',len(source['changes'])==2 and sum(len(c['patches']) for c in source['changes'])==6 and len(source['current_sources'])==2)
    check('Complete source review contains no native or source edit claim',sr['native_processes']==sr['provider_original_requests']==sr['source_edits_by_reviewer']==0)
    for c in source['changes']:
        name=c['file'];stem=name.split('/')[1];mod='P196.Direct196Nongrowth.'+stem
        before=raw('original_payload',name);after=raw('current_payload',name)
        check('Repaired source exact old and current '+stem,pin(before)==c['old'] and pin(after)==c['current'] and after==source['current_sources'][name]['content'])
        rebuilt=before
        for i,p in enumerate(c['patches']):
            check('Exact source proof-span occurrence '+stem+':'+str(i),rebuilt.count(p['before'])==p['count']==1)
            rebuilt=rebuilt.replace(p['before'],p['after'])
        check('Whole source forward reconstruction '+stem,rebuilt==after)
        inv=after
        for p in reversed(c['patches']):inv=inv.replace(p['after'],p['before'])
        check('Whole source inverse '+stem,inv==before)
        current={**c['current'],'ref':SOURCE_OWNER,'path':'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/'+stem+'.lean.txt'}
        mapping[mod]['prior_r1_current']=copy.deepcopy(mapping[mod]['current']);mapping[mod]['current']=current
        for row in rp['modules']:
            if row['module']==mod:row['source']=current;row['selected_source_authority']={'ref':current['ref'],'path':current['path']}
        ro['files'][name]=c['current']
        source_table.append({'module':mod,'previous':c['old'],'current':c['current'],'authority':current,'proof_spans':3})
    rev={'schema':'p196-actual20-r2-width-source-authority-v1','owner':SOURCE_OWNER,'source_packet':pin(extra('source_packet')),'source_packet_text':extra('source_packet'),'independent_review':pin(extra('source_review')),'independent_review_text':extra('source_review'),'previous_r1_plan':pin(raw('original_payload','provenance/NEW20_FULL22_PLAN.json')),'original_failure':source['previous_original'],'original_archive':source['original_archive'],'changes':source['changes'],'location_policy':'Two current R2 source files bind genuine bf1a113a source-repair-r2 paths. Original and R1 locations remain literal history; other18 current source owners are unchanged.','native_processes':0}
    rp['source_revision']['r2_width_repair']=rev;rp['source_revision']['source_bindings']=mapping
    ro['source_revision']['source_bindings']=mapping;ro['source_revision']['r2_width_repair']={k:v for k,v in rev.items() if k not in ['source_packet_text','independent_review_text']}
    planpin=pin(dump(rp));ro['new_plan']=planpin;ro['files']['NEW20_FULL22_PLAN.json']=planpin
    check('Complete independently reconstructed current plan bytes',dump(rp).decode()==raw('current_payload','provenance/NEW20_FULL22_PLAN.json'))
    check('Complete independently reconstructed current origin bytes',dump(ro).decode()==raw('current_payload','provenance/BUNDLE_ORIGIN.json'))
    check('Driver binding current plan and exact source map',literal(bindnew,'PLAN_PIN')==planpin and literal(bindnew,'CURRENT_SOURCE_BINDINGS')==mapping and literal(bindnew,'BRANCH')=='LOCAL_ROOT_ONLY_ACTUAL20_R2')
    rows=copy.deepcopy(oldcontrol['modules']);available=set(oldcontrol['old_order']);all_endpoints=[]
    for i,row in enumerate(rows):
        stem=row['module'].split('.')[-1];prefix='targets/'+stem+'/'
        oldrow=oldcontrol['modules'][i]
        check('All audit bytes unchanged '+stem,raw('current_payload',prefix+'ImportedAudit.lean.txt')==raw('original_payload',prefix+'ImportedAudit.lean.txt'))
        check('All endpoint metadata bytes unchanged '+stem,raw('current_payload',prefix+'ENDPOINTS.json')==raw('original_payload',prefix+'ENDPOINTS.json'))
        if prefix+'source.lean.txt' in changed_sources:
            cur=mapping[row['module']]['current'];row['source_sha256']=cur['sha256'];row['source_bytes']=cur['bytes'];row['source_git_blob']=cur['git_blob'];row['source_origin']={k:cur[k] for k in ['ref','path']};row['canonical_source']=cur
        else:
            check('Other18 complete source and current owner unchanged '+stem,raw('current_payload',prefix+'source.lean.txt')==raw('original_payload',prefix+'source.lean.txt') and newplan['modules'][i]['source']==oldplan['modules'][i]['source'] and newplan['modules'][i]['selected_source_authority']==oldplan['modules'][i]['selected_source_authority'])
        check('Whole prepared target row exact '+stem,row==control['modules'][i])
        check('Complete full endpoint contract retained '+stem,row['type_examples']==oldrow['type_examples'] and row['endpoints']==oldrow['endpoints'] and row['full_endpoint_count']==len(row['type_examples'])==len(row['endpoints']))
        check('Exact ordered imports available '+stem,all(m in available for m in row['imports']))
        available.add(row['module']);all_endpoints+=row['endpoints']
        audit=raw('current_payload',prefix+'ImportedAudit.lean.txt')
        check('Audit raw pin equals prepared contract '+stem,pin(audit)=={'bytes':row['audit_bytes'],'sha256':row['audit_sha256'],'git_blob':row['audit_git_blob']})
    check('Whole20/full22/closure77 retained',len(rows)==20 and len(all_endpoints)==len(set(all_endpoints))==22 and len(available)==77 and control['scope']==SCOPE)
    check('57 old descriptor contexts remain exact',control['dependencies']==oldcontrol['dependencies'] and control['old_order']==oldcontrol['old_order'] and control['accepted_inputs']==oldcontrol['accepted_inputs'])
    selected={}
    oldinputs=json.loads(raw('current_payload','provenance/ACCEPTED_OLD57_INPUTS.json'))
    for mod in oldinputs['old_order']:
        r=oldinputs['modules'][mod]
        for k,suffix in [('source','.lean'),('object','.olean')]:selected['work/'+mod.replace('.','/')+suffix]=core(r[k])
        if r['selected_trace'] is not None:selected['work/'+mod.replace('.','/')+'.trace']=core(r['selected_trace'])
    check('Exact old57 source/object and five selected traces',len(selected)==119 and sum(x.endswith('.trace') for x in selected)==5)
    for name,p in sorted(selected.items()):check('Actual captured old bytes original/payload/prepared '+name,oldpins[name]==newpins[name]==staged[name]==p)
    check('Original old receipt bytes unchanged',extra('old_copy_receipt')==raw('prepared_packet','evidence/OLD57_COPY_RECEIPT.json'))
    copyreceipt=json.loads(extra('old_copy_receipt'))
    check('Old receipt actual observed file pins match',copyreceipt['files']==ordered(selected) and copyreceipt['old_compilations']==copyreceipt['old_replays']==copyreceipt['old_audits']==0)
    validation=json.loads(extra('old_validation'));validation['plan']=planpin
    check('Whole data validation receipt derived by plan-only pin change',dump(validation).decode()==raw('prepared_packet','evidence/FROZEN_INPUT_VALIDATION.json'))
    generated={'evidence/FROZEN_INPUT_VALIDATION.json':dump(validation),'evidence/OLD57_COPY_RECEIPT.json':extra('old_copy_receipt').encode(),'payload_manifest.json':raw('current_payload','payload_manifest.json').encode()}
    fmap={name:core(p) for name,p in new['files'].items()}
    for name,body in generated.items():fmap[name]=pin(body)
    for row in rows:fmap[row['source_path']]={'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}
    rebuilt=copy.deepcopy(oldcontrol);rebuilt['branch']='LOCAL_ROOT_ONLY_ACTUAL20_R2';rebuilt['source_plan']=planpin;rebuilt['payload_manifest']=pin(raw('current_payload','payload_manifest.json'));rebuilt['files']=ordered(fmap);rebuilt['modules']=rows
    check('Whole1600721 prepared-control byte reproduction',dump(rebuilt).decode()==extra('current_control') and pin(extra('current_control'))=={'bytes':1600721,'sha256':'766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa','git_blob':'3bcb1b1d25e13332334c13fc5d7bd22271fb4109'})
    check('Every prepared member complete with no extras',set(staged)==set(fmap)|{'control.json'} and len(staged)==220)
    for name,p in sorted(fmap.items()):check('Actual prepared member pin '+name,staged[name]==p)
    check('Actual installed control exact',staged['control.json']==pin(extra('current_control')))
    check('No new compiled objects at preparation',all(data['new_objects_absent'].values()) and set(data['new_objects_absent'])==set(control['new_order']) and data['root_execution_output_absent'])
    check('Unchanged runtime/control limits',control['runtime']==oldcontrol['runtime'] and control['toolchain']==oldcontrol['toolchain'] and control['checker_commit']==oldcontrol['checker_commit'] and control['limits']==LIMITS and control['dependency_compilations']==control['dependency_replays']==control['dependency_audits']==0)
    receipt=obj('runtime_receipt');rmanifest=obj('runtime_manifest');rest=obj('restoration')
    check('Original exact accepted runtime receipt and manifest',pin(extra('runtime_receipt'))['sha256']==control['runtime']['export_receipt_sha256'] and pin(extra('runtime_manifest'))['sha256']==control['runtime']['manifest_sha256'] and receipt['status']=='PASS_TOOL_EXPORT' and receipt['toolchain']==rmanifest['toolchain']==control['toolchain'] and receipt['checker_commit']==rmanifest['checker_commit']==control['checker_commit'])
    for key,name in [('lean_sha256','compiler'),('checker_sha256','checker')]:check('Actual runtime binary readback without execution '+name,data['runtime_executable_readbacks'][name]['sha256']==receipt[key]==rmanifest[key]==control['runtime'][key]==rest[key])
    check('Runtime restoration documented no native executions',rest['entry_count']==rest['validated_entries']==5116 and rest['runtime_binary_executions']==rest['proof_calls']==0 and rest['status']=='ALL_PACKAGED_RUNTIME_FILES_VALIDATED_NO_BINARY_EXECUTION')
    check('Handoff exact execution command and honest identity',hand['command']==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3',str(BUILD/'packet/actual_paired_gate.py'),'--packet',str(BUILD/'packet'),'--expected-control',pin(extra('current_control'))['sha256'],'--output',str(BUILD/'native-attempt-1'),'--execute-local'] and hand['source_commit'] is None and hand['workflow_run'] is None and hand['execution_owner']=='Root' and hand['native_processes']==hand['candidate_ref_actions']==hand['provider_original_requests']==0)
    check('Handoff complete pins',hand['control']==pin(extra('current_control')) and hand['manifest']==pin(raw('current_payload','payload_manifest.json')) and hand['source_packet']==pin(extra('source_packet')) and hand['source_review']==pin(extra('source_review')) and hand['original_runtime_receipt']==pin(extra('runtime_receipt')) and hand['restored_runtime']==rest)
    pre=obj('preflight_result');prep=obj('preparation_report');pr=obj('preparation_receipt')
    check('Actual prepare-only evidence no acceptance/native',pre['status']=='PREPARED_ONLY' and pre['modules']==control['new_order'] and pre['endpoints']==all_endpoints and pre['native_processes']==pre['old_native_stages']==0 and pre['accepted_modules']==[] and pre['new_acceptance'] is False)
    check('Author276 actual data evidence all passing',prep['check_count']==len(prep['checks'])==276 and all(c['passed'] for c in prep['checks']) and prep['native_processes']==prep['provider_original_requests']==0 and prep['old_selected_files_actually_hashed_and_copied']==119 and prep['new_acceptance'] is False)
    check('Preparation receipt pins and exact scope',pr['control']==hand['control'] and pr['payload_manifest']==hand['manifest'] and pr['scope']==SCOPE and pr['native_processes']==0 and pr['new_acceptance'] is False)
    fail=obj('original_result');frec=obj('original_compile_receipt');flog=extra('original_compile_log');fm=obj('original_module_result')
    check('Prior failure actually retained and no accepted prefix',fail['status']=='FAILED' and fail['accepted_modules']==[] and fail['native_processes']==1 and fail['old_native_stages']==0 and fail['source_commit']=='8be9eb410e99317cf99dbf661dfadf810d31d326' and fail['workflow_run']=='51995134601')
    check('Original exact compile receipt/log/source/audit context',frec['stage']=='compile' and frec['exit_code']==1 and frec['log_sha256']==pin(flog)['sha256'] and frec['source_sha256']==oldcontrol['modules'][0]['source_sha256'] and frec['audit_source_sha256']==oldcontrol['modules'][0]['audit_sha256'] and fm['completed_records']==[])
    check('Failure receipt and whole raw-log pin match source-repair history',frec==source['failure_receipt'] and {k:pin(flog)[k] for k in ['bytes','sha256']}==source['failure_log'])
    check('Original observed only first three width aliases retained',all(':'+str(n)+':' in flog for n in [445,446,447]) and source['observed_failure_spans']==3 and source['preventive_identical_pattern_spans']==3)
    check('Original archive identity preserved, no reacquisition',transfer['original_failure']['archive']['bytes']==102605718 and transfer['original_failure']['archive']['sha256']=='85b708ffbcb9c9e316af8e8098d5174c9a405254ab8d6db9b31f68e40f385ba5' and transfer['original_failure']['original_provider_reacquisitions_by_support']==0 and delta['original_archive']==source['original_archive'])
    # Pin every published transfer artifact that is part of this input snapshot.
    artifact_locations={'build_local_gate.py':('extras','builder'),'INDEPENDENT_WIDTH_REVIEW.json':('extras','source_review'),'independent_width_review.py':('extras','source_checker'),'REVIEWER_HARNESS_HISTORY.json':('extras','source_reviewer_history'),'build_v1/PREPARED_CONTROL.json':('extras','current_control'),'build_v1/CONTROLLER_DELTA.json':('extras','delta'),'build_v1/LOCAL_PREPARATION_REPORT.json':('extras','preparation_report'),'build_v1/ROOT_NATIVE_HANDOFF.json':('extras','handoff'),'build_v1/PREPARATION_RECEIPT.json':('extras','preparation_receipt'),'build_v1/preflight/result.json':('extras','preflight_result')}
    for name in transfer['artifacts']:
        loc=artifact_locations.get(name)
        if name.startswith('build_v1/payload/'):loc=('current_payload',name[len('build_v1/payload/'):])
        check('All genuine transfer artifact bytes '+name,loc is not None and data['sets'][loc[0]][loc[1]]==core(transfer['artifacts'][name]) and transfer['artifacts'][name]['created'] and transfer['artifacts'][name]['readback_exact'])
    findings=[
      'The previous hosted R1 gate remains the separately genuine 1560-check authority. This review independently verifies only the bounded local R2 change and actual frozen staging.',
      'The mutually exclusive mode group requires explicit execution or preparation. Root uses full --execute-local; standard argparse also accepts its unambiguous --execute abbreviation. No-mode and conflicting-mode tests reject before data or proof work; prepare-only remains an early return.',
      'Local results carry ROOT_OWNED_LOCAL, local_attempt, source_commit=null and workflow_run=null. No GITHUB environment values or hosted result identity are fabricated.',
      'The compiler and checker are the exact accepted runtime36 binaries. Both were hashed without execution; receipt, manifest, checker commit and toolchain pins remain unchanged.',
      'All197 payload members and220 prepared members are independently hash-bound. Only six existing payload bodies change, with all prior text and metadata preserved.',
      'The binding adapter changes only PLAN_PIN, CURRENT_SOURCE_BINDINGS and BRANCH. Every binding function body remains byte-identical.',
      'Five driver recipes are exactly reversible. The original686-byte compile/replay/audit invocation block,2118-byte run_stage, resource limits and axiom parser remain unchanged.',
      'The two actual source repairs retain genuine577de source ownership and192f independent72+8 authority. Six exact proof spans invert to the preserved R1 sources.',
      'The other18 complete sources and their owners, all20 full audit files covering22 endpoints, all endpoint metadata and complete type examples remain byte-identical.',
      'All57 accepted source/object pairs and five traces were actually hashed from existing local custody, unchanged across original,payload and prepared locations. No old native work occurred.',
      'The whole1600721-byte prepared control is independently reconstructed from the prior control, current manifests, exact target map and generated receipts; Path component ordering is preserved.',
      'The new scope is exactly20 modules/full22/max60 native stages with old57 native0 and77 project closure. Previous completed or accepted suppliers are not new targets.',
      'Current local data preparation and preflight evidence are explicitly PREPARED_ONLY. This review does not execute either gate main or any compiler/checker.',
      'The previous original first-target compile failure, raw log and receipt remain exact. Its empty accepted prefix and one native call are not relabeled as successful preparation.',
      'All three first-target width errors were observed. The matching second-module three-span repair is preventive and has no invented native failure.',
      'Per-stage raw logs/receipts, exact source/object snapshots and separately completed three-stage prefix records remain inherited. Root alone interprets outcomes and grants admission.',
      'Fresh output and absent-new-object guards remain; the actual handoff output was absent when captured. Root must execute only once into that fresh path.',
      'The untouched hosted workflow template and legacy control original_intake preference are historical data. The local command does not invoke that workflow, request provider artifacts or impersonate a hosted run.',
      'The text reproduction retains exact observed binary pins, not binary bodies. Replaying the review revalidates captured observations; a fresh local capture can rehash available files without native execution.',
      'No provider-original acquisition, ref/candidate mutation, runtime download, binary version probe or proof rerun occurs in this independent checker.'
    ]
    return {'schema':'p196-independent-actual20-r2-local-gate-review-v1','status':'PASS_LOCAL_CONTROLLER_DATA_REVIEW_ROOT_EXECUTION_PENDING','reviewer':'verification_route','author':'support_witness_lean','correction_required':False,'native_acceptance':False,'inputs':{'snapshot':pin(dump(data)),'transfer':pin(extra('transfer')),'prior_controller_review':pin(extra('prior_review')),'source_packet':pin(extra('source_packet')),'source_review':pin(extra('source_review'))},'scope':SCOPE,'source_owner':SOURCE_OWNER,'handoff':pin(extra('handoff')),'prepared_control':pin(extra('current_control')),'payload_manifest':pin(raw('current_payload','payload_manifest.json')),'changed_payload_paths':changed,'source_changes':source_table,'exact_recipes':recipes,'inherited_python_spans':preserved,'native_block':pin(native(driver)),'run_stage':pin(hs['run_stage']+'\n'),'runtime_executable_readbacks':data['runtime_executable_readbacks'],'old_actual_file_readbacks':ordered(selected),'original_failure':{'aggregate':pin(extra('original_result')),'module_result':pin(extra('original_module_result')),'compile_receipt':pin(extra('original_compile_receipt')),'compile_log':pin(flog),'library_archive':source['original_archive'],'accepted_prefix':0,'actual_original_native_calls':1,'new_provider_acquisitions':0},'execution':{'real_python_data_review':True,'gate_main_executed_by_reviewer':False,'compiler_or_checker_executions':0,'new_native':0,'old_native':0,'provider_original_requests':0,'ref_or_candidate_mutations':0,'binary_readback_scope':data['capture']},'reviewer_harness_history':{'packet':pin(dump(history)),'attempts':history['history']['attempts'],'payload_corrections':0},'check_count':len(checks),'checks':checks,'rejection_count':len(rejects),'rejection_results':rejects,'finding_count':len(findings),'findings':findings}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--capture',type=pathlib.Path);ap.add_argument('--input',type=pathlib.Path);ap.add_argument('--output',type=pathlib.Path);a=ap.parse_args()
    if a.capture:
        data=capture();a.capture.parent.mkdir(parents=True,exist_ok=True);a.capture.write_bytes(dump(data));print(json.dumps({'capture':pin(dump(data)),'bodies':len(data['body_pool']),'native':0}))
    else:
        if a.input is None:ap.error('--input or --capture required')
        data=json.loads(a.input.read_bytes())
    if a.output:
        result=review(data);raw=dump(result);a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_bytes(raw);print(json.dumps({'status':result['status'],'checks':result['check_count'],'rejections':result['rejection_count'],'findings':result['finding_count'],'report':pin(raw)}))

if __name__=='__main__':main()
