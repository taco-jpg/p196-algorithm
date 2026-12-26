#!/usr/bin/env python3
"""Independent data-only review of Support's Physical4 R2 delta.
The reviewer authored the preserved baseline, whose independent Support approvals
are separately bound. No preparer/driver main, native process, network, provider
intake or ref action is executed. Original binaries are descriptor-bound from
actual existing custody; this review makes no new binary-body read claim.
"""
import ast, copy, hashlib, json, pathlib, re, sys, types
HERE=pathlib.Path(__file__).resolve().parent
CHECKS=[]; DETAILS={}; FORBIDDEN=[]
sys.dont_write_bytecode=True
def audit_hook(event,args):
    if event.startswith(('subprocess.','socket.')) or event in ('os.system','os.exec','os.posix_spawn','os.fork'):
        FORBIDDEN.append(event)
        raise RuntimeError('External execution/network forbidden: '+event)
sys.addaudithook(audit_hook)
def pin(value):
    b=value.encode('utf-8') if isinstance(value,str) else value
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def shape(value): return {k:value[k] for k in ('bytes','sha256','git_blob')}
def jt(value): return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def ck(name,condition,detail=None):
    row=dict(name=name,passed=condition is True)
    if detail is not None: row['detail']=detail
    CHECKS.append(row)
    if condition is not True: raise AssertionError(name+(': '+str(detail) if detail is not None else ''))
def eq(name,actual,expected): ck(name,actual==expected)
def reject(name,fn):
    try: fn()
    except (ValueError,AssertionError,KeyError) as error: ck(name,True,str(error))
    else: ck(name,False,'Malformed evidence accepted')
def tree(pins):
    root={}
    for path,item in pins.items():
        parts=pathlib.PurePosixPath(path).parts
        ck('safe-path:'+path,bool(parts) and not path.startswith('/') and '..' not in parts and '.' not in parts
           and '\\' not in path and '/'.join(parts)==path)
        node=root
        for part in parts[:-1]: node=node.setdefault(part,{})
        ck('no-tree-collision:'+path,parts[-1] not in node)
        node[parts[-1]]=item['git_blob']
    trees={}
    def visit(node,directory):
        entries=[]
        for name,value in node.items():
            if isinstance(value,dict):
                sha=visit(value,(directory+'/' if directory else '')+name)
                entries.append(dict(name=name,mode='40000',type='tree',sha=sha))
            else:
                path=(directory+'/' if directory else '')+name
                entries.append(dict(name=name,mode='100644',type='blob',sha=value,size=pins[path]['bytes']))
        entries.sort(key=lambda e:(e['name']+('/' if e['type']=='tree' else '')).encode())
        body=b''.join((('40000' if e['type']=='tree' else '100644')+' '+e['name']).encode()+b'\0'+bytes.fromhex(e['sha']) for e in entries)
        sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        trees[directory]=dict(sha=sha,bytes=len(body),entries=entries)
        return sha
    return dict(root=visit(root,''),trees=trees)
def load_data_module(name,raw):
    obj=types.ModuleType('independent_data_'+name.replace('.','_'))
    obj.__file__=str(HERE/'current'/name)
    exec(compile(ast.parse(raw,filename=name),name,'exec'),obj.__dict__)
    return obj
def assignments(raw):
    out={}
    for n in ast.parse(raw).body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
            try: out[n.targets[0].id]=ast.literal_eval(n.value)
            except (ValueError,TypeError): pass
    return out
def public_headers(source):
    lines=source.splitlines(keepends=True);out={}
    for i,line in enumerate(lines):
        m=re.match(r'^(?:theorem|lemma|def)\s+(\w+)',line)
        if m:
            tail=''.join(lines[i:]);out[m.group(1)]=tail[:tail.index(':=')]
    return out
def main():
    proposal_raw=(HERE/'PROPOSAL.json').read_bytes()
    eq('full-independent-transport-pin',pin(proposal_raw),dict(bytes=9011350,sha256='a3d75adf0ae304f3f7384448ef1f64610b41586524db624a1a21fe29e49e4167',git_blob='aec20ee3aac2dc6ead24d70d8c9405e9df5ce46a'))
    history_raw=(HERE/'REVIEW_HARNESS_HISTORY.json').read_bytes()
    eq('reviewer-only-harness-history-pin',pin(history_raw),dict(bytes=941701,sha256='fcc3ea79710a6e6ab4654eebe3a04c446b7ad60b2b9d35ada6a817b8572d71ca',git_blob='2a130ca41fd533c4a1860bb5b6a6e6ccb560d0e1'))
    history=json.loads(history_raw)
    DETAILS['review_harness_history']=dict(pin=pin(history_raw),entries=[dict(id=v['id'],correction=v['correction'],payload_changed=False) for v in history['entries']])
    p=json.loads(proposal_raw);f=p['payload_files'];b={k:v.encode() for k,v in f.items()}
    prior_raw=(HERE/'BASELINE_INDEPENDENT_REVIEW.json').read_bytes()
    review_raw=(HERE/'CURRENT_SOURCE_REVIEW.json').read_bytes()
    custody_raw=(HERE/'ORIGINAL_FAILURE_MANIFEST.json').read_bytes()
    eq('actual-baseline-review-read',pin(prior_raw),dict(bytes=337677,sha256='ae594e5d5893310155af941db6ea807b3610cf7ae3196794ea07cc463f89e340',git_blob='cf125b96273410f6bb605211772b3df0876e2da0'))
    eq('actual-source-review-read',pin(review_raw),dict(bytes=32239,sha256='1dd755cfcdaec601cfd48511bdfecbf0986a206574979dd63e8eb577e7993043',git_blob='c758d24409fbeaa2e6afbc26b502077d4d712782'))
    eq('actual-custody-manifest-read',pin(custody_raw),dict(bytes=12871,sha256='b82338b03605acbff387e9573d4d4ffc31f9d4b245f625299caf6a684490de2e',git_blob='953ad9a08e5c7150c505df9e7e9908a2b547fe84'))
    prior=json.loads(prior_raw);review=json.loads(review_raw);custody=json.loads(custody_raw)
    delta=json.loads(f['CONTROLLER_DELTA.json']);retention=json.loads(f['repair-r2/ORIGINAL_BODY_RETENTION.json'])
    projection=json.loads(f['PREPARATION_PROJECTION.json']);inp=json.loads(f['input.json'])
    authority=json.loads(f['SOURCE_AUTHORITIES.json']);old_spec=json.loads(f['ACCEPTED_CONTEXTS.json'])
    control=json.loads(f['PREPARED_CONTROL.json']);manifest=json.loads(f['payload_manifest.json'])
    prefix='history/physical4-ordering-r1/'
    eq('current-inactive-schema',p['schema'],'p196-physical4-source-r2-inactive-proposal-v1')
    eq('current-inactive-status',p['status'],'READY_FOR_INDEPENDENT_REVIEW_NO_CANDIDATE')
    eq('independent-current-controller-author',p['controller_author'],'/root/support_witness_lean')
    ck('candidate-and-root-tree-null',p['candidate'] is None and p['root_tree'] is None)
    expected_scope=dict(new_module_count=4,new_endpoint_count=8,new_native_processes=12,old_module_count=3,old_native_processes=0,project_import_closure_count=7)
    for name,obj in [('proposal',p),('input',inp),('prior-review',prior),('manifest',manifest),('delta',delta)]:
        eq('exact-scope:'+name,obj['scope'],expected_scope)
    for key in ['module_order','old_module_order','branch','workflow_path','controller_directory']:
        eq('preserved-'+key,p[key],prior[key])
    eq('four-full2-counts',p['endpoint_counts'],[2,2,2,2])
    eq('required-failed-original-parent',p['suggested_primary_parent'],'bc4a0e96322a0d929dc4fca6aa4d6060bb0197d7')
    eq('expected-terminal-branch-head',p['expected_existing_branch_head'],'7ab91609be2c03f57efae01e4b55fd149cc8b40d')
    for key in ['native_executions','provider_original_acquisitions','ref_mutations']: eq('zero-'+key,p[key],0)
    eq('exclusive-activation-owner',p['activation_owner'],'/root')
    eq('exclusive-original-owner',p['original_collection_owner'],'/root')
    ck('metadata-outside-payload',p['independent_review_metadata_outside_payload'] is True)
    eq('prior-review-body',b[prefix+'INDEPENDENT_CONTROLLER_REVIEW.json'],prior_raw)
    eq('prior-review-count',prior['check_count'],1096)
    eq('prior-review-failures',prior['failure_count'],0)
    ck('prior-review-all-passing',all(v.get('pass',v.get('passed')) is True for v in prior['checks']))
    eq('baseline-author-disclosed',prior['controller_author'],'verification_route')
    eq('baseline-independent-reviewer',prior['reviewer'],'support_witness_lean')
    eq('original-independent-authority',prior['inherited_review']['git_blob'],'0b7f21bb0b7cb10d3680c8cd30d60523723a97a2')
    eq('actual-payload-count',len(f),230);eq('declared-payload-count',p['payload_file_count'],230)
    eq('payload-pin-membership',set(p['payload_pins']),set(f))
    pins={}
    for path in sorted(f):
        pins[path]=pin(b[path]);eq('current-body-pin:'+path,pins[path],shape(p['payload_pins'][path]))
    current_tree=tree(pins)
    eq('current-tree',current_tree['root'],'f8338c44b81cab1fec50a65cfe18af90a30582d2')
    eq('current-tree-count',len(current_tree['trees']),72)
    eq('all-current-binary-tree-records',current_tree,p['payload_tree'])
    eq('strict-manifest-membership',set(manifest['files']),set(f)-{'payload_manifest.json'})
    for path,item in manifest['files'].items(): eq('manifest-pin:'+path,shape(item),pins[path])
    eq('manifest-wrapper-pin',pins['payload_manifest.json'],shape(p['manifest']))
    eq('manifest-control-pin',manifest['prepared_control'],p['prepared_control'])
    eq('baseline-retention-count',len(retention['files']),157)
    eq('retention-summary',{k:retention[k] for k in ['count','unchanged_current','history_copies','all_preserved']},dict(count=157,unchanged_current=144,history_copies=13,all_preserved=True))
    baseline={};baseline_pins={}
    for item in retention['files']:
        path=item['path'];at=item['retained_at']
        ck('unique-retention:'+path,path not in baseline and at in f)
        baseline[path]=f[at];baseline_pins[path]=pin(f[at])
        eq('retained-pin:'+path,baseline_pins[path],shape(item['pin']))
        eq('retained-current-flag:'+path,f[path]==f[at],item['unchanged_current'])
        eq('retained-path:'+path,at,path if item['unchanged_current'] else prefix+path)
    baseline_tree=tree(baseline_pins)
    eq('baseline-independent-tree',baseline_tree['root'],prior['payload_tree'])
    eq('baseline-known-tree',baseline_tree['root'],'b833a27dbc2f7a35c09147888afa2fc762d3bf37')
    eq('baseline-proposal-pin',shape(prior['current_proposal']),p['baseline_proposal'])
    changed=sorted(k for k in baseline if f[k]!=baseline[k]);added=sorted(set(f)-set(baseline))
    eq('exact-changed-paths',changed,p['payload_delta']['changed'])
    eq('exact-added-paths',added,p['payload_delta']['added']);eq('delta-counts',[len(changed),len(added)],[13,73])
    eq('no-baseline-deletion',sorted(set(baseline)-set(f)),[])
    eq('actual-original-installed-control',baseline['PREPARED_CONTROL.json'],f['failure-r1/original/r91-mirrored-physical-four-prepare/packet/control.json'])
    eq('actual-original-control-pin',pin(baseline['PREPARED_CONTROL.json']),prior['prepared_control'])
    eq('actual-original-installed-input',baseline['input.json'],f['failure-r1/original/r91-mirrored-physical-four-prepare/packet/provenance/input.json'])
    return review_delta(p,f,b,prior,review,custody,baseline,projection,inp,authority,old_spec,control,manifest,pins,current_tree)

def review_delta(p,f,b,prior,review,custody,baseline,projection,inp,authority,old_spec,control,manifest,pins,current_tree):
    delta=json.loads(f['CONTROLLER_DELTA.json']);prefix='history/physical4-ordering-r1/'
    code_paths=sorted(k for k in f if '/' not in k and k.endswith('.py'))
    eq('nine-current-python-files',len(code_paths),9)
    eq('current-code-inventory',set(code_paths),set(prior['unchanged_python_files']))
    function_count=0;top_count=0;function_pins=[]
    for path in code_paths:
        before=ast.parse(baseline[path],filename=path);after=ast.parse(f[path],filename=path)
        compile(after,path,'exec');ck('actual-python-AST-compile:'+path,True)
        old_nodes=[n for n in ast.walk(before) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
        new_nodes=[n for n in ast.walk(after) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
        eq('function-inventory:'+path,[(n.name,n.lineno) for n in new_nodes],[(n.name,n.lineno) for n in old_nodes])
        for old,new in zip(old_nodes,new_nodes):
            label=path+':'+new.name+':'+str(new.lineno)
            eq('function-AST:'+label,ast.dump(new,include_attributes=False),ast.dump(old,include_attributes=False))
            old_text=ast.get_source_segment(baseline[path],old);new_text=ast.get_source_segment(f[path],new)
            eq('function-raw:'+label,new_text,old_text)
            function_pins.append(dict(path=path,name=new.name,line=new.lineno,**pin(new_text)))
        function_count+=len(new_nodes)
        top_count+=sum(isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) for n in after.body)
        if path!='physical_four_gate.py': eq('whole-python-unchanged:'+path,f[path],baseline[path])
    eq('all-function-count',function_count,74);eq('top-level-and-nested-counts',[top_count,function_count-top_count],[69,5])
    recipes=delta['python_literal_recipes'];eq('two-driver-literal-recipes',len(recipes),2)
    forward=baseline['physical_four_gate.py'];reverse=f['physical_four_gate.py']
    for i,r in enumerate(recipes):
        eq('recipe-path:'+str(i),r['path'],'physical_four_gate.py')
        eq('recipe-kind:'+str(i),r['kind'],'exact_top_level_data_literal')
        ck('recipe-single-before:'+str(i),forward.count(r['before'])==1)
        forward=forward.replace(r['before'],r['after'],1)
    for i,r in enumerate(reversed(recipes)):
        ck('recipe-single-after:'+str(i),reverse.count(r['after'])==1)
        reverse=reverse.replace(r['after'],r['before'],1)
    eq('full-driver-forward',forward,f['physical_four_gate.py'])
    eq('full-driver-inverse',reverse,baseline['physical_four_gate.py'])
    old_literals=assignments(baseline['physical_four_gate.py']);literals=assignments(f['physical_four_gate.py'])
    eq('literal-membership',set(literals),set(old_literals))
    eq('only-authorized-literals',sorted(k for k in literals if literals[k]!=old_literals[k]),['BINDING_PINS','SOURCE_AUTHORITIES'])
    eq('driver-old-context-pin',literals['BINDING_PINS']['accepted_imports'],pin(f['ACCEPTED_CONTEXTS.json']))
    eq('driver-source-authority-pin',literals['BINDING_PINS']['source_authorities'],pin(f['SOURCE_AUTHORITIES.json']))
    old_authority=json.loads(baseline['SOURCE_AUTHORITIES.json']);old_input=json.loads(baseline['input.json'])
    eq('other-three-authorities-exact',authority['modules'][1:],old_authority['modules'][1:])
    eq('other-three-input-rows-exact',inp['modules'][1:],old_input['modules'][1:])
    first=p['module_order'][0];short=first.split('.')[-1]
    source=f['sources/'+short+'.lean.txt'];old_source=baseline['sources/'+short+'.lean.txt']
    insertion='      change a k=3+9*gamma at hAPrevious\n'
    eq('sole-insertion-length',len(insertion.encode()),41)
    ck('sole-new-local-change',source.count(insertion)==1 and insertion not in old_source)
    eq('full-source-inverse',source.replace(insertion,'',1),old_source)
    eq('public-headers-preserved',public_headers(source),public_headers(old_source))
    eq('current-source-fixed-pin',pin(source),dict(bytes=30715,sha256='3ded7eee4fd5c81283ab9a10d9dfec8a47219ef06d415a725aca66ce96818f18',git_blob='c3b01771ef0a47189a484f114bd6bc43ff78f507'))
    eq('current-review-actual-body',b['targets/'+short+'/independent_source_review.json'],(HERE/'CURRENT_SOURCE_REVIEW.json').read_bytes())
    eq('current-source-review-counts',[review['check_count'],review['finding_count']],[104,11])
    ck('current-source-review-all-passing',all(v['pass'] is True for v in review['checks']))
    eq('original-full-review-retained',pin(baseline['targets/'+short+'/independent_source_review.json'])['git_blob'],'69a5d6a0b2071c67df070479c8c7472ba8396126')
    eq('review-current-source-pin',shape(review['source']),pin(source))
    eq('review-current-audit-pin',shape(review['audit']),pin(f['audits/'+short+'.lean.txt']))
    eq('original-full-review-authority',review['original_full_review']['git_blob'],'69a5d6a0b2071c67df070479c8c7472ba8396126')
    for i,row in enumerate(inp['modules']):
        name=row['module'];s=name.split('.')[-1]
        eq('canonical-row:'+name,authority['modules'][i]['canonical_row'],row)
        eq('unchanged-full-audit:'+name,f['audits/'+s+'.lean.txt'],baseline['audits/'+s+'.lean.txt'])
        if i: eq('unchanged-other-source:'+name,f['sources/'+s+'.lean.txt'],baseline['sources/'+s+'.lean.txt'])
        skip={'source_sha256','source_bytes','source_origin'}
        eq('full-public-contract:'+name,{k:v for k,v in row.items() if k not in skip},{k:v for k,v in old_input['modules'][i].items() if k not in skip})
        eq('driver-origin-literals:'+name,literals['SOURCE_AUTHORITIES'][name],{k:row['source_origin'][k] for k in ('packet_blob','review_blob','review_blobs')})
    eq('old-context-whole-bytes',f['ACCEPTED_CONTEXTS.json'],baseline['ACCEPTED_CONTEXTS.json'])
    for key in ['runtime','dependencies','toolchain','checker_commit','accepted_imports']:
        eq('unchanged-input-'+key,inp[key],old_input[key])
    # Execute only existing data functions. Their main guards never execute.
    engine=load_data_module('successor_gate.py',f['successor_gate.py'])
    policy=load_data_module('lean_source.py',f['lean_source.py'])
    source_adapter=load_data_module('source_authority_binding.py',f['source_authority_binding.py'])
    context_adapter=load_data_module('accepted_context_binding.py',f['accepted_context_binding.py'])
    source_receipt=source_adapter.validate_sources(authority,b,inp['modules'],inp['source_origins'],engine,policy)
    eq('real-Python-source-validation-receipt',source_receipt,projection['source_review_receipt'])
    eq('four-active-distinct-current-reviews',source_receipt['independent_review_record_count'],4)
    driver_audit=load_data_module('physical_four_gate.py',f['physical_four_gate.py']).expected_audit
    for row in inp['modules']:
        eq('both-audit-renderers:'+row['module'],driver_audit(row),source_adapter.expected_audit(row))
        eq('literal-full-audit:'+row['module'],driver_audit(row),f[row['audit_path']])
    old_sources={name:b['accepted-source-reference/'+name.replace('.','/')+'.lean.txt'] for name in p['old_module_order']}
    evidence={path:b[path] for path in old_spec['evidence']}
    context_receipt=context_adapter.validate_contexts(old_spec,evidence,old_sources,engine.parse_axioms)
    eq('real-Python-old-context-validation',context_receipt,projection['accepted_context_receipt'])
    actual_context=json.loads(f['failure-r1/original/r91-mirrored-physical-four-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json'])
    eq('old-context-original-actual-receipt',context_receipt,actual_context)
    copied=[]
    for name in old_spec['semantic_order']:
        materials=old_spec['materials'][name]['material']
        for suffix in ('.lean','.olean','.trace'):
            if suffix in materials:
                descriptor=shape(materials[suffix])
                copied.append(dict(module=name,suffix=suffix,**descriptor))
                if suffix=='.lean': eq('actual-old-source:'+name,pin(old_sources[name]),descriptor)
    eq('exact-old-copy-members',len(copied),7)
    copy_receipt=dict(schema='p196-r91-3-accepted-import-copy-receipt-v1',status='EXACT_3_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE',
                      contexts=context_receipt,files=copied,dependency_compilations=0,dependency_replays=0,
                      provider_proof_archives_downloaded=0,native_processes=0)
    eq('approved-original-descriptor-copy-projection',copy_receipt,projection['copy_receipt_projection'])
    actual_copy=json.loads(f['failure-r1/original/r91-mirrored-physical-four-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json'])
    eq('copy-projection-equals-original-actual-receipt',copy_receipt,actual_copy)
    all_sources=dict(old_sources);available=set(old_sources)
    for row in inp['modules']:
        name=row['module'];raw=b['sources/'+name.split('.')[-1]+'.lean.txt']
        eq('source-literal-imports:'+name,policy.imports(raw.decode()),row['imports'])
        ck('topological-current-imports:'+name,set(x for x in row['imports'] if x.startswith('P196.'))<=available)
        all_sources[name]=raw;available.add(name)
    todo=p['module_order'][:];closure=set()
    while todo:
        name=todo.pop()
        if name in closure: continue
        ck('reachable-source-present:'+name,name in all_sources)
        closure.add(name)
        todo.extend(x for x in policy.imports(all_sources[name].decode()) if x.startswith('P196.'))
    eq('exact-seven-reachable-closure',closure,set(p['module_order'])|set(p['old_module_order']))
    eq('no-data-native-counter',engine.NATIVE_PROCESSES,0)
    # Negative authority tests use separate in-memory fixtures, never proposal edits.
    def validate_source_fixture(payload=None,authority_fixture=None,rows=None,origins=None):
        return source_adapter.validate_sources(authority_fixture or authority,payload or b,rows or inp['modules'],origins or inp['source_origins'],engine,policy)
    bad=dict(b);bad['sources/'+short+'.lean.txt']+=b'\n'
    reject('reject-source-byte-change',lambda:validate_source_fixture(payload=bad))
    bad=dict(b);bad['audits/'+short+'.lean.txt']+=b'\n'
    reject('reject-full-audit-byte-change',lambda:validate_source_fixture(payload=bad))
    bad=dict(b);bad['targets/'+short+'/independent_source_review.json']=baseline['targets/'+short+'/independent_source_review.json'].encode()
    reject('reject-old-source-review-as-current',lambda:validate_source_fixture(payload=bad))
    bad_rows=copy.deepcopy(inp['modules']);bad_rows[0]['source_sha256']=old_input['modules'][0]['source_sha256']
    reject('reject-stale-current-source-pin',lambda:validate_source_fixture(rows=bad_rows))
    bad_old=copy.deepcopy(old_spec);bad_old['groups'][0]['original_run']+=1
    reject('reject-wrong-original-run',lambda:context_adapter.validate_contexts(bad_old,evidence,old_sources,engine.parse_axioms))
    bad_old=copy.deepcopy(old_spec);bad_old['dependencies'][p['old_module_order'][1]]['object_sha256']='0'*64
    reject('reject-wrong-accepted-object',lambda:context_adapter.validate_contexts(bad_old,evidence,old_sources,engine.parse_axioms))
    DETAILS.update(function_pins=function_pins,function_count=function_count,top_level_function_count=top_count,
                   source_validation=source_receipt,context_validation=context_receipt,copy_projection=copy_receipt,
                   actual_old_binary_reads=0,copy_validation_method='Original actual R1 copy receipt plus genuine approval/material descriptors; no fresh object bytes or make_copy_receipt invocation.',
                   current_payload_pins=pins,current_payload_tree=current_tree)
    return review_preparation(p,f,b,prior,custody,baseline,projection,inp,authority,old_spec,control,manifest,
                              source_adapter,source_receipt,context_receipt,copy_receipt)

def review_preparation(p,f,b,prior,custody,baseline,projection,inp,authority,old_spec,control,manifest,source_adapter,source_receipt,context_receipt,copy_receipt):
    staged={};raw_staged={}
    def stage(name,raw):
        ck('unique-prepared-member:'+name,name not in staged)
        raw=raw.encode() if isinstance(raw,str) else raw
        raw_staged[name]=raw;staged[name]={k:pin(raw)[k] for k in ('bytes','sha256')}
    for name in ['physical_four_gate.py','successor_gate.py','consumer_runtime_hydrate.py',
                 'lean_source.py','accepted_context_binding.py','source_authority_binding.py']:
        stage(name,b[name])
    opaque=[]
    for name in p['old_module_order']:
        for suffix,descriptor in old_spec['materials'][name]['material'].items():
            dest='work/'+name.replace('.','/')+suffix
            if suffix=='.lean':
                stage(dest,b['accepted-source-reference/'+name.replace('.','/')+'.lean.txt'])
            else:
                ck('unique-existing-binary-descriptor:'+dest,dest not in staged)
                staged[dest]={k:descriptor[k] for k in ('bytes','sha256')}
                opaque.append(dict(path=dest,**shape(descriptor)))
    for row in inp['modules']:
        short=row['module'].split('.')[-1]
        stage('work/'+row['module'].replace('.','/')+'.lean',b['sources/'+short+'.lean.txt'])
        stage(row['audit_path'],b[row['audit_path']])
    for name in sorted(source_adapter.required_files(authority)):
        if not name.startswith(('sources/','audits/')): stage('provenance/'+name,b[name])
    for name in sorted(old_spec['evidence']): stage('provenance/'+name,b[name])
    for name in ['input.json','ACCEPTED_CONTEXTS.json']: stage('provenance/'+name,b[name])
    stage('provenance/ACCEPTED_CONTEXT_VALIDATION.json',jt(context_receipt))
    stage('provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json',jt(copy_receipt))
    stage('provenance/SOURCE_VALIDATION.json',jt(source_receipt))
    eq('exact-prepared-member-count',len(staged),87)
    eq('prepared-material-membership',set(staged),set(control['files']))
    for name,item in staged.items(): eq('prepared-member-pin:'+name,item,control['files'][name])
    actual_path_order=[v.as_posix() for v in sorted(pathlib.Path(name) for name in staged)]
    component_order=sorted(staged,key=lambda name:tuple(name.split('/')))
    eq('actual-Python-Path-order',actual_path_order,component_order)
    eq('prepared-order-matches-actual-Path',actual_path_order,list(control['files']))
    ordered_files={name:staged[name] for name in actual_path_order}
    derived=dict(schema='p196-r91-physical-four-control-v1',status=inp['status'],
                 modules=inp['modules'],dependencies=inp['dependencies'],
                 accepted_imports=inp['accepted_imports'],source_authorities=inp['source_authorities'],
                 toolchain=inp['toolchain'],checker_commit=inp['checker_commit'],runtime=inp['runtime'],
                 source_origins=inp['source_origins'],dependency_compilations=0,dependency_replays=0,files=ordered_files)
    derived_raw=jt(derived)
    eq('actual-Python-derived-control-values',derived,control)
    eq('actual-Python-derived-control-whole-bytes',derived_raw,f['PREPARED_CONTROL.json'])
    eq('actual-Python-current-control-pin',pin(derived_raw),dict(bytes=47048,sha256='5bf729f115f638c8c420ff99ed9321b52dbb5fa70cd75d8602dc481984b4798c',git_blob='a53078b83e261e9a95ac181eb95a7ca4393dd617'))
    eq('current-control-wrapper-pin',pin(derived_raw),p['prepared_control'])
    eq('current-control-projection-pin',pin(derived_raw),projection['prepared_control'])
    old_control=json.loads(baseline['PREPARED_CONTROL.json'])
    eq('prepared-membership-preserved',set(control['files']),set(old_control['files']))
    eq('prepared-original-order-preserved',list(control['files']),list(old_control['files']))
    changed=sorted(path for path in control['files'] if control['files'][path]!=old_control['files'][path])
    expected_changed=['physical_four_gate.py','provenance/SOURCE_AUTHORITIES.json','provenance/SOURCE_VALIDATION.json',
                      'provenance/input.json','provenance/targets/ElevenFiveFourMirroredNext/ENDPOINTS.json',
                      'provenance/targets/ElevenFiveFourMirroredNext/SOURCE_PACKET.json',
                      'provenance/targets/ElevenFiveFourMirroredNext/independent_source_review.json',
                      'work/P196/Direct196Nongrowth/ElevenFiveFourMirroredNext.lean']
    eq('exact-eight-current-prepared-changes',changed,expected_changed)
    for item in opaque:
        eq('original-installed-binary-pin:'+item['path'],control['files'][item['path']],old_control['files'][item['path']])
    eq('four-opaque-original-members',len(opaque),4)
    # Three old objects and the original Foundation trace remain genuinely copy-only.
    eq('opaque-extensions',[pathlib.Path(v['path']).suffix for v in opaque],['.olean','.trace','.olean','.olean'])
    eq('unchanged-workflow-template',f['workflow.template.yml'],baseline['workflow.template.yml'])
    template=f['workflow.template.yml']
    eq('manifest-template-placeholder-count',template.count('__PAYLOAD_MANIFEST_SHA256__'),1)
    eq('control-template-placeholder-count',template.count('__PREPARED_CONTROL_SHA256__'),3)
    rendered=template.replace('__PAYLOAD_MANIFEST_SHA256__',pin(f['payload_manifest.json'])['sha256']).replace('__PREPARED_CONTROL_SHA256__',pin(derived_raw)['sha256'])
    eq('actual-rendered-workflow-whole',rendered,p['workflow']['content'])
    eq('rendered-workflow-pin',pin(rendered),shape(p['workflow']))
    old_rendered=template.replace('__PAYLOAD_MANIFEST_SHA256__',pin(baseline['payload_manifest.json'])['sha256']).replace('__PREPARED_CONTROL_SHA256__',pin(baseline['PREPARED_CONTROL.json'])['sha256'])
    eq('prior-workflow-render-exact',old_rendered,f['history/physical4-ordering-r1/WORKFLOW.yml'])
    eq('prior-workflow-pin-independent',pin(old_rendered),prior['workflow'])
    eq('workflow-only-three-pin-lines',sum(a!=z for a,z in zip(old_rendered.splitlines(),rendered.splitlines())),3)
    eq('workflow-same-line-count',len(old_rendered.splitlines()),len(rendered.splitlines()))
    ck('explicit-bash-and-read-only-permissions','defaults:\n  run:\n    shell: bash\n' in rendered and 'permissions:\n  contents: read\n  actions: read\n' in rendered)
    ck('unchanged-runtime-artifact','/actions/artifacts/17786433755/zip' in rendered)
    ck('unchanged-narrow-runtime-destination','sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883\n' in rendered)
    ck('always-preserved-outcomes-export-upload',rendered.count('if: always()')==3)
    ck('no-workflow-force-or-publisher','git push' not in rendered and 'contents: write' not in rendered)
    # Validate every actual failure file against the independently fetched manifest.
    eq('custody-manifest-current-body',f['failure-r1/PUBLICATION_MANIFEST.json'].encode(),(HERE/'ORIGINAL_FAILURE_MANIFEST.json').read_bytes())
    eq('original-run-identity',custody['original'],dict(candidate='7ab91609be2c03f57efae01e4b55fd149cc8b40d',run_id=51960576229,job_id=160652663920,attempt=1,log_requests=1,artifact_requests=0,intake='CLOSED'))
    names=set()
    for item in custody['files']:
        path='failure-r1/'+item['path'];names.add(path)
        eq('actual-failure-custody-pin:'+item['path'],pin(b[path]),shape(item))
    names.add('failure-r1/PUBLICATION_MANIFEST.json')
    eq('exact-forty-five-failure-files',len(names),45)
    eq('failure-prefix-exact-membership',names,{name for name in f if name.startswith('failure-r1/')})
    eq('original-whole-log-binding',pin(b['failure-r1/ORIGINAL_JOB.log']),custody['whole_log'])
    inv=json.loads(f['failure-r1/CONSOLE_INVENTORY.json']);members=inv['members']
    eq('original-allowlist-members',len(members),77)
    eq('original-exact-absent-counts',[sum(v['status']=='EXACT' for v in members),sum(v['status']=='ABSENT' for v in members)],[34,43])
    for item in members:
        path='failure-r1/original/'+item['path']
        if item['status']=='EXACT':
            eq('original-export-exact-pin:'+item['path'],{k:pin(b[path])[k] for k in ('bytes','sha256')},{k:item[k] for k in ('bytes','sha256')})
        else:
            ck('original-explicit-absence:'+item['path'],path not in f and item['status']=='ABSENT')
    result=json.loads(f['failure-r1/original/r91-mirrored-physical-four-run/result.json'])
    record=json.loads(f['failure-r1/original/r91-mirrored-physical-four-run/modules/00-ElevenFiveFourMirroredNext/evidence/compile.json'])
    assessment=json.loads(f['failure-r1/ROOT_FAILURE_ASSESSMENT.json'])
    eq('original-aggregate-failed',result['status'],'FAILED')
    eq('original-prefix-empty',result['accepted_modules'],[])
    eq('original-native-one',result['native_processes'],1)
    eq('original-failed-first-target',result['failed_module'],p['module_order'][0])
    eq('original-compile-stage',record['stage'],'compile')
    eq('original-compile-exit',record['exit_code'],1)
    eq('original-strict-limits',record['limits'],dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200))
    eq('original-thread-one',record['LEAN_NUM_THREADS'],'1')
    eq('root-original-review-count',assessment['check_count'],91)
    eq('root-decoder-count',assessment['decoder_checks'],443)
    eq('no-original-accepted-modules',assessment['accepted_modules'],0)
    log=b['failure-r1/original/r91-mirrored-physical-four-run/modules/00-ElevenFiveFourMirroredNext/evidence/compile.log']
    eq('actual-compile-log-hash',pin(log)['sha256'],record['log_sha256'])
    ck('actual-local-alias-failure-retained',b':648:6: error: type mismatch' in log and b'hAPrevious' in log and b'a k = 3 + 9 * carry a (A - k)' in log and b'a k = 3 : Prop' in log)
    eq('original-source-byte-custody',f['failure-r1/original/r91-mirrored-physical-four-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredNext.lean'],baseline['sources/ElevenFiveFourMirroredNext.lean.txt'])
    eq('original-full-audit-byte-custody',f['failure-r1/original/r91-mirrored-physical-four-run/modules/00-ElevenFiveFourMirroredNext/ImportedAudit.lean'],baseline['audits/ElevenFiveFourMirroredNext.lean.txt'])
    original_run_control=json.loads(f['failure-r1/original/r91-mirrored-physical-four-run/control.json'])
    eq('original-run-prepare-JSON-values',original_run_control,old_control)
    # Each exact exported prepared member is independently pinned by the actual original control.
    prepared_prefix='failure-r1/original/r91-mirrored-physical-four-prepare/packet/'
    for name,raw in b.items():
        if name.startswith(prepared_prefix) and name!=prepared_prefix+'control.json':
            rel=name[len(prepared_prefix):]
            eq('actual-old-prepared-export:'+rel,{k:pin(raw)[k] for k in ('bytes','sha256')},old_control['files'][rel])
    # Retain both original failures as distinct custody, never convert failures into acceptance.
    old_failure=json.loads(f['failure/ROOT_FAILURE_ASSESSMENT.json'])
    ck('earlier-preparation-failure-retained',old_failure.get('native_processes',0)==0)
    failure_commit=json.loads(f['repair-r2/ACTUAL_FAILURE_COMMIT.json'])
    candidate=json.loads(f['repair-r2/ACTUAL_R1_CANDIDATE.json'])
    eq('required-parent-is-actual-commit',failure_commit['sha'],p['suggested_primary_parent'])
    eq('failure-commit-tree','106c6b535d815aa136bb859bbd3ab2d7d595a7c8',failure_commit['tree']['sha'])
    eq('failure-primary-is-original-head',failure_commit['parents'][0]['sha'],p['expected_existing_branch_head'])
    eq('retained-current-original-candidate',candidate['sha'],p['expected_existing_branch_head'])
    eq('source-packet-custody-binding',custody['repair_source_packet'],shape(authority['modules'][0]['packet']))
    eq('no-forbidden-process-or-network-event',FORBIDDEN,[])
    DETAILS.update(current_prepared_control=pin(derived_raw),prepared_file_count=87,
                   prepared_changed_members=changed,prepared_order=actual_path_order,
                   opaque_approved_original_material=opaque,manifest=pin(f['payload_manifest.json']),
                   workflow=pin(rendered),original_failure_manifest=pin(f['failure-r1/PUBLICATION_MANIFEST.json']),
                   actual_original_candidate=p['expected_existing_branch_head'],
                   actual_failure_commit=p['suggested_primary_parent'],scope=p['scope'])
    return dict(p=p,prior=prior,source_review=review_summary(f),actual_prepared=derived_raw)
def review_summary(f):
    r=json.loads(f['targets/ElevenFiveFourMirroredNext/independent_source_review.json'])
    return dict(pin=pin(f['targets/ElevenFiveFourMirroredNext/independent_source_review.json']),
                check_count=r['check_count'],finding_count=r['finding_count'],source=r['source'],audit=r['audit'])

FINDINGS = [
    "Independent scope: verification_route authored the preserved baseline; Support's prior independent 1096+20 and original 1295+22 reviews are bound separately. This review independently examines Support's R2 changes and their full concrete binding.",
    "The seven actual transfer parts reproduce 9,011,350 exact bytes; the full Git identity is computed-only. No full-blob creation is claimed.",
    "All 230 payload bodies and 72 binary Git trees reconstruct the exact frozen f8338c44 subtree; strict manifest membership remains enforced.",
    "All 157 baseline bodies survive: 144 in place and 13 exact historical copies. The baseline independently reconstructs b833a27d.",
    "The complete change set is 13 modified paths plus 73 additions, without deletion.",
    "The only source change is the independently reviewed 41-byte local hAPrevious normalization. Public headers and all full8 audit bodies are unchanged.",
    "All other three target sources, literal imports, full endpoint examples and source authorities remain byte/value exact.",
    "Exactly four distinct active source review records are retained; current c758104+11 binds the repaired first source, while original 214+28 remains explicitly preserved as history.",
    "Exactly SOURCE_AUTHORITIES and BINDING_PINS top-level driver literals change. Full forward and inverse driver reconstruction passes.",
    "Eight other current Python files are whole-byte identical. All 74 function bodies are byte-identical and AST-identical: 69 top-level functions plus five nested functions/methods.",
    "Real Python parses and compiles all nine current Python sources without executing their main entry points.",
    "The actual source-authority validator executes on all four exact source packets, complete audits and independent review records. Both current audit renderers reproduce all8 full types exactly.",
    "The actual accepted-context validator executes on complete existing QNine and Inlet contexts plus exact Foundation source; original source/object/result/stage/log/runtime/axiom/Root-acceptance bindings remain enforced.",
    "The old-copy projection is identical to the actually installed R1 receipt. Original3 objects and Foundation trace are bound through genuine approval/material identities; no new binary-body read or proof execution is claimed.",
    "Real Python Path ordering and UTF-8 json.dumps produce the exact 47,048-byte 5bf729f1 control. All87 members and their order are independently reconstructed.",
    "Exactly eight prepared member pins change; old3 material identities and every other prepared member remain the original installed values.",
    "The workflow template is unchanged. Rendering changes exactly four pin occurrences on three lines, retains explicit bash, read-only permissions, original runtime destination/artifact, strict limits, and always-on original custody.",
    "All45 files from the genuine R1 failure custody match the separately fetched manifest. All34 exact and43 absent exported statuses remain explicit, along with the one failed compile and empty accepted prefix.",
    "The earlier zero-native preparation failure remains distinct from the later one-compile alias failure. Neither record is relabeled acceptance.",
    "Negative data fixtures reject altered source/audit bytes, stale source reviews/pins, wrong original run identity and wrong accepted object identity.",
    "No Lean/checker, preparer main, gate main, subprocess, network, provider-original acquisition or ref mutation ran. Hosted preparation and original native outcomes remain mandatory.",
    "Root retains candidate assembly, fresh branch/run guards, activation and original intake. Independent metadata belongs outside the strict payload.",
    "Four reviewer-only assumptions were corrected and preserved in full: canonical role labels, tree mode display, four hash occurrences on three workflow lines, and the actual error text. No source, controller or acceptance guard changed."
]
if __name__=='__main__':
    try:
        result=main()
        p=result['p']
        report=dict(
            schema='p196-verification-route-physical4-r2-independent-controller-review-v1',
            status='PASS_INDEPENDENT_PHYSICAL4_R2_DELTA_AND_COMPLETE_CONTROLLER_BINDING',
            reviewer='verification_route',controller_author='support_witness_lean',
            baseline_authorship_disclosure='The reviewer authored the old Physical4 baseline, independently approved by Support. The current R2 author is Support; this report independently reviews that new delta and rebinds the full concrete snapshot.',
            proposal=pin((HERE/'PROPOSAL.json').read_bytes()),
            executed_program=pin(pathlib.Path(__file__).read_bytes()),
            review_harness_history=DETAILS['review_harness_history'],
            proposal_full_git_blob_created=False,
            transfer=dict(git_blob='539ad066fc2785fc014fe7817dbff029d718023c',bytes=9331,sha256='2321df68fb6b19ed15e16202301fa420a53c912680b1ee1e5549d20263c699c7'),
            baseline_independent_review=dict(pin=pin((HERE/'BASELINE_INDEPENDENT_REVIEW.json').read_bytes()),checks=1096,findings=20),
            baseline_independent_checks_not_added_to_current_count=True,
            current_source_review=result['source_review'],
            branch=p['branch'],controller_directory=p['controller_directory'],workflow_path=p['workflow_path'],
            required_primary=p['suggested_primary_parent'],expected_existing_branch_head=p['expected_existing_branch_head'],
            current_payload_count=230,current_payload_tree=p['payload_tree']['root'],
            actual_candidate=None,scope=p['scope'],module_order=p['module_order'],old_module_order=p['old_module_order'],
            check_count=len(CHECKS),checks=CHECKS,failure_count=0,finding_count=len(FINDINGS),findings=FINDINGS,
            details=DETAILS,
            execution=dict(real_python_ast_files=9,real_python_data_validation=True,preparer_main_executed=False,
                           gate_main_executed=False,native_processes=0,old_native_processes=0,network_requests=0,
                           provider_original_acquisitions=0,ref_mutations=0,new_binary_body_reads=0,
                           forbidden_audit_events=FORBIDDEN),
            source_or_payload_corrections_requested=[],
            authority=dict(activation_owner='Root',original_collection_owner='Root',independent_metadata_outside_payload=True),
            limits=[
                'Expected prepared control is independently reproduced data output, not a new hosted preparation receipt.',
                'No new target object, compiler result or acceptance is claimed.',
                'Actual old binary bytes are hashed by the unchanged hosted copy validator; this review binds existing exact custody and original installed receipts.',
                'Root must bind actual candidate/tree/parents, fresh branch state and zero prior candidate runs before activation.'
            ])
        (HERE/'INDEPENDENT_REVIEW.json').write_text(jt(report))
        (HERE/'INDEPENDENT_PREPARED_CONTROL.json').write_text(result['actual_prepared'])
        print(jt(dict(status=report['status'],checks=len(CHECKS),findings=len(FINDINGS),
                      report_pin=pin(jt(report)),program_pin=pin(pathlib.Path(__file__).read_bytes()),
                      prepared_control=DETAILS['current_prepared_control'])))
    except Exception as error:
        record=dict(status='REVIEW_EXECUTION_STOPPED',error=repr(error),check_count=len(CHECKS),
                    checks=CHECKS,execution=dict(native_processes=0,network_requests=0,ref_mutations=0))
        (HERE/'LAST_REVIEW_FAILURE.json').write_text(jt(record))
        print(jt(dict(status=record['status'],error=record['error'],checks=len(CHECKS))))
        raise
