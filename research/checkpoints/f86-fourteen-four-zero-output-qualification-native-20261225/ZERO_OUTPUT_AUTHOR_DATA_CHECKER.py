"""Pure DATA checks. Never imports or executes a prospective project/controller/helper."""
import hashlib,json,re

def fingerprint(raw):
    if isinstance(raw,str):raw=raw.encode()
    return {'mode':'100644','bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def git_tree(rows):
    root={}
    for row in rows:
        node=root;parts=row['path'].split('/')
        for part in parts[:-1]:node=node.setdefault(part,{})
        if parts[-1] in node:raise ValueError('duplicate tree path')
        node[parts[-1]]=row
    def build(node):
        entries=[]
        for name,value in node.items():
            entries.append((name,'100644',value['git_blob_sha1'],False) if 'git_blob_sha1' in value else (name,'40000',build(value),True))
        raw=b''.join(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha)
            for name,mode,sha,d in sorted(entries,key=lambda e:(e[0]+('/' if e[3] else '')).encode()))
        return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    return build(root)

def verifyZeroOutput54Gate(files,rows):
    checks=[]
    def ck(name,ok):checks.append({'id':name,'ok':bool(ok)})
    def J(name):return json.loads(files[name])
    def part(text,start,end):return text[text.index(start):text.index(end)]
    def pin(name):return fingerprint(files[name])
    def inv(text,groups,prefix):
        for i,g in reversed(list(enumerate(groups))):
            ck(prefix+'.inverse_count.'+str(i),text.count(g['after'])==g['occurrences'])
            text=text.replace(g['after'],g['before'])
        return text
    scope={'accepted_inputs':54,'new_modules':1,'new_endpoints':1,'native_stages':3}
    status='PASS_FOURTEEN_FOUR_ZERO_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE'
    first='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture'
    zero='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion'
    fifth='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumn'
    code_names=['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py',
                'original53/run_gate.py','original53/original51/run_gate.py','original53/original51/original50/run_gate.py']
    limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
    try:
        pins=J('gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json');code=files['run_gate.py'];wf=files['WORKFLOW.yml']
        oldpins=J('prior_paired54/gate_pins.json');oldreview=J('prior_paired54/INDEPENDENT_CONTROL_REVIEW.json')
        oldcode=files['prior_paired54/run_gate.py'];oldwf=files['prior_paired54/WORKFLOW.yml']
        rmap={r['path']:r for r in rows};body=J('BODY_BINDINGS.json');manifest=J('SOURCE_MANIFEST.json')
        recipe=J('ZERO_OUTPUT_DATA_INPUT_RECIPE.json');history=J('ZERO_OUTPUT_BASELINE_PRESERVATION.json')
        ck('current.rows.unique',len(rmap)==len(rows))
        ck('current.rows.ascii_order',[r['path'] for r in rows]==sorted(rmap))
        ck('current.files.exact_recipe_order',list(files)==recipe['files'])
        ck('current.recipe.count',len(files)==recipe['whole_text_input_count']==req['whole_current_recipe_body_count'])
        ck('current.recipe.gate_pins_first',recipe['files'][0]=='gate_pins.json')
        ck('current.recipe.no_duplicates',len(set(recipe['files']))==len(recipe['files']))
        ck('current.maps.equal',body==manifest)
        excluded=['BODY_BINDINGS.json','INDEPENDENT_CONTROL_REVIEW.json','SOURCE_MANIFEST.json','gate_pins.json']
        ck('current.maps.exact_exclusions',body['excluded_paths']==excluded==req['current_body_maps_exclude_only'])
        ck('current.maps.row_count',len(body['rows'])+4==len(rows)==body['current_file_count']==req['current_file_count'])
        ck('current.maps.body_rows',body['rows']==[rmap[n] for n in sorted(rmap) if n not in excluded])
        ck('current.pins.exact_domain',set(pins['files'])==set(rmap)-{'gate_pins.json'})
        ck('current.counts',len(pins['files'])==req['pin_count']==len(rows)-1 and req['immutable_approval_count']==len(rows)-2)
        for n,r in sorted(rmap.items()):
            ck('current.row.safe.'+n,n and not n.startswith('/') and all(x not in ('','..','.') for x in n.split('/')))
            ck('current.row.identity.'+n,r['mode']=='100644' and type(r['bytes']) is int and r['bytes']>=0
               and re.fullmatch('[0-9a-f]{64}',r['sha256']) is not None and re.fullmatch('[0-9a-f]{40}',r['git_blob_sha1']) is not None)
            if n!='gate_pins.json':ck('current.pin.'+n,pins['files'][n]==r['sha256'])
        for n,text in files.items():
            ck('current.whole_body.'+n,n in rmap and fingerprint(text)=={k:rmap[n][k] for k in ('mode','bytes','sha256','git_blob_sha1')})
        ck('disabled.enabled_false',pins['enabled'] is False)
        ck('disabled.approval_pending',J('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW')
        ck('disabled.blockers',len(pins['activation_blockers'])==2 and J('INDEPENDENT_CONTROL_REVIEW.json')['approved'] is False)
        ck('disabled.scope',pins['new_scope']==scope==req['approved_scope']==J('ENDPOINTS.json')['scope'])
        ck('disabled.limits',pins['limits']==limits==oldpins['limits']==req['limits'])
        ck('disabled.runtime_byte_exact',pins['runtime']==oldpins['runtime'])
        ck('disabled.toolchain',pins['toolchain']==oldpins['toolchain']=='leanprover/lean4:v4.19.0')
        ck('disabled.review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pin('INDEPENDENT_CONTROL_REVIEW.json')['sha256']})
        ck('disabled.required_status',req['required_status']==status and J('FINALIZATION_CONTRACT.json')['required_status']==status)
        ck('disabled.code_files',req['code_files']==code_names)
        ck('disabled.current_code_hashes',req['approved_code_sha256']=={n:pin(n)['sha256'] for n in code_names})
        ck('disabled.runtime_manifest_exact',pin('runtime_manifest.json')['sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
        for n in code_names[1:]:ck('inherited.executable_exact.'+n,pin(n)['sha256']==oldpins['files'][n])
        ck('inherited.accepted54_manifest_exact',pin('accepted_imports.json')['sha256']==oldpins['files']['accepted_imports.json']=='bd3b6119000985a5b73c73321da5ca57c6a88d5a68502d7996e8edeff3e98619')
        ck('inherited.accepted54_descriptor',pins['closure']==oldpins['closure']=={'file':'accepted_imports.json','sha256':pin('accepted_imports.json')['sha256'],'expected_import_count':54})
        claim=J('ACTUAL_NATIVE_CLAIM.json')['task']
        expected_claim={'taskId':'p196-r64-zero-exclusion-output-native-54-1-1','agentNumber':64,'owner':'bowen','fence':1,
            'expiresAt':1798339683668,'status':'active','resultEventId':None,'updatedAt':1798338783668}
        ck('authority.actual_issuance',claim==expected_claim==req['current_claim']==J('FINALIZATION_CONTRACT.json')['current_claim_snapshot'])
        ck('authority.fence',pins['native_task_fence']==1 and claim['expiresAt']-claim['updatedAt']==900000)
        ck('authority.live_qualification',J('ACTUAL_NATIVE_CLAIM.json')['snapshot_is_historical_issuance_not_live_lookup'] is True and J('FINALIZATION_CONTRACT.json')['snapshot_is_not_a_live_lease_claim'] is True)
        ck('authority.fresh_route',pins['proposed_branch']=='research/f86-fourteen-four-zero-output-qualification-native-20261225' and pins['proposed_workflow']=='.github/workflows/research-f86-fourteen-four-zero-output-qualification-native-20261225.yml')
        ck('authority.schema',pins['schema']=='p196-r64-fourteen-four-zero-output-qualification-native-v1')
        ck('authority.no_self_review',J('FINALIZATION_CONTRACT.json')['current_control_author']=='Audit' and J('FINALIZATION_CONTRACT.json')['current_control_reviewer']=='Uniform')
        ck('authority.root_exclusive',J('FINALIZATION_CONTRACT.json')['root_only_dispatch_and_intake'] is True)
        old_scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
        ck('baseline.active_pins_identity',pin('prior_paired54/gate_pins.json')['sha256']=='6a2bb03bb09213e7837ba47128aef0373a24be0e904a6b5226e443443b378119')
        ck('baseline.genuine_review_identity',pin('prior_paired54/INDEPENDENT_CONTROL_REVIEW.json')['sha256']=='bdafa9b6a029e3c4aa857f9fdb9b1bf81423c4b2e8c854736a41b67b89de6c3a')
        ck('baseline.genuine_review_schema',oldreview['schema']==1 and oldreview['status']=='PASS_FOURTEEN_FIRST_DEPARTURE_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE')
        ck('baseline.genuine_scope_limits',oldpins['enabled'] is True and oldpins['new_scope']==old_scope==oldreview['approved_scope'] and oldreview['approved_limits']==limits)
        ck('baseline.historical_code_domain',all(n in oldpins['files'] for n in code_names))
        ck('baseline.historical_code_approval',oldreview['approved_code_sha256']=={n:oldpins['files'][n] for n in code_names})
        ck('baseline.historical_immutable_approval',oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
        ck('baseline.complete_domain',len(history['rows'])==history['baseline_file_count']==2975 and {r['path'] for r in history['rows']}==set(oldpins['files'])|{'gate_pins.json'})
        ck('baseline.actual_tree',git_tree(history['rows'])==history['baseline_packet_tree']=='3ef5da8bf1619cd6329ec3fc0b2bb31318595101')
        ck('baseline.actual_commit',history['baseline_commit']=='2f99f2d5389a26610820f7a2e81eee37399c4bb8')
        for r in history['rows']:
            n=r['path'];at=r['retained_at'];expected=pin('prior_paired54/gate_pins.json')['sha256'] if n=='gate_pins.json' else oldpins['files'][n]
            ck('baseline.original_hash.'+n,r['sha256']==expected)
            ck('baseline.retained_whole_identity.'+n,at in rmap and all(rmap[at][k]==r[k] for k in ('mode','bytes','sha256','git_blob_sha1')))
            ck('baseline.pinned_retained.'+n,at in pins['files'] and pins['files'][at]==expected)
        archived=[r['path'] for r in history['rows'] if r['retained_at']!=r['path']]
        ck('baseline.aliases_exact',sorted(archived)==history['overwritten_paths'])
        ck('baseline.local_read_qualification',history['whole_local_baseline_bodies']==429 and history['actual_Git_identity_and_prior_approval_reuses']==2546)
        bindings=J('SOURCE_CURRENT_BINDINGS.json');grafts=J('ZERO_OUTPUT_CURRENT_GRAFTS.json')['groups']
        ck('source.groups_exact',bindings['groups']==grafts and bindings['status']=='EXACT_SINGLE_GENUINELY_REVIEWED_ZERO_OUTPUT_SOURCE')
        ck('source.group_counts',[len(g['files']) for g in grafts]==[12,31,4,32])
        for g in grafts:
            prefix=g['prefix'];ck('source.graft.tree.'+prefix,git_tree(g['files'])==g['packet_tree'])
            ck('source.graft.domain.'+prefix,{n[len(prefix)+1:] for n in rmap if n.startswith(prefix+'/')}=={r['path'] for r in g['files']})
            for r in g['files']:
                n=prefix+'/'+r['path'];ck('source.graft.identity.'+n,r['current_path']==n and all(rmap[n][k]==r[k] for k in ('mode','bytes','sha256','git_blob_sha1')))
        targets=pins['targets'];endpoints=J('ENDPOINTS.json')['endpoints'];contract=J('contracts/zero_exclusion.json')
        ck('source.exact_one_target',len(targets)==1 and targets[0]['module']==zero)
        target=targets[0];authority=pins['source_authorities'][zero]
        review=J(authority['file']);auth=J(authority['root_authentication_file'])
        ck('source.authority_exact',pins['source_authorities']==bindings['authorities']==req['source_authorities']=={zero:J('ZERO_OUTPUT_SOURCE_AUTHORITY.json')['target']})
        ck('source.target_list_exact',targets==J('SELECTED_TARGETS.json'))
        ck('source.endpoints_exact',endpoints==[contract] and contract['module']==zero and contract['endpoint']==target['endpoints'][0])
        ck('source.current_source_identity',target['source_bytes']==63833 and target['source_sha256']=='595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158')
        ck('source.current_audit_identity',target['audit_bytes']==8429 and target['audit_sha256']=='f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a')
        for role in ('source','audit'):
            ck('source.target_whole.'+role,pin(target[role+'_file'])['sha256']==target[role+'_sha256'] and pin(target[role+'_file'])['bytes']==target[role+'_bytes'])
            ck('source.imports.'+role,re.findall(r'^import\s+(\S+)\s*$',files[target[role+'_file']],re.M)==target[role+'_imports'])
        ck('source.review_candidate',review['candidate']['commit']==authority['candidate_commit']=='a588857fd8c190dd5f9464e3db756a6b802d714b')
        ck('source.review_authority',authority['review_commit']=='2f4e8fd40dfe6ec851fd244765ded8f632f932d3' and pin(authority['file'])['sha256']==authority['sha256']=='7a342bfd4e73d276325ed4bf30623ac7e69fe851e21fe2c278ce6d5cfa8fe9a8')
        ck('source.review_bindings',pin(authority['bindings_file'])['sha256']==authority['bindings_sha256'] and pin(authority['bindings_file'])['bytes']==authority['bindings_bytes'])
        ck('source.review_schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['exact_source_scope']=={'new_modules':1,'endpoints':1})
        ck('source.review_source_audit',review['source']['sha256']==target['source_sha256'] and review['audit']['sha256']==target['audit_sha256'])
        ck('source.review_static',review['static_verification']==authority['static_verification'] and review['static_verification']['check_count']==500 and review['static_verification']['failed']==0)
        ck('source.review_no_native',review['native_acceptance'] is False and review['control_approval'] is False)
        short=target['endpoints'][0].rsplit('.',1)[1];source=files[target['source_file']];audit=files[target['audit_file']]
        source_type=source.split('theorem '+short,1)[1].split(' := by',1)[0]
        audit_type=audit.split('\nexample',1)[1].split(' :=',1)[0]
        ck('type.source_unique',source.count('theorem '+short)==1)
        ck('type.audit_unique',audit.count('\nexample\n')==1)
        ck('type.full_source',source_type==contract['literal_type']==review['complete_source_type']==review['full_type'])
        ck('type.full_literal_audit',audit_type==contract['audit_literal_type']==review['complete_literal_audit_type']==review['full_literal_type'])
        ck('type.literal_hashes',hashlib.sha256(source_type.encode()).hexdigest()==contract['literal_type_sha256'] and hashlib.sha256(audit_type.encode()).hexdigest()==contract['audit_literal_type_sha256'])
        ck('type.initial_LF',source_type.startswith('\n') and audit_type.startswith('\n'))
        telescope=contract['public_telescope']
        ck('type.same_telescope',source_type.startswith(telescope) and audit_type.startswith(telescope) and review['public_telescope']==telescope)
        ck('type.original17',len(re.findall(r'\([A-Za-z][A-Za-z0-9_]* :',telescope))==17==review['original_binders']==contract['original_binders'])
        ck('type.original14',len(re.findall(r'\(h[A-Za-z0-9_]* :',telescope))==14==review['original_premises']==contract['original_premises'])
        ck('type.five_implications',review['conclusion_implications']==contract['conclusion_implications']==5)
        ck('type.no_new_premises',contract['additional_public_premises']==review['new_public_premises']==0)
        ck('type.entire_prior',contract['entire_prior_conclusion_retained'] is True and review['retained_entire_prior_conclusion'] is True)
        ck('type.twelve_support_rows',len(contract['literal_support'])==12)
        ck('type.exact_axiom_prints',re.findall(r'^#print axioms\s+(\S+)\s*$',source,re.M)==[short] and re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M)==target['endpoints'])
        operations=J('current_zero_source/REPAIR_OPERATIONS.json');oldsource=files['current_zero_source/original/Source.lean.txt']
        ck('repair.exact_operation_count',len(operations)==1)
        op=operations[0]
        ck('repair.exact_qualification',op=={'kind':'identifier_qualification','declaration':'growth_identity','old':'      output q i + q (i-1) + carry q (N-i) := by','replacement':'      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by','proof_body_changed':False,'private_statement_header_changed':True})
        ck('repair.full_inverse',source.count(op['replacement'])==1 and source.replace(op['replacement'],op['old'])==oldsource)
        ck('repair.failed_source_exact',oldsource==files['source_zero_exclusion/current/OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean'])
        ck('repair.audit_exact',audit==files['current_zero_source/original/Audit.lean.txt'])
        ck('repair.source_status',review['native_acceptance'] is False and contract['native_acceptance'] is None)
        ck('root.authentication_whole',pin(authority['root_authentication_file'])==authority['root_authentication_identity'])
        ck('root.authentication_commit',authority['root_authentication_commit']=='e668545fe63340e83dedea218874307f6891f1a0')
        ck('root.authentication_status',auth['status']==authority['root_authentication_status']=='PASS_ROOT_GENUINE_ZERO_EXCLUSION_OUTPUT_REPAIR_SOURCE_AUTHENTICATION')
        ck('root.actual_candidate_field',auth['source']['commit']==authority['candidate_commit'])
        ck('root.actual_review_field',auth['genuine_source_review']['commit']==authority['review_commit'] and auth['genuine_source_review']['sha256']==authority['sha256'])
        ck('root.actual_identity_fields',auth['source_binding']==review['source'] and auth['audit_binding']==review['audit'])
        ck('root.full_type_and_telescope',auth['complete_source_type']==source_type and auth['complete_literal_audit_type']==audit_type and auth['public_telescope']==telescope)
        ck('root.no_new_premises',auth['new_public_premises']==0 and auth['additional_public_premises']==[])
        ck('root.actual_reproduction',auth['root_actual_reproduction']['independent_records']==500 and auth['root_actual_reproduction']['author_records']==100 and auth['root_actual_reproduction']['schema_checks']==31 and auth['root_actual_reproduction']['failed']==0 and auth['root_actual_reproduction']['byte_exact_to_saved_genuine_report'] is True)
        ck('root.complete_report_identity',auth['root_actual_reproduction']['complete_output']['sha256']==review['static_verification']['report_pin']['sha256']=='73fdd86a0b9846dbcb1ec55a05662ce6f577b61386953b1fdf50f411bfa291a3')
        ck('root.source_only',auth['source_only_uncompiled'] is True and auth['native_acceptance'] is False and auth['control_approval'] is False)
        closure=J('EXACT_SOURCE_CLOSURE.json');resolved=J('current_zero_review/EXACT_CURRENT_CLOSURE.json');resolution=J('DEPENDENCY_ADMISSION_RESOLUTION.json')
        accepted=J('accepted_imports.json');graph={r['module']:r['imports'] for r in accepted['imports']}
        ck('closure.exact54',len(accepted['imports'])==len(graph)==54)
        ck('closure.no_first_or_fifth',first not in graph and fifth not in graph and first not in closure['graph'] and fifth not in closure['graph'])
        ck('closure.current_full',closure['accepted_graph']==graph and closure['target_graph']=={zero:target['source_imports']} and closure['graph']=={**graph,zero:target['source_imports']}==resolved['graph'])
        ck('closure.current_counts',(closure['accepted_inputs'],closure['pending_inputs'],closure['pending_admission_inputs'],closure['new_modules'],closure['endpoints'],closure['native_stages'])==(54,0,0,1,1,3))
        ck('closure.exact_nodes_edges',(len(closure['graph']),sum(d.startswith('P196.') for ds in closure['graph'].values() for d in ds),sum(d=='Std' for ds in closure['graph'].values() for d in ds))==(55,91,5))
        ck('closure.scope_in_review',review['scope']==auth['current_scope']=={'accepted_inputs':54,'pending_inputs':0,'new_modules':1,'endpoints':1,'total_nodes':55,'project_edges':91,'standard_edges':5,'prospective_native_stages':3})
        reached=set();active=set();cycle=[]
        def visit(n):
            if n=='Std':return
            if n in active or n not in closure['graph']:cycle.append(n);return
            if n in reached:return
            active.add(n)
            for d in closure['graph'][n]:visit(d)
            active.remove(n);reached.add(n)
        visit(zero)
        ck('closure.all54_reachable_no_cycle',not cycle and reached==set(closure['graph']))
        historical=J('source_zero_exclusion/base/EXACT_SOURCE_CLOSURE.json')
        ck('closure.historical_51_plus3_exact',historical==J('source_zero_exclusion/current/INHERITED_SOURCE_CLOSURE.json') and (historical['accepted_inputs'],historical['pending_inputs'],historical['new_modules'],historical['endpoints'])==(51,3,1,1))
        ck('closure.historical_graph_matches_current',historical['graph']==closure['graph'] and {**historical['accepted_graph'],**historical['pending_graph']}==graph)
        ck('closure.current_resolution',resolution['status']=='EXPLICIT_ADMITTED54_SINGLE_ZERO_OUTPUT_TARGET' and resolution['historical_source_closures']=={'zero_exclusion':historical} and resolution['current_source_authorities']==pins['source_authorities'] and resolution['current_target_modules']==[zero])
        ck('closure.Fifteenth_admitted_restore_only',resolution['current_fifteenth_admission']['commit']=='1977277128bb8d9d11e9682f1daced59f68da2ab' and pin('admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json')['sha256']==resolution['current_fifteenth_admission']['sha256'])
        ck('closure.Fourth_Pruning_admission',resolution['current_fourth_pruning_admission']['commit']=='f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3')
        ck('closure.inherited54_handoff',pin('ACCEPTED54_HANDOFF.json')['sha256']==oldpins['files']['ACCEPTED54_HANDOFF.json'])
        failure='failed_paired54/selected_originals/r64-fourteen-first-departure-output-qualification-native/evidence/run.json'
        run=J(failure);custody=J('failed_paired54/ORIGINAL_SELECTED_CUSTODY.json')
        ck('failure.actual_head_scope',run['source_commit']==history['baseline_commit'] and run['status']=='failed' and run['scope']==old_scope and run['pins_sha256']==pin('prior_paired54/gate_pins.json')['sha256'])
        ck('failure.actual_run_identity',(custody['original']['run'],custody['original']['job'],custody['original']['attempt'],custody['original']['head'])==(52040519477,160907910093,1,history['baseline_commit']))
        ck('failure.actual_four_stages',[(s['module'],s['stage'],s['returncode']) for s in run['stages']]==[(first,'compile',0),(first,'official_replay',0),(first,'imported_audit',0),(zero,'compile',1)])
        ck('failure.actual_launch_counts',run['native_launch_attempts']==run['native_processes_started']==4)
        ck('failure.no_zero_object',custody['failed_second_object_present'] is False and len(run['targets'])==1 and run['targets'][0]['module']==first and custody['native_acceptance'] is False)
        ck('failure.same54_source_pool',files['accepted_imports.json']==files['failed_paired54/selected_originals/r64-fourteen-first-departure-output-qualification-bootstrap/accepted_imports.json'])
        ck('failure.accepted54_postcheck',run['failure_postcheck']['status']=='passed' and run['failure_postcheck']['accepted_import_count']==54 and run['failure_postcheck']['failures']==[])
        ck('failure.runtime5151_postcheck',run['failure_runtime_postcheck']['status']=='passed' and run['failure_runtime_postcheck']['actual_entries']==5151 and run['failure_runtime_postcheck']['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')
        ck('failure.original_slots_closed',J('ZERO_OUTPUT_ROLES_AND_HISTORY.json')['old_original_LOG_attempts']==1 and J('ZERO_OUTPUT_ROLES_AND_HISTORY.json')['old_original_ART_attempts']==1)
        for n,d in [('run_gate.py','ZERO_OUTPUT_CONTROLLER_DELTA.json'),('WORKFLOW.yml','ZERO_OUTPUT_WORKFLOW_DELTA.json')]:
            delta=J(d);original=files['prior_paired54/'+n]
            ck('inverse.'+n+'.baseline',delta['baseline_commit']==history['baseline_commit'] and delta['baseline_file']=='prior_paired54/'+n)
            ck('inverse.'+n+'.identities',fingerprint(original)==delta['before'] and fingerprint(files[n])==delta['after'])
            ck('inverse.'+n+'.whole',inv(files[n],delta['groups'],'inverse.'+n)==original)
            forward=original
            for i,g in enumerate(delta['groups']):
                ck('forward.'+n+'.count.'+str(i),forward.count(g['before'])==g['occurrences']);forward=forward.replace(g['before'],g['after'])
            ck('forward.'+n+'.whole',forward==files[n])
        ck('inverse.group_counts',len(J('ZERO_OUTPUT_CONTROLLER_DELTA.json')['groups'])==req['controller_inverse_groups']==9 and len(J('ZERO_OUTPUT_WORKFLOW_DELTA.json')['groups'])==req['workflow_inverse_groups']==5)
        config=J('ZERO_OUTPUT_CONFIG_DELTA.json');current={k:v for k,v in pins.items() if k!='files'}
        expected_keys={k for k in set(oldpins)|set(pins) if k!='files' and ((k in oldpins)!=(k in pins) or oldpins.get(k)!=pins.get(k))}
        ck('config.exact_changed_domain',{g['key'] for g in config['groups']}==expected_keys and len(config['groups'])==req['config_inverse_groups']==10)
        for g in reversed(config['groups']):
            ck('config.current.'+g['key'],(g['key'] in current)==g['had_after'] and current.get(g['key'])==g['after'])
            if g['had_before']:current[g['key']]=g['before']
            else:current.pop(g['key'],None)
        ck('config.whole_inverse',current=={k:v for k,v in oldpins.items() if k!='files'})
        native=part(code,'        def stage(','        need(len(record["targets"])');native_old=part(oldcode,'        def stage(','        need(len(record["targets"])')
        ck('native.exact3921',native==native_old and fingerprint(native)['bytes']==3921 and fingerprint(native)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
        ck('native.restore_prefix_exact',part(code,'def main():','        def stage(')==part(oldcode,'def main():','        def stage('))
        ck('native.restored_state_guard_exact',part(code,'def bind_restored(','def main():')==part(oldcode,'def bind_restored(','def main():'))
        ck('native.original53_authority_guard_exact',part(code,'def validate_reviewed_original53(','def validate_original_authority(')==part(oldcode,'def validate_reviewed_original53(','def validate_original_authority('))
        for fragment in ['and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3','and len(objects) == 1','and len(targets) == 1','need(len(endpoints) == 1','and source_review["native_acceptance"] is False','auth["genuine_source_review"]["commit"]','auth["source_binding"] == source_review["source"]','and auth["additional_public_premises"] == []','and auth["control_approval"] is False']:
            ck('native.current_guard.'+fragment,fragment in code)
        for const,value in [('SCHEMA',pins['schema']),('TASK',claim['taskId']),('BRANCH',pins['proposed_branch']),('SCOPE',scope),
            ('EXACT_TARGETS',[[zero,target['source_sha256'],target['audit_sha256']]]),('EXACT_ENDPOINTS',{zero:target['endpoints'][0]}),
            ('EXACT_TARGET_IMPORTS',{zero:target['source_imports']}),('EXACT_SOURCE_AUTHORITIES',pins['source_authorities']),
            ('EXACT_CONTRACTS',{zero:'contracts/zero_exclusion.json'}),('EXACT_GRAPH_COUNTS',{'total_nodes':55,'project_edges':91,'standard_edges':5}),
            ('EXACT_SOURCE_GROUPS',[(g['prefix'],g['packet_tree'],len(g['files'])) for g in grafts])]:
            ck('native.constant.'+const,code.count(const+' = '+repr(value)+'\n')==1)
        ck('native.strict_current_approval',status in code and 'review.get("approved_immutable_input_sha256") == immutable' in code and 'review.get("approved_code_sha256") == {n:files[n] for n in CODE}' in code)
        ck('native.strict_owned_route','and claim["fence"] == 1' in code and 'GITHUB_RUN_ATTEMPT' in code and '"refs/heads/"+BRANCH' in code)
        ck('workflow.strict_branch',pins['proposed_branch'] in wf and pins['proposed_workflow'] in wf and pins['schema'] in wf)
        ck('workflow.code_scope',repr(tuple(code_names)) in wf)
        ck('workflow.fixed_runtime_provider','actions/artifacts/17786433755/zip' in wf)
        ck('workflow.outer_timeout',wf.count('timeout-minutes: 150')==1)
        block=part(wf,'          text_targets={','          try:\n              texts={}')
        projection={}
        for line in block.splitlines()[1:]:
            match=re.match(r'\s*("[^"]+"):(.*),$',line)
            if match:projection[json.loads(match[1])]=None if match[2]=='None' else json.loads(match[2])
        ck('workflow.projection9',len(projection)==9)
        ck('workflow.no_first_projection',not any(first.rsplit('.',1)[1] in n for n in projection))
        prefix='r64-fourteen-four-zero-output-qualification-native/'
        ck('workflow.current_source_projection',projection[prefix+'lean/'+zero.replace('.','/')+'.lean']=={'bytes':63833,'sha256':target['source_sha256']})
        ck('workflow.unchanged_audit_projection',projection[prefix+'lean/Audits/'+zero.rsplit('.',1)[1]+'.lean']=={'bytes':8429,'sha256':target['audit_sha256']})
        allowed=re.search(r'^          allowed_objects=(.*)$',wf,re.M).group(1)
        ck('workflow.one_export_object',allowed=='{'+json.dumps(prefix+'objects/'+zero.replace('.','/')+'.olean')+'}')
        ck('workflow.projection_bounds_unchanged',wf.count('16*1024*1024')==2)
        ck('workflow.seal_before_projection',wf.index("with zipfile.ZipFile(out,'w'")<wf.index('          text_targets={'))
        ck('workflow.archive_preserved_on_projection_failure',"'kind':'projection_error'" in wf and 'actions/upload-artifact@v4\n        if: always()' in wf)
        ck('workflow.no_original_intake_added',wf.count('gh api repos/taco-jpg/p196-algorithm/actions/artifacts/')==1)
        ck('history.source_status_only',J('ZERO_OUTPUT_SOURCE_AUTHORITY.json')['source_only_uncompiled'] is True and J('ZERO_OUTPUT_SOURCE_AUTHORITY.json')['control_approval'] is None)
        ck('history.no_author_execution',J('ZERO_OUTPUT_ROLES_AND_HISTORY.json')['new_native_attempts']==0 and J('ZERO_OUTPUT_ROLES_AND_HISTORY.json')['new_original_requests']==0 and J('ZERO_OUTPUT_ROLES_AND_HISTORY.json')['ref_mutations']==0)
    except Exception as exc:
        checks.append({'id':'DATA_CHECKER_INPUT_OR_SELECTOR_EXCEPTION','ok':False,'exception':type(exc).__name__,'message':str(exc)})
    failed=[c for c in checks if not c['ok']]
    return {'schema':1,'status':'PASS' if not failed else 'FAIL','scope':scope,'check_count':len(checks),
        'failed':failed,'checks':checks,'execution_scope':'PURE_DATA_ONLY_NO_CONTROLLER_HELPER_AST_LEAN_MODEL_PROVIDER_ORIGINAL_OR_REF',
        'current_control_approval':None,'current_native_acceptance':None}
