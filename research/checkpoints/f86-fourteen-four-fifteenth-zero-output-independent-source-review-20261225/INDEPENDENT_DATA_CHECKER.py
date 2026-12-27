"""Pure DATA review of one identifier qualification; no project code is run."""
from pathlib import Path
import hashlib, json, re

MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion'
ENDPOINT=MODULE+'.actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion'
SOURCE='draft/OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean.txt'
PARENT='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport'
FIRST='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture'
CANDIDATE='a588857fd8c190dd5f9464e3db756a6b802d714b'

def fingerprint(value):
    b=value.encode('utf-8') if isinstance(value,str) else value
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'mode':'100644'}

def declarations(source):
    starts=list(re.finditer(r'^(private )?(theorem|def) ([A-Za-z0-9_]+)',source,re.M))
    result=[]
    for i,m in enumerate(starts):
        end=starts[i+1].start() if i+1<len(starts) else len(source)
        block=source[m.start():end]; split=block.index(' :=')
        result.append({'name':m.group(3),'private':bool(m.group(1)),'kind':m.group(2),
                       'header':block[:split],'proof':block[split:],'block':block})
    return result

def public_type(source):
    prefix='theorem '+ENDPOINT.rsplit('.',1)[1]
    start=source.index(prefix)+len(prefix)
    return source[start:source.index(' := by',start)]

def literal_type(audit):
    start=audit.index('\nexample')+len('\nexample')
    return audit[start:audit.index(' :=\n',start)]

def binder_names(telescope):
    depth=0;start=None;names=[]
    for i,c in enumerate(telescope):
        if c=='(':
            if depth==0:start=i+1
            depth+=1
        elif c==')':
            depth-=1
            if depth==0:
                text=telescope[start:i];names.extend(text.split(':',1)[0].split())
    return names

def verify(packet,review):
    packet=Path(packet);review=Path(review);records=[]
    def ck(name,ok,details=None):records.append({'name':name,'passed':bool(ok),'details':details})
    def read(n):return (packet/n).read_bytes()
    def text(n):return read(n).decode('utf-8')
    def ref(n):return (review/'reference'/n).read_bytes()
    def jref(n):return json.loads(ref(n))
    bindings=json.loads((review/'REVIEW_INPUT_BINDINGS.json').read_bytes())
    for r in bindings['candidate_files']:
        p=fingerprint(read(r['path']))
        ck('current.full_body.'+r['path'],all(p[k]==r[k] for k in p),p)
    for r in bindings['reference_files']:
        p=fingerprint((review/r['file']).read_bytes())
        ck('reference.full_body.'+r['file'],all(p[k]==r[k] for k in p),p)
    evidence=jref('ACTUAL_GIT_EVIDENCE.json');raw=evidence['raw_commit'];actual=evidence['packet']
    ck('actual.commit',raw['sha']==CANDIDATE,raw['sha'])
    ck('actual.sole_original_custody_parent',[x['sha'] for x in raw['parents']]==['aad1c7e0ab3ca841381f715a79fca25493834c59'],[x['sha'] for x in raw['parents']])
    ck('actual.whole_tree',raw['tree']['sha']=='78e3bf8f9d4d6bc9d39c9c817245b76c9467101c',raw['tree']['sha'])
    ck('actual.packet',actual['sha']=='c46ade3b9134bba6fc25374c4f92131e097378c2' and actual['truncated'] is False,actual['sha'])
    leaves={x['path']:x for x in actual['tree'] if x['type']=='blob'}
    ck('actual.twelve_leaves',len(leaves)==12,len(leaves))
    root='research/checkpoints/f86-fourteen-four-fifteenth-zero-output-qualification-source-20261225'
    expected={root+'/'+x['path']:x['git_blob_sha1'] for x in bindings['candidate_files']}
    ck('actual.exact_twelve_additions',len(evidence['changes'])==12 and all(x['status']=='added' and expected.get(x['filename'])==x['sha'] for x in evidence['changes']),len(evidence['changes']))
    for r in bindings['candidate_files']:
        x=leaves.get(r['path'],{})
        ck('actual.leaf.'+r['path'],x.get('sha')==r['git_blob_sha1'] and x.get('size')==r['bytes'] and x.get('mode')==r['mode'],x)
    ck('current.whole_read_coverage',len(evidence['current_whole_reads'])==12 and all(x['whole_exact'] for x in evidence['current_whole_reads']),{'paths':12,'unique_blobs':len({x['git_blob_sha1'] for x in evidence['current_whole_reads']})})
    old=text('original/Source.lean.txt');new=text(SOURCE);audit=text('draft/FullTypeAudit.lean.txt');first=text('original/FirstDepartureSource.lean.txt')
    manifest=json.loads(read('REPAIR_MANIFEST.json'));ops=json.loads(read('REPAIR_OPERATIONS.json'))
    ck('source.exact_current',fingerprint(new)['sha256']=='595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158' and len(new.encode())==63833,fingerprint(new))
    ck('source.exact_original',fingerprint(old)['sha256']=='e93d89917c425f31a7e2419b2b6b39417164224ec877c0c334b12238f7b330cd',fingerprint(old))
    ck('audit.exact',audit==text('original/Audit.lean.txt') and fingerprint(audit)['sha256']=='f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a',fingerprint(audit))
    oldspan='      output q i + q (i-1) + carry q (N-i) := by'
    newsp='      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by'
    ck('delta.single_operation',len(ops)==1 and ops[0]['old']==oldspan and ops[0]['replacement']==newsp and ops[0]['declaration']=='growth_identity',ops)
    ck('delta.unique_old',old.count(oldspan)==1,old.count(oldspan))
    ck('delta.unique_current',new.count(newsp)==1,new.count(newsp))
    ck('delta.full_forward',old.replace(oldspan,newsp)==new,fingerprint(new))
    ck('delta.full_inverse',new.replace(newsp,oldspan)==old,fingerprint(old))
    ck('delta.fourteen_bytes',len(new.encode())-len(old.encode())==14,14)
    ck('delta.no_newline_change',old.count('\n')==new.count('\n'),new.count('\n'))
    ck('delta.private_header_not_proof',ops[0]['private_statement_header_changed'] is True and ops[0]['proof_body_changed'] is False,ops[0])
    od=declarations(old);nd=declarations(new);oldmap={x['name']:x for x in od};newmap={x['name']:x for x in nd}
    ck('declarations.count',len(od)==len(nd)==38,len(nd))
    ck('declarations.names_and_visibility',[(x['name'],x['private'],x['kind']) for x in od]==[(x['name'],x['private'],x['kind']) for x in nd],[(x['name'],x['private'],x['kind']) for x in nd])
    for a,b in zip(od,nd):
        want=a['header'].replace('output q i','DecimalDigits.output q i') if a['name']=='growth_identity' else a['header']
        ck('header.'+a['name'],want==b['header'],fingerprint(b['header']))
        ck('proof_body.'+a['name'],a['proof']==b['proof'],fingerprint(b['proof']))
    ck('growth.is_private',oldmap['growth_identity']['private'] and newmap['growth_identity']['private'],True)
    ck('growth.exact_successful_first_block',newmap['growth_identity']['block'].strip()==next(x['block'].strip() for x in declarations(first) if x['name']=='growth_identity'),fingerprint(newmap['growth_identity']['block'].strip()))
    for label,pattern in [('imports',r'^import .+$'),('options',r'^set_option .+$'),('namespace_and_open',r'^(?:namespace|open|end) .+$')]:
        ck(label+'.unchanged',re.findall(pattern,old,re.M)==re.findall(pattern,new,re.M),re.findall(pattern,new,re.M))
    ck('identifier.no_unqualified_output',re.search(r'(?<![\w.])output\b',new) is None,'All source references to output are explicitly qualified.')
    clean=re.sub(r'/\-[\s\S]*?\-/','',new);clean=re.sub(r'--[^\n]*','',clean)
    ck('source.no_proof_escape',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',clean) is None,True)
    ck('source.strict_options_preserved','set_option autoImplicit false' in new and 'set_option Elab.async false' in new and 'set_option maxHeartbeats 8000000' in new,True)
    prior=jref('PRIOR_SOURCE_REVIEW.json');pub=jref('PRIOR_PUBLIC_TYPES.json');rootauth=jref('HISTORICAL_ROOT_SOURCE_AUTHENTICATION.json')
    st=public_type(new);lt=literal_type(audit);tel=prior['public_telescope'];names=binder_names(tel)
    ck('type.source_exact_old',st==public_type(old),fingerprint(st))
    ck('type.source_exact_prior_review',st==prior['complete_source_type']==prior['full_type'],fingerprint(st))
    ck('type.literal_exact_prior_review',lt==prior['complete_literal_audit_type']==prior['full_literal_type'],fingerprint(lt))
    ck('type.source_exact_prior_public_file',st==pub['source_type'],fingerprint(st))
    ck('type.literal_exact_prior_public_file',lt==pub['literal_audit_type'],fingerprint(lt))
    ck('type.initial_lf',st.startswith('\n') and lt.startswith('\n') and tel.startswith('\n'),True)
    ck('type.exact_telescope',st.startswith(tel) and lt.startswith(tel),fingerprint(tel))
    expected_names=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
    ck('type.seventeen_binders',names==expected_names,names)
    ck('type.fourteen_premises',len([x for x in names if x not in ['t','d','L']])==14,14)
    five='    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n'
    ck('type.original_five_implications',st[len(tel):].startswith(five) and lt[len(tel):].startswith(five),five)
    prefix='theorem '+ENDPOINT.rsplit('.',1)[1]
    ck('type.whole_public_suffix',new[new.index(prefix):]==old[old.index(prefix):],fingerprint(new[new.index(prefix):]))
    ck('type.entire_prior_conclusion',prior['entire_prior_source_conclusion'] in st,prior['retained_entire_prior_conclusion'])
    ck('type.conditional_lower_bound',st.endswith('(columnSum d L 10 = 14 → columnSum d L 14 = 4 →\n      1 ≤ columnSum d L 15)'),True)
    ck('type.audit_import',re.findall(r'^import (.+)$',audit,re.M)==[MODULE],MODULE)
    ck('type.audit_direct_endpoint_application',ENDPOINT+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit,ENDPOINT)
    ck('type.audit_print_exact',re.findall(r'^#print axioms (.+)$',audit,re.M)==[ENDPOINT],ENDPOINT)
    foundation=ref('Foundation.lean.txt').decode();basic=ref('Basic.lean.txt').decode()
    decimal_output='def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10'
    inverse_output='def output (x : Nat) (p q : State) : Nat :=\n  (x + low p) % 10 + (x + high q) % 10'
    column_header='theorem column_equation (q : Nat → Nat) (i : Nat) :\n    output q i + 10 * carry q (i + 1) = q i + carry q i'
    overflow_header='theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)\n    (hi0 : 0 < i) (hi : i < L)\n    (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 1) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =\n      q i + q (i - 1) + carry q i + carry q (L - i)'
    ck('api.decimal_output_definition',decimal_output in foundation,fingerprint(decimal_output))
    ck('api.competing_output_definition',inverse_output in basic,fingerprint(inverse_output))
    ck('api.column_equation_header',column_header+' := by' in foundation,fingerprint(column_header))
    ck('api.overflow_identity_header',overflow_header+' := by' in foundation,fingerprint(overflow_header))
    growth=newmap['growth_identity']['block']
    ck('api.correct_function_argument', 'DecimalDigits.output q i' in newmap['growth_identity']['header'] and '(q : Nat → Nat)' in newmap['growth_identity']['header'],True)
    ck('api.same_admissible_symmetry','next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg' in growth,True)
    ck('api.explicit_reflected_index','have hind : N-i+1 = N-(i-1) := by omega\n  rw [hind] at he' in growth,True)
    ck('api.column_cancellation','have hc := column_equation q i' in growth and growth.rstrip().endswith('omega'),True)
    ck('api.primary_bodies_not_new_imports',re.findall(r'^import (.+)$',new,re.M)==[PARENT],PARENT)
    ck('historical.review_schema',prior['schema']==1 and prior['status']=='PASS_UNCOMPILED',prior['status'])
    ck('historical.review_candidate',prior['candidate']['commit']=='86cf384f9b1d826dc91af1c67f653a6ce0380ab8',prior['candidate'])
    ck('historical.review_source',all(prior['source'][k]==fingerprint(old)[k] for k in ['bytes','sha256','git_blob_sha1']),prior['source'])
    ck('historical.review_audit',all(prior['audit'][k]==fingerprint(audit)[k] for k in ['bytes','sha256','git_blob_sha1']),prior['audit'])
    ck('historical.root_auth_review',rootauth['review_commit']=='6caf9f4208373ddc0690077e4d3e632161782a2f' and rootauth['candidate']==prior['candidate'],rootauth['review_commit'])
    ck('historical.root_auth_source',rootauth['source']==prior['source'] and rootauth['audit']==prior['audit'],True)
    ck('historical.root_auth_not_native',rootauth['native_acceptance'] is False and rootauth['control_approval'] is False,True)
    ck('historical.missed_collision_preserved','did not detect' in manifest['historical_review_limitation'] and 'not a retroactive success' in manifest['historical_review_limitation'],manifest['historical_review_limitation'])
    ck('historical.coverage_qualification',prior['coverage']['current_whole_bodies']==11 and prior['coverage']['inherited_whole_bodies']==83,{'old_review_coverage':94,'not_current_fresh_reads':True})
    author=json.loads(read('AUTHOR_DATA_CHECKS.json'));reproduced=(review/'AUTHOR_REPRODUCED.json').read_bytes()
    ck('author.full_report_exact',reproduced==read('AUTHOR_DATA_CHECKS.json'),fingerprint(reproduced))
    ck('author.exact_count',author['checks']==len(author['records'])==100,100)
    ck('author.all_records_pass',all(x['passed'] for x in author['records']),True)
    run=json.loads(read('original/run.json'));stages=run['stages'];log=text('original/compile.log');custody=jref('ORIGINAL_SELECTED_CUSTODY.json')
    ck('original.actual_head',run['source_commit']=='2f99f2d5389a26610820f7a2e81eee37399c4bb8',run['source_commit'])
    ck('original.run_job_attempt',custody['original']['run']==52040519477 and custody['original']['job']==160907910093 and custody['original']['attempt']==1,custody['original'])
    ck('original.four_stages',[(x['module'],x['stage'],x['returncode']) for x in stages]==[(FIRST,'compile',0),(FIRST,'official_replay',0),(FIRST,'imported_audit',0),(MODULE,'compile',1)],[(x['module'],x['stage'],x['returncode']) for x in stages])
    ck('original.failed_aggregate',run['status']=='failed' and custody['original']['aggregate']=='failure',run['status'])
    ck('original.first_only_completed_target',len(run['targets'])==1 and run['targets'][0]['module']==FIRST and run['targets'][0]['status']=='passed',[(x['module'],x['status']) for x in run['targets']])
    ck('original.failed_second_no_object',custody['failed_second_object_present'] is False and not any(MODULE.replace('.','/')+'.olean'==x['path'].split('/objects/')[-1] for x in custody['selected']),False)
    ck('original.no_admission_by_custody',custody['native_acceptance'] is False,False)
    ck('original.compile_log_matches_stage',fingerprint(log)['sha256']==stages[-1]['log_sha256']=='3dd03ec468bd0a85f8efbcd6a60dc1861d477d61a99f9aa8bb15fe735bb5fb7d',fingerprint(log))
    expected_errors=[(270,13),(270,6),(275,2),(312,18),(307,43)]
    actual_errors=[(int(a),int(b)) for a,b in re.findall(r'\.lean:(\d+):(\d+): error:',log)]
    ck('original.five_exact_error_locations',actual_errors==expected_errors,actual_errors)
    for label,needle in [('name_collision','application type mismatch\n  output q'),('nat_argument','Nat'),('downstream_unknown',"unknown identifier 'growth_identity'"),('downstream_omega','omega could not prove'),('rejected_recovery','sorryAx')]:
        ck('original.diagnostic.'+label,needle in log,needle)
    ck('original.strict_warning_gate',all('-DwarningAsError=true' in x['command'] for x in stages if x['stage']!='official_replay'),True)
    ck('original.intake_slots_closed',manifest['original_request_slots']['LOG1']=='CLOSED_NONSTRING_TOOL_RESPONSE_NO_LOG_BODY_RETAINED' and manifest['original_request_slots']['ART1']=='COMPLETE_CLOSED' and manifest['original_request_slots']['provider_reacquisition'] is False,manifest['original_request_slots'])
    selected_by_hash={x['sha256']:x for x in custody['selected']}
    for p in ['original/Source.lean.txt','original/Audit.lean.txt','original/FirstDepartureSource.lean.txt','original/compile.log','original/run.json']:
        f=fingerprint(read(p));s=selected_by_hash.get(f['sha256'],{})
        ck('original.selected_join.'+p,all(s.get(k)==f[k] for k in ['bytes','sha256','git_blob_sha1']),s)
    accepted=jref('OPERATIVE54_ACCEPTED_IMPORTS.json');closure=jref('OPERATIVE54_EXACT_SOURCE_CLOSURE.json');oldclosure=jref('PRIOR_EXACT_SOURCE_CLOSURE.json')
    imports=accepted['imports'];modules=[x['module'] for x in imports];by_module={x['module']:x for x in imports}
    ck('scope.exact_54_unique',len(imports)==len(set(modules))==54,54)
    ck('scope.native_original_retained_54',run['accepted_import_count']==54 and len(run['accepted_import_snapshot'])==54 and len(run['accepted_import_links'])==54 and custody['native_retained_input_count']==54,54)
    ck('scope.no_first_or_fifth_input',FIRST not in modules and not any(x.endswith('.OuterElevenTenEightSeventeenFourteenFifthColumn') or 'FifthColumnSupport' in x for x in modules),True)
    graph={x['module']:x['imports'] for x in imports};graph[MODULE]=[PARENT]
    ck('scope.accepted_graph_exact',closure['accepted_graph']=={x['module']:x['imports'] for x in imports},True)
    ck('scope.current_direct_parent',PARENT in modules and graph[MODULE]==[PARENT],PARENT)
    ck('scope.single_consumer_graph',len(graph)==55,55)
    project=sum(x.startswith('P196.') for v in graph.values() for x in v);standard=sum(not x.startswith('P196.') for v in graph.values() for x in v)
    ck('scope.exact_edges',project==91 and standard==5,{'project':project,'Std':standard})
    ck('scope.no_missing_project_node',all(x in graph for v in graph.values() for x in v if x.startswith('P196.')),True)
    ck('scope.only_std_external',{x for v in graph.values() for x in v if not x.startswith('P196.')}=={'Std'},True)
    ck('scope.old_topology_exact',graph==oldclosure['graph'],True)
    ck('scope.historical_51_plus_3',oldclosure['accepted_inputs']==51 and oldclosure['pending_inputs']==3 and oldclosure['new_modules']==1,{'accepted':51,'historically_pending':3,'new':1})
    ck('scope.current_54_only_qualification',closure['accepted_inputs']==54 and closure['pending_inputs']==0 and manifest['next_native_scope']['accepted_input_objects']==54,{'accepted':54,'pending':0,'new':1})
    ck('scope.no_first_rerun_or_dependency',manifest['next_native_scope']['successful_first_departure_is_not_an_import'] is True and manifest['next_native_scope']['previous_successful_first_is_not_to_be_reexecuted'] is True and FIRST not in graph,True)
    pending=set(graph);order=[]
    while pending:
        available=sorted(x for x in pending if all(y not in pending for y in graph[x]))
        if not available:break
        order.extend(available);pending.difference_update(available)
    ck('scope.acyclic_complete',not pending and len(order)==55,order)
    reached=set();frontier=[MODULE]
    while frontier:
        m=frontier.pop()
        if m in reached:continue
        reached.add(m);frontier.extend(x for x in graph[m] if x.startswith('P196.'))
    ck('scope.all_54_accepted_reachable',reached==set(graph),sorted(reached))
    snapshot=run['accepted_import_snapshot'];links=run['accepted_import_links']
    for x in imports:
        m=x['module'];objpath=m.replace('.','/')+'.olean'
        ck('provider.imports.'+m,run['source_graph'].get(m)==x['imports'] and closure['accepted_graph'][m]==x['imports'],x['imports'])
        ck('provider.source_descriptor.'+m,isinstance(x['source']['bytes'],int) and x['source']['bytes']>0 and bool(re.fullmatch('[0-9a-f]{64}',x['source']['sha256'])),x['source'])
        ck('provider.object_original_snapshot.'+m,snapshot.get(objpath)==x['object']['sha256'] and x['object']['bytes']>0,x['object'])
        ck('provider.original_link.'+m,links.get(objpath,{}).get('object_sha256')==x['object']['sha256'],links.get(objpath))
        ck('provider.actual_acceptance_record.'+m,isinstance(x.get('original_acceptance'),dict) and bool(x['original_acceptance']),fingerprint(json.dumps(x['original_acceptance'],sort_keys=True,ensure_ascii=False)))
    post=run['failure_postcheck']
    ck('provider.failure_postcheck_all_54',post['status']=='passed' and post['accepted_import_count']==post['actual_link_count']==54 and post['failures']==[],post)
    ck('provider.manifest_original_custody',fingerprint(ref('OPERATIVE54_ACCEPTED_IMPORTS.json'))['sha256'] in selected_by_hash,True)
    for label,module in [('Foundation.lean.txt','P196.Foundations.LychrelDigitSums'),('Basic.lean.txt','P196.Actual196NongrowthAdjacency.Basic'),('ACCEPTED_FIFTEENTH_SOURCE.lean.txt',PARENT)]:
        f=fingerprint(ref(label));r=by_module[module]['source']
        ck('provider.fresh_whole_primary.'+module,f['bytes']==r['bytes'] and f['sha256']==r['sha256'],f)
    admission=jref('ACCEPTED_FIFTEENTH_ADMISSION.json');target=admission['targets'][0];ps=ref('ACCEPTED_FIFTEENTH_SOURCE.lean.txt').decode()
    ck('parent.genuine_admission',admission['status']=='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION' and admission['accepted_modules']==admission['accepted_endpoints']==1 and admission['branch_closure_count_after']==54,{'status':admission['status'],'closure':admission['branch_closure_count_after']})
    ck('parent.exact_identity',target['module']==PARENT and target['source_sha256']==fingerprint(ps)['sha256'],PARENT)
    ck('parent.source_provider_whole',all(target['source'][k]==fingerprint(ps)[k] for k in ['bytes','sha256','git_blob_sha1']),target['source'])
    ck('parent.object_descriptor_exact',target['object']['sha256']==by_module[PARENT]['object']['sha256'] and target['object']['bytes']==by_module[PARENT]['object']['bytes'],target['object'])
    ck('parent.direct_imports_exact',re.findall(r'^import (.+)$',ps,re.M)==by_module[PARENT]['imports']==target['source_imports'],target['source_imports'])
    ck('parent.source_type_retained',target['complete_source_type'].split(' :\n',1)[0]==tel.rsplit(' :\n',1)[0],True)
    ck('same_history.incoming_witness_proof_unchanged',newmap['actual_incoming_zero_bound']['proof']==oldmap['actual_incoming_zero_bound']['proof'],fingerprint(newmap['actual_incoming_zero_bound']['proof']))
    ck('same_history.future_witness_proof_unchanged',newmap['actual_growing_data']['proof']==oldmap['actual_growing_data']['proof'],fingerprint(newmap['actual_growing_data']['proof']))
    ck('same_history.zero_matched_transfer_unchanged',newmap['matched_zero_step']['proof']==oldmap['matched_zero_step']['proof'],fingerprint(newmap['matched_zero_step']['proof']))
    ck('same_history.no_new_public_premises',public_type(new)==public_type(old) and literal_type(audit)==prior['complete_literal_audit_type'],True)
    failed=[x for x in records if not x['passed']]
    return {'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DATA' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA',
        'candidate_commit':CANDIDATE,'checks':len(records),'failed':len(failed),'records':records,
        'failed_records':failed,'source':fingerprint(new),'audit':fingerprint(audit),
        'type_bindings':{'complete_source_type':fingerprint(st),'complete_literal_audit_type':fingerprint(lt),'public_telescope':fingerprint(tel)},
        'closure':{'accepted_inputs':54,'pending_inputs':0,'new_modules':1,'endpoints':1,'total_nodes':55,'project_edges':91,'standard_edges':5},
        'author_records':100,'native_execution':False,'model_execution':False,'original_endpoint_calls':0,'ref_updates':0}
