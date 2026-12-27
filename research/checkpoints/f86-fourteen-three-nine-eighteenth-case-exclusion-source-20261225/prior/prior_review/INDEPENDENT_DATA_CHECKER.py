#!/usr/bin/env python3
"""Independent source/type/provenance DATA inspection; no Lean or model execution."""
import hashlib,json,re

def fingerprint(raw):
    if isinstance(raw,str):raw=raw.encode('utf8')
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}

def tree_hash(entries):
    raw=b''.join((('40000' if x['type']=='tree' else x['mode'])+' '+x['path']).encode()+b'\0'+bytes.fromhex(x['sha']) for x in sorted(entries,key=lambda x:(x['path']+('/' if x['type']=='tree' else '')).encode()))
    return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def declarations(s):
    hits=list(re.finditer(r'^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)',s,re.M));out={}
    for i,m in enumerate(hits):
        body=s[m.start():hits[i+1].start() if i+1<len(hits) else len(s)].rstrip()+'\n'
        if '\n#print axioms' in body:body=body.split('\n#print axioms')[0].rstrip()+'\n'
        out[m.group(1)]=body
    return out

def verify(data):
    files=data['files'];git=data['git'];checks=[]
    def ck(name,value):checks.append({'check':name,'passed':bool(value)})
    def j(n):return json.loads(files[n])
    def ident(label,body,expected):
        a=fingerprint(body)
        for k in ('bytes','sha256','git_blob_sha1','mode'):
            if k in expected:ck(label+':'+k,a[k]==expected[k])
    commit=git['RAW_COMMIT'];tree=git['RAW_TREE']
    ck('actual_candidate',commit['sha']=='3d7608206cec5c4989f445c2ad6d47128b332f78')
    ck('actual_parent',[x['sha'] for x in commit['parents']]==['917ff58e383d9d813633401afdb558680c36b4ab'])
    ck('actual_tree',commit['tree']['sha']=='3935688ac4a63189b44791f0c204c2e5fa17a672')
    ck('raw_packet_complete',tree['sha']=='333893af125e380161de5e0aa2be530460dc0654' and tree['truncated'] is False)
    leaves=[r for r in tree['tree'] if r['type']=='blob'];byname={r['path']:r for r in leaves}
    ck('actual69_paths',len(leaves)==69 and set(byname)==set(files))
    ck('actual2353592_bytes',sum(r['size'] for r in leaves)==2353592)
    ck('actual80_recursive_entries',len(tree['tree'])==80)
    for n in sorted(files):
        r=byname[n];a=fingerprint(files[n]);ck('whole_utf8:'+n,isinstance(files[n],str))
        ck('whole_git:'+n,a['git_blob_sha1']==r['sha']);ck('whole_bytes:'+n,a['bytes']==r['size']);ck('whole_mode:'+n,r['mode']=='100644')
    for path,wanted in [('',tree['sha'])]+[(r['path'],r['sha']) for r in tree['tree'] if r['type']=='tree']:
        prefix=path+'/' if path else ''
        entries=[dict(r,path=r['path'][len(prefix):]) for r in tree['tree'] if r['path'].startswith(prefix) and '/' not in r['path'][len(prefix):]]
        ck('actual_git_directory:'+path,tree_hash(entries)==wanted)
    for n in ['ROOT_TREE','RESEARCH_TREE','CHECKPOINTS_TREE']:ck('path_spine_hash:'+n,tree_hash(git[n]['tree'])==git[n]['sha'])
    ck('root_spine',git['ROOT_TREE']['sha']==commit['tree']['sha'])
    ck('research_spine',next(r for r in git['ROOT_TREE']['tree'] if r['path']=='research')['sha']==git['RESEARCH_TREE']['sha'])
    ck('checkpoints_spine',next(r for r in git['RESEARCH_TREE']['tree'] if r['path']=='checkpoints')['sha']==git['CHECKPOINTS_TREE']['sha'])
    ck('packet_path_spine',next(r for r in git['CHECKPOINTS_TREE']['tree'] if r['path']=='f86-fourteen-three-fifteenth-nine-seventeenth-source-20261225')['sha']==tree['sha'])
    delta=git['DELTA'];prefix='research/checkpoints/f86-fourteen-three-fifteenth-nine-seventeenth-source-20261225/'
    ck('exact64_additions',len(delta['files'])==64);ck('sole_early_delta',delta['ahead_by']==1 and delta['behind_by']==0)
    for r in delta['files']:ck('exact_added:'+r['filename'],r['status']=='added' and r['filename'].startswith(prefix) and r['filename'][len(prefix):] in files)
    for name,excluded in [('BODY_BINDINGS.json',{'BODY_BINDINGS.json','SOURCE_MANIFEST.json'}),('SOURCE_MANIFEST.json',{'SOURCE_MANIFEST.json'})]:
        m=j(name);ck('exact_exclusions:'+name,set(m['excluded'])==excluded)
        ck('unique_manifest_rows:'+name,len(m['rows'])==len({r['file'] for r in m['rows']}))
        ck('complete_manifest_set:'+name,{r['file'] for r in m['rows']}==set(files)-excluded)
        for r in m['rows']:ident('manifest:'+name+':'+r['file'],files[r['file']],r)
    recipe=j('AUTHOR_DATA_INPUT_RECIPE.json')
    ck('recipe_data_only',recipe['execution']=='PURE_DATA_ONLY' and recipe['ordered_paths'] is True)
    ck('recipe65_inputs',len(recipe['rows'])==65 and len({r['file'] for r in recipe['rows']})==65)
    ck('recipe_exact_coverage',{r['file'] for r in recipe['rows']}==set(files)-{'AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json'})
    for r in recipe['rows']:ident('recipe:'+r['file'],files[r['file']],r)
    author=json.loads(data['author_reproduced']);expected=j('AUTHOR_DATA_CHECKS.json')
    ck('author1207_pass',author['check_count']==len(author['checks'])==1207 and author['failed']==[] and all(r['pass'] is True for r in author['checks']))
    ck('entire_author_report_exact',data['author_reproduced']==files['AUTHOR_DATA_CHECKS.json'] and author==expected)
    for k,v in author['execution'].items():ck('author_zero_execution:'+k,v==0)
    typ=j('PUBLIC_TYPES.json');old=j('reference/Prior_PUBLIC_TYPES.json');contract=j('ENDPOINT_CONTRACT.json');scope=j('SOURCE_SCOPE.json')
    source=files[typ['source']['file']];audit=files[typ['audit']['file']]
    prior=files['reference/Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt'];prioraudit=files['reference/Prior_FullTypeAudit.lean.txt']
    endpoint=typ['endpoint'].split('.')[-1];oldendpoint=old['endpoint'].split('.')[-1]
    ck('one_current_public_theorem',len(re.findall(r'^theorem ',source,re.M))==1)
    ck('one_literal_audit_example',len(re.findall(r'^example\b',audit,re.M))==1)
    st=source.split('theorem '+endpoint,1)[1].split(' := by\n',1)[0];at=audit.split('example',1)[1].split(' := by\n',1)[0]
    ost=prior.split('theorem '+oldendpoint,1)[1].split(' := by\n',1)[0];oat=prioraudit.split('example',1)[1].split(' := by\n',1)[0]
    ident('current_source',source,typ['source']);ident('current_audit',audit,typ['audit']);ident('prior_source',prior,old['source']);ident('prior_audit',prioraudit,old['audit'])
    for label,a,b in [('current_source_type',st,typ['complete_source_type']),('current_audit_type',at,typ['complete_literal_audit_type']),('prior_source_type',ost,old['complete_source_type']),('prior_audit_type',oat,old['complete_literal_audit_type'])]:ck(label,a==b);ck(label+'_initial_LF',a.startswith('\n'))
    for k in ['module','endpoint','source','audit','original_binders','original_premises','conclusion_implications','complete_source_type','complete_literal_audit_type']:ck('contract_exact:'+k,contract[k]==typ[k])
    telescope=st.split(' :\n',1)[0];ot=ost.split(' :\n',1)[0];names=re.findall(r'\(([A-Za-z][A-Za-z0-9]*)\s*:',telescope)
    ck('original17_telescope_names',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
    ck('original14_premise_names',len([n for n in names if n.startswith('h')])==14)
    ck('source_telescope_byte_exact',telescope==ot);ck('audit_telescope_byte_exact',at.split(' :\n',1)[0]==ot)
    delimiter='columnSum d L 9 = 17 →\n'
    def extend(t):
        a,b=t.split(delimiter);return a+delimiter+'    (\n'+b+'\n    ) ∧\n'+typ['new_appendix']
    ck('entire_prior_source_conclusion_retained',st==extend(ost));ck('entire_prior_literal_conclusion_retained',at==extend(oat))
    ck('exact_original_five_outer_implications',st.split(delimiter)[0]==ost.split(delimiter)[0] and all(s in st.split(delimiter)[0]+delimiter for s in ['columnSum d L 4 = 9 →','columnSum d L 5 = 8 →','columnSum d L 7 = 4 →','columnSum d L 8 = 9 →','columnSum d L 9 = 17 →']))
    ck('public17_14_five_metadata',(typ['original_binders'],typ['original_premises'],typ['conclusion_implications'])==(17,14,5))
    ck('conditional_trigger_no_added_premises',typ['new_appendix'].startswith('    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →'))
    ck('source_import_exact',re.findall(r'^import (.+)$',source,re.M)==[old['module']]);ck('audit_import_exact',re.findall(r'^import (.+)$',audit,re.M)==[typ['module']])
    ck('audit_all_original_arguments',('  exact '+typ['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree') in audit)
    ck('audit_no_redundant_intro','intro t ht d L' not in audit)
    for word in ['sorry','admit','native_decide','axiom','unsafe']:
        ck('source_no_escape:'+word,re.search(r'\b'+word+r'\b',source) is None);ck('audit_no_escape:'+word,re.search(r'\b'+word+r'\b',audit) is None)
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000']:
        ck('source_option:'+option,option in source);ck('audit_option:'+option,option in audit)
    ck('no_linter_suppression',re.search(r'set_option\s+linter',source) is None)
    ck('source_axiom_output',source.count('#print axioms '+endpoint)==1);ck('audit_axiom_output',audit.count('#print axioms '+typ['endpoint'])==1)
    decls=declarations(source);olddecls=declarations(prior);composition=j('SOURCE_COMPOSITION.json')
    ck('36_declarations',len(decls)==composition['total_theorem_headers']==36)
    ck('20_exact_private_copies',len(composition['exact_copies'])==composition['exact_copy_count']==20)
    copied=set()
    for r in composition['exact_copies']:
        before=declarations(files[r['provider_file']])[r['name']];copied.add(r['name'])
        ck('complete_exact_copy:'+r['name'],decls[r['name']]==before);ident('copy_span:'+r['name'],before,r['declaration'])
        ck('copy_is_private:'+r['name'],decls[r['name']].startswith('private theorem '))
    adapt=composition['adapted_declaration'];before=olddecls[adapt['name']];after=decls[adapt['name']]
    ident('adapted_before',before,adapt['before']);ident('adapted_after',after,adapt['after'])
    ck('two_exact_witness_extensions',len(adapt['groups'])==2);forward=before;inverse=after
    for i,g in enumerate(adapt['groups']):
        ck('unique_forward:'+str(i),forward.count(g['before'])==1);forward=forward.replace(g['before'],g['after'],1)
    for i,g in enumerate(reversed(adapt['groups'])):
        ck('unique_inverse:'+str(i),inverse.count(g['after'])==1);inverse=inverse.replace(g['after'],g['before'],1)
    ck('whole_adapted_forward',forward==after);ck('whole_adapted_inverse',inverse==before)
    ck('15_new_declarations',len(composition['new_declarations'])==composition['new_declaration_count']==15)
    ck('complete_decl_partition',copied|{adapt['name']}|set(composition['new_declarations'])==set(decls))
    ck('same_p_w_P1_projection','hPU, hP0, hP1, hSeed' in after and 'columnSum p W 0 = 10 ∧ columnSum p W 1 = 6 ∧' in after)
    for part in ['IncomingPrefix','ActualFuture','RowAndScalar','FutureLemmas','IncomingContinuation','NewPublicProof']:ck('retained_source_part:'+part,files['author_build/'+part+'.lean.part'] in source)
    apis=j('API_BINDINGS.json');ck('10_API_headers',len(apis['headers'])==apis['count']==10)
    for a in apis['headers']:
        body=files[a['provider_file']];header=a['header'];start=body.find(header)
        ck('API_unique_header:'+a['name'],body.count(header)==1 and header.startswith('theorem '+a['name']))
        ck('API_UTF8_offset:'+a['name'],len(body[:start].encode())==a['provider_utf8_start'])
        ident('API_provider:'+a['name'],body,a['provider_identity']);ident('API_header:'+a['name'],header,a['header_identity'])
        ck('API_actual_provider:'+a['name'],a['provider_file']==('reference/Profiles.lean.txt' if a['name']=='canonical_three_nongrowth_small' else 'reference/Foundation.lean.txt'))
    graph=j('EXACT_SOURCE_CLOSURE.json');oldgraph=j('reference/Prior_EXACT_SOURCE_CLOSURE.json');inputs=j('INPUT_BINDINGS.json')
    ck('source_freeze54_3_1',graph['accepted_inputs']==54 and graph['pending_dependencies']==3 and graph['new_modules']==graph['endpoints']==1)
    ck('58_95_5',(graph['total_nodes'],graph['project_edges'],graph['standard_edges'])==(58,95,5))
    ck('whole_old_graph_exact',graph['graph'][:-1]==oldgraph['graph']);ck('one_new_import_edge',graph['graph'][-1]==[typ['module'],[old['module']]])
    ck('all54_provider_records_unchanged',graph['accepted_records']==oldgraph['accepted_records']==inputs['accepted_records'])
    ck('accepted_graph_unchanged',graph['accepted_graph']==oldgraph['accepted_graph'])
    ck('original_modes_nulls_preserved',inputs['provider_descriptors_unchanged'] is True and inputs['original_modes_and_null_fields_preserved'] is True)
    bymodule=dict(graph['graph']);ck('58_unique_nodes',len(bymodule)==len(graph['graph'])==58);pe=se=0
    for module,imports in graph['graph']:
        ck('no_duplicate_import:'+module,len(imports)==len(set(imports)))
        for dep in imports:
            if dep.startswith('P196.'):pe+=1;ck('resolved_project_edge:'+module+'->'+dep,dep in bymodule)
            else:se+=1;ck('exact_standard_edge:'+module+'->'+dep,dep=='Std' or dep.startswith('Std.'))
    ck('computed95_project5_std',pe==95 and se==5);seen=set()
    for module in graph['topological_order']:
        ck('topological_unique:'+module,module in bymodule and module not in seen)
        for dep in bymodule[module]:
            if dep.startswith('P196.'):ck('dependency_before:'+module+'->'+dep,dep in seen)
        seen.add(module)
    ck('topological_complete',seen==set(bymodule));reached=set()
    def walk(m):
        if m in reached:return
        reached.add(m)
        for dep in bymodule[m]:
            if dep.startswith('P196.'):walk(dep)
    walk(typ['module']);ck('full_transitive_cone',reached==set(bymodule))
    for i,r in enumerate(graph['accepted_records']):
        ck('accepted_record:'+r['module'],r==oldgraph['accepted_records'][i]);ck('accepted_graph_imports:'+r['module'],r['imports']==bymodule[r['module']])
        for kind in ['source','object']:ck('accepted_digest:'+r['module']+':'+kind,re.fullmatch('[0-9a-f]{64}',r[kind]['sha256']) is not None)
    for n in inputs['accepted_source_bodies_read_in_this_preparation']:
        f=fingerprint(files[n]);matches=[r for r in graph['accepted_records'] if r['source']['sha256']==f['sha256'] and r['source']['bytes']==f['bytes']]
        ck('whole_accepted_source:'+n,len(matches)==1)
    pending=j('PENDING_DEPENDENCIES.json');ck('three_pending_exact',len(pending['pending'])==pending['count']==3 and pending['pending']==graph['pending_targets'])
    for r in pending['pending']:
        ident('pending_source:'+r['module'],files[r['source_file']],r['source']);ident('pending_audit:'+r['module'],files[r['audit_file']],r['audit']);ck('pending_graph_module:'+r['module'],r['module'] in bymodule)
    rev=j('authority/PriorThreeFifteenth_INDEPENDENT_SOURCE_REVIEW.json')
    ck('genuine_a42_review',rev['schema']==1 and rev['status']=='PASS_UNCOMPILED' and rev['candidate']['commit']=='a42a05cb5db71675306a6ff5761b034103b013a8')
    ck('genuine_prior_whole_source_type',rev['complete_source_type']==ost);ck('genuine_prior_whole_audit_type',rev['complete_literal_audit_type']==oat)
    ck('genuine_prior_source',rev['source']['sha256']==old['source']['sha256']);ck('genuine_prior_audit',rev['audit']['sha256']==old['audit']['sha256'])
    origin=data['prior_genuine'];op=fingerprint(origin)
    ck('actual_genuine_prior_bytes',op['bytes']==33951)
    ck('actual_genuine_prior_sha256',op['sha256']=='16e54dc2edfd10f5f0531fa659ad4d10304846318772c367cc1633fff4f4c9d8')
    ck('actual_genuine_prior_git',op['git_blob_sha1']=='a13a24a81ce880bb6850aa0be330f8f2d68eebad')
    ck('qualified_copy_exact_one_extra_LF',files['authority/PriorThreeFifteenth_INDEPENDENT_SOURCE_REVIEW.json']==origin+'\n')
    ck('qualified_copy_exact_JSON_value',rev==json.loads(origin))
    prior_origin_pins={
      'Prior_SOURCE_SCOPE.json':'1e1ac476eda6f42e77e192e3d6d686064a95e2bae2e1973e6023f6f87cb16fdc',
      'Prior_SOURCE_MANIFEST.json':'99684307477ac340ffc8458358ae0bb39a2d7ca83c81c5b830d6ab9bd7a6e4c1',
      'Prior_SOURCE_COMPOSITION.json':'3abb5566264cfc8bf806ed94de2b961ac67f0b5399821ff48b5d681b6061ecc8',
      'Prior_PUBLIC_TYPES.json':'cdc4ad302e3c800bd59af7f63df8f7311116f489c2aacd979848972bd4453641',
      'Prior_PENDING_DEPENDENCIES.json':'7d179ede6f65a7222cc11f89f6a744f0bd0ae09acd591d8018cc34b8d977d7a9',
      'Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt':'01a172da73651cb0c20323bd90444a4860cc02bf207a024b04afec37542a0c87',
      'Prior_INPUT_BINDINGS.json':'682465debfb0fe5a0d3d3d116e5127ab90fe592e66e1f006e85ae3ccdd401505',
      'Prior_FullTypeAudit.lean.txt':'fac8b0dc1cfa1d6354b265c70a0678523f232f3e100fb310b9293479f7bdda9b',
      'Prior_EXACT_SOURCE_CLOSURE.json':'348e0942f4d190569a3e85906d1dfc2123ad66611f10dadb38219be79c170af6',
      'Prior_EARLY_SOURCE_READBACK.json':'10123e61fd4b7a4805b8ab9576ca0c4db6d36ff35026a5dc88ad5e7dcfd6be06',
      'Prior_API_BINDINGS.json':'3dc255530070560adc8caf4a97e9e825724a22969155159829649318b2abdd84'}
    for n,wanted in prior_origin_pins.items():ck('genuine_prior_complete_body:'+n,fingerprint(files['reference/'+n])['sha256']==wanted)
    qualification=j('NATIVE_STATUS_QUALIFICATION.json')
    ck('freeze_labels_remain_pending',qualification['accepted_inputs']==54 and qualification['pending_dependencies']==3 and qualification['historical_bodies_unchanged'] is True)
    ck('current_object_absent',graph['current_target']['object'] is None and graph['current_target']['native_admission'] is None)
    claim=j('authority/SOURCE_OWNERSHIP.json')
    ck('exact_issued_root_source_task',claim=={'taskId':'p196-r64-fourteen-three-fifteenth-nine-seventeenth-source','agentNumber':64,'owner':'bowen','fence':1,'expiresAt':1798328915505,'status':'active','resultEventId':None,'updatedAt':1798328015505})
    ck('source_only_scope',scope['status']=='SOURCE_ONLY_UNCOMPILED' and scope['exact_source_scope']=={'new_modules':1,'endpoints':1})
    ck('no_added_public_premise',scope['new_public_premises']==0 and scope['complete_prior_conclusion_preserved'] is True)
    for k in ['model_executions','native_executions','original_acquisitions','ref_mutations']:ck('scope_no_execution:'+k,scope[k]==0)
    markers={
      'same_actual_future':('actual_growing_data','have hsmall := canonical_three_nongrowth_small'),
      'reflected_index':('row_high','N - 1 - i = N - (i + 1)'),
      'growth_width':('row_grow','(hi : i + 1 < N)'),
      'zero_prefix_same_q':('future_prefix_zero','nextColumns q L 13 = 0'),
      'Q14_sixteen_contradiction':('future_excludes_sixteen','have hC14 : C 14 = 15'),
      'B_C_lowcuts':('future_zero_pair','have hCl14 : carry C 14 = 0'),
      'Q16_actual_bound':('future_sixteenth_nine','have hq9 : q 16 = 9'),
      'next_Q_bit_zero':('future_sixteenth_nine','have hqh17 : carry q (L - 17) = 0'),
      'Q17_actual_lower':('future_seventeenth_range','have hqlo : 5 ≤ q 17'),
      'Q17_actual_upper':('future_seventeenth_range','have hqhi : q 17 ≤ 8'),
      'same_P16_eight':('incoming_nine_bound','have hP16 : P 16 = 8'),
      'internal_W19':('incoming_nine_bound','have hW19 : 19 ≤ W'),
      'P1_same_witness_width':('incoming_nine_bound','have hs : P 1 = P 16'),
      'W19_before_P18':('incoming_nine_bound','have emit18 : U 18'),
      'whole_old_conclusion':(endpoint,'refine ⟨hOld, ?_⟩'),
      'actual_canonical_P':(endpoint,'NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp'),
      'derived_L20':(endpoint,'have hL20 : 20 ≤ L := by omega'),
      'reject_U17_nine':(endpoint,'have ht18bound : T (columnSum d L) L 18 ≤ 4'),
      'conditional_final_correlated_cut':(endpoint,'hQ17eq⟩')}
    for label,(name,token) in markers.items():ck('reviewed_proof_join:'+label,token in decls[name])
    ck('W19_precedes_emit18',decls['incoming_nine_bound'].index('have hW19')<decls['incoming_nine_bound'].index('have emit18'))
    ck('future_small_bound_same_history','actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal' in decls[endpoint])
    ck('no_generic_induction_reauthored',composition['no_generic_tail_induction_duplicated'] is True)
    failed=[c for c in checks if not c['passed']]
    return {'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA','candidate':commit['sha'],'check_count':len(checks),'failed':failed,'checks':checks,'execution':{'Lean':0,'models':0,'controllers':0,'helpers':0,'original_acquisitions':0,'ref_mutations':0},'qualification':'Complete static source/type/API/provenance inspection and manual mathematical review; no elaboration, kernel acceptance, finite-model evaluation or native execution.'}
