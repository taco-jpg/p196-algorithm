"""Bounded text/hash/Git/receipt review only. Does not execute project code."""
from pathlib import Path
import hashlib, json, re, difflib

CANDIDATE = '8e3e37b5dac881c40c34d7fa38b398f17c3b6fc7'
ROOT = 'research/checkpoints/f86-eight18-fourteenth-equalities-source-20261225'
PARENT = '0fc34613ca3976f04d8abe8151bc84bba21d8288'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport'
ENDPOINT = MODULE + '.actual196_0001000_ten_eight_eighteen_fourteenth_support'

def fingerprint(value):
    b = value.encode('utf-8') if isinstance(value,str) else value
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def tree_from_rows(rows):
    root={}
    for r in rows:
        node=root
        parts=r['path'].split('/')
        for p in parts[:-1]: node=node.setdefault(p,{})
        node[parts[-1]]=(r['mode'],r['sha'])
    trees={}
    def rec(node,path):
        entries=[]
        for name,val in node.items():
            if isinstance(val,dict): entries.append((name,'40000',rec(val,path+'/'+name if path else name),True))
            else: entries.append((name,val[0],val[1],False))
        raw=b''.join(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha)
                     for name,mode,sha,isdir in sorted(entries,key=lambda r:(r[0]+('/' if r[3] else '')).encode()))
        sha=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest();trees[path]=sha
        return sha
    return rec(root,''),trees

def declarations(source):
    starts=list(re.finditer(r'^(?:private )?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_]+)',source,re.M))
    out={}
    for i,m in enumerate(starts):
        block=source[m.start():starts[i+1].start() if i+1<len(starts) else len(source)]
        out[m.group(1)]={'block':block,'header':block.split(' :=',1)[0], 'line':source[:m.start()].count('\n')+1}
    return out

def verify(current_dir,inputs_dir):
    current_dir,inputs_dir=Path(current_dir),Path(inputs_dir)
    files={p.relative_to(current_dir).as_posix():p.read_text(encoding='utf-8') for p in sorted(current_dir.rglob('*')) if p.is_file()}
    checks=[]
    def ck(key,condition,evidence=None):
        checks.append({'id':key,'pass':bool(condition),'evidence':evidence})
    def view(value):
        return {'complete_text_fingerprint':fingerprint(value)} if isinstance(value,str) and len(value)>240 else value
    def eq(key,a,b): ck(key,a==b,{'actual':view(a),'expected':view(b)})
    actual=json.loads((inputs_dir/'ACTUAL_GIT_IDENTITIES.json').read_text())
    prior_body=(inputs_dir/'GENUINE_PRIOR_SOURCE_REVIEW.json').read_text();prior=json.loads(prior_body)
    closure_body=(inputs_dir/'PRIOR_EXACT_SOURCE_CLOSURE.json').read_text();closure=json.loads(closure_body)
    accepted_body=(inputs_dir/'ACCEPTED_INPUTS49.json').read_text();accepted=json.loads(accepted_body)
    rows=[r for r in actual['packet']['tree'] if r['type']=='blob'];by_path={r['path']:r for r in rows}
    eq('candidate.sha',actual['candidate']['sha'],CANDIDATE)
    eq('candidate.tree',actual['candidate']['tree']['sha'],'b57ef0c9cb2b5ac1031659e780f4eed27eebb27a')
    eq('candidate.sole_parent',[p['sha'] for p in actual['candidate']['parents']],[PARENT])
    eq('candidate.packet',actual['packet']['sha'],'394ae54b1a6560c4b22ff09f00e40ad54376674e')
    eq('candidate.untruncated',actual['packet']['truncated'],False)
    eq('candidate.leaves',len(rows),11)
    eq('candidate.exact_paths',sorted(files),sorted(by_path))
    for path in sorted(files):
        f=fingerprint(files[path]);r=by_path[path]
        eq('current.bytes:'+path,f['bytes'],r['size'])
        eq('current.git:'+path,f['git_blob_sha1'],r['sha'])
        eq('current.mode:'+path,r['mode'],'100644')
        remote=next(q for q in actual['whole_reads'] if q['path']==path)
        eq('remote.sha:'+path,f['sha256'],remote['sha256'])
        eq('remote.bytes:'+path,f['bytes'],remote['bytes'])
    tree,trees=tree_from_rows(rows);eq('git.reconstructed_packet',tree,actual['packet']['sha'])
    for r in actual['packet']['tree']:
        if r['type']=='tree':eq('git.subtree:'+r['path'],trees[r['path']],r['sha'])
    spine=[('current_root','research','current_research'),('current_research','checkpoints','current_checkpoints')]
    for a,p,b in spine:eq('git.spine:'+p,next(x['sha'] for x in actual[a]['tree'] if x['path']==p),actual[b]['sha'])
    eq('git.spine:packet',next(x['sha'] for x in actual['current_checkpoints']['tree'] if x['path']==ROOT.split('/')[-1]),tree)
    for c in actual['outside']:ck('git.outside:'+c['level'],c['pass'] and len(c['changed'])==1 and not c['removed'],c)
    base_rows={r['path']:r for r in actual['baseline_packet']['tree'] if r['type']=='blob'}
    prior_loc='source_authorities/FourteenthJoint/INDEPENDENT_SOURCE_REVIEW.json'
    for path,body in [(prior_loc,prior_body),('accepted_imports.json',accepted_body),('EXACT_SOURCE_CLOSURE.json',closure_body)]:
        fp=fingerprint(body);eq('prior.git:'+path,fp['git_blob_sha1'],base_rows[path]['sha']);eq('prior.bytes:'+path,fp['bytes'],base_rows[path]['size'])
    eq('prior.genuine.bytes',fingerprint(prior_body)['bytes'],33826)
    eq('prior.genuine.sha',fingerprint(prior_body)['sha256'],'f96c5bd854c37575004ca6aa49d26fe42cea42afc591e48da868e4c298705134')
    eq('prior.status',prior['status'],'PASS_UNCOMPILED');eq('prior.candidate',prior['candidate_commit'],'fc1cffbc22dd89ac12d6555258fbcdabf0d01dcb')
    eq('prior.static_count',prior['static_verification']['check_count'],513)
    p=json.loads(files['PUBLIC_TYPES.json']);m=json.loads(files['REPAIR_MANIFEST.json']);status=json.loads(files['STATUS.json'])
    source=files[p['source']['file']];old=files['original_source/FourteenthSupport.lean.txt'];audit=files[p['audit']['file']]
    for label,body,descriptor in [('new',source,p['source']),('old',old,m['source_before']),('audit',audit,p['audit'])]:
        for k,v in fingerprint(body).items():eq('source_pin:'+label+':'+k,v,descriptor[k])
    eq('source.new_digest',fingerprint(source)['sha256'],'d5ed2580d0b82318811dcabe5a0dabbc65529d5103263541a77dc2244a3f7c11')
    for k in ['bytes','sha256','git_blob_sha1','mode']:
        eq('prior.source_join:'+k,fingerprint(old)[k],prior['source'][k]);eq('prior.audit_join:'+k,fingerprint(audit)[k],prior['audit'][k])
    eq('source.module',p['module'],MODULE);eq('source.endpoint',p['endpoint'],ENDPOINT)
    eq('source.status',status['status'],'SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW')
    eq('source.author',status['source_author'],'root');eq('source.native',status['native'],0)
    eq('source.pending_prefix',m['prefix_formal_admission_pending'],True)
    eq('source.prospective_scope',m['scope_after_prefix_admission'],{'accepted_inputs':51,'new_modules':1,'new_endpoints':1,'native_stages':3})
    eq('repair.total_sites',sum(e['occurrences'] for e in m['edits']),13)
    before_blocks=declarations(old);after_blocks=declarations(source)
    eq('declarations.exact_names',list(before_blocks),list(after_blocks));eq('declarations.count',len(after_blocks),77)
    work=old;inverse=source;actual_spans=[]
    for i,e in enumerate(m['edits']):
        region=before_blocks[e['theorem']]['block'] if 'theorem' in e else old
        eq('edit.old_occurrences:'+str(i),region.count(e['before']),e['occurrences'])
        now=after_blocks[e['theorem']]['block'] if 'theorem' in e else source
        eq('edit.new_occurrences:'+str(i),now.count(e['after']),e['occurrences'])
        if 'theorem' in e:
            currentblock=declarations(work)[e['theorem']]['block']
            work=work.replace(currentblock,currentblock.replace(e['before'],e['after'],1),1)
        else:work=work.replace(e['before'],e['after'])
    eq('repair.whole_forward',work,source)
    for e in reversed(m['edits']):
        inverse=inverse.replace(e['after'],e['before'],1 if 'theorem' in e else -1)
    eq('repair.whole_inverse',inverse,old)
    eq('repair.net_bytes',len(source.encode())-len(old.encode()),2)
    diff=''.join(difflib.unified_diff(old.splitlines(keepends=True),source.splitlines(keepends=True),fromfile='original FourteenthSupport',tofile='repaired FourteenthSupport'))
    eq('repair.diff_file',diff,files['REPAIR.diff'])
    changed=[]
    for name,decl in before_blocks.items():
        curr=after_blocks[name]
        normal=curr['header'].replace('(_hc : c ≤ 1)','(hc : c ≤ 1)').replace('(_hp : 5 ≤ p)','(hp : 5 ≤ p)').replace('(_hP : b = (p + c) / 10)','(hP : b = (p + c) / 10)')
        eq('header.type_preserved:'+name,normal,decl['header'])
        if curr['block']!=decl['block']:changed.append(name)
        else:ck('declaration.whole_unchanged:'+name,True,fingerprint(curr['block']))
    eq('repair.exact_changed_declarations',changed,['raw_first_fourteen_scalar','raw_second_fourteen_scalar','seventeen_after_eight','first_u15_nine_scalar',ENDPOINT.split('.')[-1]])
    for name,count in [('raw_first_fourteen_scalar',4),('raw_second_fourteen_scalar',5)]:
        b=after_blocks[name]['block']
        eq('retained_equality.count:'+name,b.count('⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩'),count)
        eq('retained_equality.branch_bindings:'+name,b.count('obtain ⟨hq, hk⟩ := hcase'),count)
        eq('retained_equality.subst_q:'+name,b.count('subst q'),count)
        ck('retained_equality.hQe:'+name,'(hQe : q = (r + 1) % 10 + (r + c) % 10)' in b)
        ck('retained_equality.no_old_rfl:'+name,'⟨hu, ht, hr, rfl, ha, hb, hc, rfl⟩' not in b)
    eq('private.rename_hc_body',after_blocks['seventeen_after_eight']['block'].split(' := by',1)[1],before_blocks['seventeen_after_eight']['block'].split(' := by',1)[1])
    eq('private.rename_hp_hP_body',after_blocks['first_u15_nine_scalar']['block'].split(' := by',1)[1],before_blocks['first_u15_nine_scalar']['block'].split(' := by',1)[1])
    st=source.split('theorem '+ENDPOINT.split('.')[-1],1)[1].split(' := by',1)[0]
    at=audit.split('example',1)[1].split(' := by',1)[0]
    for key,value in [('complete_source_type',st),('complete_literal_audit_type',at)]:
        eq('type.current_literal:'+key,value,p[key]);eq('type.prior_literal:'+key,value,prior[key]);ck('type.initial_lf:'+key,value.startswith('\n'))
    telescope=st.split(' :\n',1)[0];eq('type.telescope',telescope,p['public_telescope']);eq('type.prior_telescope',telescope,prior['public_telescope'])
    names=re.findall(r'\(([A-Za-z][A-Za-z0-9_]*) :',telescope)
    expected=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
    eq('type.binders',names,expected);eq('type.premises',len([n for n in names if n not in ['t','d','L']]),14)
    for k,v in [('original_binders',17),('original_premises',14),('conclusion_implications',5),('new_public_premises',0)]:eq('type.metadata:'+k,p[k],v)
    implication='columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →'
    ck('type.five_conclusions',implication in st and implication in at)
    eq('type.imports_source',re.findall(r'^import (.+)$',source,re.M),['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion'])
    eq('type.imports_audit',re.findall(r'^import (.+)$',audit,re.M),[MODULE])
    eq('source.options_unchanged',re.findall(r'^set_option .+$',source,re.M),re.findall(r'^set_option .+$',old,re.M))
    for bad in [r'\bsorry\b',r'\badmit\b',r'^axiom ',r'\bunsafe\b',r'\bnative_decide\b']:
        ck('source.no_new_escape:'+bad,not re.search(bad,source,re.M))
    ck('audit.full_example_apply','exact '+ENDPOINT+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
    eq('joint.five_rows',after_blocks['FourteenthJointSupport']['block'].count('(x = '),5)
    for fragment in ['obtain ⟨hV, hW⟩ := ancestor_width_room','(actual_width_room t d L hcan hpal)','(columnSum a V) (columnSum p W) (columnSum d L)','have hDetails := joint_future_details']:
        ck('same_history:'+fragment,fragment in source and fragment in old)
    run=json.loads(files['original_failure/run.json']);log=files['original_failure/compile.log'];zipreceipt=json.loads(files['original_failure/ORIGINAL_ZIP_READBACK.json'])
    eq('failure.sha',fingerprint(log)['sha256'],m['failed_log']['sha256']);eq('failure.source_head',run['source_commit'],PARENT)
    eq('failure.status',run['status'],'failed');eq('failure.stage_count',len(run['stages']),7);eq('failure.target_count',len(run['targets']),2)
    eq('failure.native_processes',run['native_processes_started'],7);eq('failure.scope',run['scope'],{'accepted_inputs':49,'new_modules':3,'new_endpoints':3,'native_stages':9})
    for i,s in enumerate(run['stages']):
        eq('failure.stage_kind:'+str(i),s['stage'],['compile','official_replay','imported_audit','compile','official_replay','imported_audit','compile'][i])
        eq('failure.stage_return:'+str(i),s['returncode'],0 if i<6 else 1)
        eq('failure.stage_status:'+str(i),s['status'],'passed' if i<6 else 'failed')
    eq('failure.last_module',run['stages'][-1]['module'],MODULE);eq('failure.last_log',run['stages'][-1]['log_sha256'],fingerprint(log)['sha256'])
    ck('failure.no_target_admission',all(t['module']!=MODULE for t in run['targets']))
    for field in ['old_source_compilations','old_replays','canonical_key_updates']:eq('failure.no_repetition:'+field,run[field],0)
    eq('failure.canonical_activation',run['canonical_activation'],False)
    for target in run['targets']:
        eq('prefix.trace_null:'+target['module'],target['trace_sha256'],None)
        eq('prefix.key_null:'+target['module'],target['canonical_replay_key'],None)
        eq('prefix.axioms:'+target['module'],list(target['endpoint_axioms'].values()),[['propext','Classical.choice','Quot.sound']])
    errors=re.findall(r'^.*\.lean:(\d+):(\d+): error: (.*)$',log,re.M)
    eq('diagnostics.total',len(errors),13)
    eq('diagnostics.equality_lines',[int(a) for a,b,c in errors if c=='application type mismatch'],[529,540,551,562,594,605,616,627,638])
    for word in ['unused variable `hc`','unused variable `hp`','unused variable `hP`','⊢ 11 ≤ 11','sorryAx']:
        ck('diagnostics.exact:'+word,word in log)
    ck('diagnostics.nine_expression_targets',len(re.findall(r'\(r \+ 1\) % 10 \+ \(r \+ c\) % 10 = (?:2|7|9|11|16)',log))>=9)
    eq('diagnostics.sorry_not_in_source','sorryAx' in source,False)
    eq('original.log_not_requested',zipreceipt['LOG']['count'],0);eq('original.artifact_once',zipreceipt['ART']['count'],1)
    eq('original.closed',zipreceipt['ART']['status'],'COMPLETE_CLOSED');eq('original.no_reacquisition',zipreceipt['original_endpoint_reacquisition'],0)
    eq('closure.accepted_inputs',closure['accepted_inputs'],49);eq('closure.nodes',closure['total_nodes'],52)
    eq('closure.project_edges',closure['project_edges'],88);eq('closure.std_edges',closure['standard_edges'],5)
    eq('closure.run_graph',run['source_graph'],closure['graph']);eq('closure.records_count',len(accepted['imports']),49)
    eq('closure.target_import',closure['graph'][MODULE],['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion'])
    eq('closure.genuine_prior',closure['current_source_review'],'2292b81c3defb7364fef3c9dc20ee0ee6770f4bf')
    admission_body=(inputs_dir/'GENUINE_PREFIX_NATIVE_ADMISSION.json').read_text();admission=json.loads(admission_body)
    eq('admission.bytes',fingerprint(admission_body)['bytes'],87852)
    eq('admission.sha',fingerprint(admission_body)['sha256'],'3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85')
    eq('admission.git',fingerprint(admission_body)['git_blob_sha1'],'5f1670ff5545bb80853c25bab7b3aa89154c81ed')
    eq('admission.status',admission['status'],'GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION')
    for k,v in [('accepted_inputs_before',49),('branch_closure_count_after',51),('accepted_modules',2),('accepted_endpoints',2),('global_union_count_claimed',False)]:eq('admission.scope:'+k,admission[k],v)
    eq('admission.scope_stages',admission['admitted_scope'],{'accepted_inputs':49,'new_modules':2,'new_endpoints':2,'native_stages':6})
    eq('admission.head',admission['original_run']['head'],PARENT)
    eq('admission.run',admission['original_run']['run'],m['actual_run']);eq('admission.job',admission['original_run']['job'],m['actual_job'])
    eq('admission.aggregate',admission['original_run']['aggregate'],'failure')
    eq('admission.target_order',[t['module'] for t in admission['targets']],[t['module'] for t in run['targets']])
    for i,t in enumerate(admission['targets']):
        original=run['targets'][i]
        for kind in ['source','audit','object']:eq('admission.target_hash:'+str(i)+':'+kind,t[kind]['sha256'],original[kind+'_sha256'])
        for k,v in [('original_binders',17),('original_premises',14),('conclusion_implications',5),('additional_public_premises',0)]:eq('admission.target_type:'+str(i)+':'+k,t[k],v)
        for kind in ['source','audit','object']:
            eq('admission.git_mode:'+str(i)+':'+kind,t[kind]['mode'],'100644')
            eq('admission.zip_mode:'+str(i)+':'+kind,t[kind]['original_zip_mode'],33188)
            eq('admission.permissions:'+str(i)+':'+kind,t[kind]['original_permission_mode'],420)
    failed_next=admission['failed_next'];eq('admission.failed_next',failed_next['module'],MODULE)
    eq('admission.no_joint_object',failed_next['object'],None)
    eq('admission.failed_source',failed_next['source']['sha256'],fingerprint(old)['sha256'])
    eq('admission.failed_audit',failed_next['audit']['sha256'],fingerprint(audit)['sha256'])
    eq('admission.failed_log',failed_next['compile_log']['sha256'],fingerprint(log)['sha256'])
    for k in ['complete_source_type','complete_literal_audit_type','public_telescope']:eq('admission.full_type:'+k,failed_next[k],p[k])
    eq('admission.repair_source',admission['repair_source'],CANDIDATE)
    eq('admission.root_report_count',admission['root_data_review']['checks'],16330)
    eq('admission.root_exact_reproduction',admission['root_data_review']['root_actual_reproduction_exact'],True)
    claim=json.loads(files['authority/SOURCE_OWNERSHIP.json'])['task']
    for k,v in [('taskId','p196-r64-eight18-fourteenth-equalities-source'),('agentNumber',64),('owner','bowen'),('fence',1),('status','active'),('resultEventId',None)]:eq('claim.issuance:'+k,claim[k],v)
    ck('claim.historical_valid_interval',claim['expiresAt']>claim['updatedAt'])
    failed=[r for r in checks if not r['pass']]
    return {'schema':1,'status':'PASS' if not failed else 'FAIL','candidate':CANDIDATE,'check_count':len(checks),'failed':failed,'checks':checks,
        'scope':'Current source/diagnostic/type/unchanged-prior-authority DATA only; no execution or native admission.',
        'operations':{'lean':0,'native':0,'model':0,'controller':0,'project_helper':0,'original_endpoint':0,'ref':0}}
