from pathlib import Path
import hashlib,json,re,sys

def fingerprint(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def norm(s): return re.sub(r'\s+',' ',s).strip()

def remove_outer(s):
    s=s.strip()
    while s.startswith('(') and s.endswith(')'):
        depth=0;whole=True
        for i,c in enumerate(s):
            depth+=(c=='(')-(c==')')
            if depth==0 and i<len(s)-1:whole=False;break
        if not whole:break
        s=s[1:-1].strip()
    return s

def split_top(s,sep):
    out=[];start=0;depth=0
    for i,c in enumerate(s):
        depth+=(c in '([{')-(c in ')]}')
        if depth==0 and c==sep:out.append(s[start:i].strip());start=i+1
    out.append(s[start:].strip());return out

def header(source,name):
    m=re.search(r'(?m)^(?:private )?theorem '+re.escape(name)+r'\b',source)
    if not m:raise ValueError('Missing theorem '+name)
    return source[m.end():source.index(' :=',m.end())]

def binders(h):
    out=[];pos=0
    while pos<len(h):
        while pos<len(h) and h[pos].isspace():pos+=1
        if pos==len(h) or h[pos]!='(':break
        start=pos;depth=0
        while pos<len(h):
            c=h[pos];depth+=(c=='(')-(c==')');pos+=1
            if depth==0:break
        names,typ=h[start+1:pos-1].split(':',1)
        out.extend((n,typ.strip())for n in names.split())
    return out,h[:pos],h[pos:].lstrip()

def terms(s):
    out=[];buf='';depth=0
    for c in s.strip():
        depth+=(c in '([{')-(c in ')]}')
        if c.isspace() and depth==0:
            if buf:out.append(buf);buf=''
        else:buf+=c
    if buf:out.append(buf)
    return out

def verify(root):
    root=Path(root);p=root/'input';records=[]
    def text(n):return (p/n).read_text()
    def js(n):return json.loads(text(n))
    def state(n):return json.loads((root/'state'/n).read_text())
    def ck(name,a,b=True):records.append({'name':name,'passed':a==b,'actual':a,'expected':b})
    def eq(name,a,b):records.append({'name':name,'passed':a==b,'actual':fingerprint(a.encode()),'expected':fingerprint(b.encode())})
    T=js('PUBLIC_TYPES.json');C=js('PUBLIC_COMPOSITION.json');A=js('ACTUAL51_APPLICATIONS.json');S=js('SOURCE_SCOPE.json');auth=js('SOURCE_AUTHORITY.json')
    PT=js('reference/ParentPublicTypes.json');PC=js('reference/ParentPublicComposition.json');PA=js('reference/ParentActualHistoryApplications.json');PR=js('reference/ParentIndependentSourceReview.json')
    source=text(T['source']['file']);audit=text(T['audit']['file']);parent=text('reference/ParentSevenRows49Source.lean.txt');name=T['endpoint'].split('.')[-1]
    raw=state('ACTUAL_RAW_COMMIT.json');tree=state('ACTUAL_PACKET_TREE.json');outside=state('ACTUAL_OUTSIDE_TREE_BINDINGS.json')
    ck('candidate.commit',raw['sha'],'3629bea6544b29515a2b8036f68a59fbde30c65d');ck('candidate.tree',raw['tree']['sha'],'1904545a171af7b19b33f47364bed42030eb635a');ck('candidate.sole_parent',[x['sha']for x in raw['parents']],['bedc261621c42c81f912a3485f1ba615e8f24df9']);ck('candidate.packet',tree['sha'],'53e3c248487c2709d4af872fc5bbfdce9a0fa2de');ck('candidate.untruncated',tree['truncated'],False)
    ck('candidate.outside_levels',len(outside['levels']),3)
    for x in outside['levels']:ck('candidate.outside.'+str(x['level']),x['outside_equal'] and x['untruncated'])
    ck('candidate.new_packet',outside['levels'][-1]['before_child'],None)
    leaves=[x for x in tree['tree']if x['type']=='blob'];ck('candidate.leaves',len(leaves),60);ck('candidate.complete_local_paths',sorted(str(f.relative_to(p))for f in p.rglob('*')if f.is_file()),sorted(x['path']for x in leaves))
    for x in leaves:
        pin=fingerprint((p/x['path']).read_bytes());ck('whole_git_identity.'+x['path'],[pin['bytes'],pin['git_blob_sha1'],pin['mode']],[x['size'],x['sha'],x['mode']])
    manifest=js('SOURCE_PACKET_MANIFEST.json');ck('manifest.excludes_only_itself',sorted(x['path']for x in manifest['rows']),sorted(x['path']for x in leaves if x['path']!='SOURCE_PACKET_MANIFEST.json'));ck('manifest.count',manifest['count'],59)
    for x in manifest['rows']:ck('manifest.body.'+x['path'],fingerprint((p/x['path']).read_bytes()),{k:x[k]for k in ['bytes','sha256','git_blob_sha1','mode']})
    for key in ['source','audit']:
        q=T[key];ck('current.'+key,fingerprint((p/q['file']).read_bytes()),{k:q[k]for k in ['bytes','sha256','git_blob_sha1','mode']})
    ch=header(source,name);ph=header(parent,PT['endpoint'].split('.')[-1]);args,tel,body=binders(ch);pargs,ptel,pbody=binders(ph)
    eq('public.actual_header',ch,T['full_type']);eq('parent.actual_header',ph,PT['full_type']);eq('public.same_telescope',tel,ptel);eq('public.metadata_telescope',T['public_telescope'],PT['public_telescope']);ck('public.names',[n for n,t in args],['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('public.binders',len(args),17);ck('public.premises',sum(n not in ['t','d','L']for n,t in args),14);ck('public.no_new_premise',T['new_public_premises'],0)
    returned=split_top(body[1:].strip(),'→');ck('public.five_original_guards',[norm(x)for x in returned[:-1]],['columnSum d L 4 = 9','columnSum d L 5 = 8','columnSum d L 7 = 4','columnSum d L 8 = 9','columnSum d L 9 = 17'])
    eq('public.original_prefix',C['original_prefix'],ph[:len(C['original_prefix'])]);eq('parent.source_goal',ph[len(C['original_prefix']):],C['parent_source_goal']);eq('parent.literal_goal',PT['full_literal_type'][len(C['original_prefix']):],C['parent_literal_goal'])
    eq('public.exact_source_composition',ch,C['original_prefix']+'    ('+C['parent_source_goal']+') ∧\n    '+C['new_guarded_appendix']);eq('public.exact_expanded_audit_composition',T['full_literal_type'],C['original_prefix']+'    ('+C['parent_literal_goal']+') ∧\n    '+C['new_guarded_appendix'])
    ai=audit.index('example')+len('example');ae=audit.index(' :=',ai);eq('audit.actual_complete_type',audit[ai:ae],T['full_literal_type']);ck('audit.expanded_parent_once',T['full_literal_type'].count(C['parent_literal_goal']),1)
    ck('parent.genuine_status',PR['status'],'PASS_UNCOMPILED');ck('parent.genuine_reviewer',PR['reviewer'],'cap_continuation');ck('parent.genuine_candidate',PR['candidate']['commit'],raw['parents'][0]['sha']);eq('parent.genuine_source_type',PR['complete_source_type'],ph);eq('parent.genuine_literal_type',PR['complete_literal_audit_type'],PT['full_literal_type']);ck('parent.no_compilation_inferred',PR['compiled'],False)
    for field,file in [('independent_identity','reference/ParentIndependentSourceReview.json'),('independent_readback_identity','reference/ParentIndependentSourceReadback.json')]:ck('parent.authority_binding.'+field,fingerprint((p/file).read_bytes()),auth['parent'][field])
    ck('parent.readback_candidate',js('reference/ParentIndependentSourceReadback.json')['candidate']['commit'],auth['parent']['independent_review'])
    old=PC['new_guarded_appendix'];eq('parent.appendix_recipe',old,C['old_guarded_appendix']);oldar=split_top(remove_outer(old),'→');newar=split_top(remove_outer(C['new_guarded_appendix']),'→');ck('appendix.old_guards',len(oldar)-1,9);ck('appendix.same_guards',list(map(norm,newar[:-1])),list(map(norm,oldar[:-1])))
    oi=oldar[-1].index('∃');ni=newar[-1].index('∃');oe=oldar[-1][oi:];ne=newar[-1][ni:];oc=oe.index(',');nc=ne.index(',')
    eq('appendix.same_three_exclusions',newar[-1][:ni],oldar[-1][:oi]);eq('appendix.same_existential_binders',ne[:nc],oe[:oc]);ck('appendix.same_a_p_V_W',norm(ne[:nc]),'∃ (a p : Nat → Nat) (V W : Nat)')
    parts=split_top(remove_outer(ne[nc+1:]),'∧');ck('appendix.two_parts',len(parts),2);ck('appendix.entire_old_witness_body',norm(remove_outer(parts[0])),norm(remove_outer(oe[oc+1:])));ck('appendix.new_branch_location',norm(remove_outer(parts[1])),norm(remove_outer(C['new_conditional_branch'])))
    branch=split_top(remove_outer(parts[1]),'→');ck('appendix.five_returned_guards',list(map(norm,branch[:-1])),['Q (columnSum d L) L 23 = 1','Q (columnSum d L) L 24 = 9','Q (columnSum d L) L 25 = 9','columnSum d L 26 = 9','columnSum d L 28 = 1']);branches=split_top(remove_outer(branch[-1]),'∧');ck('appendix.two_exit_branches',len(branches),2)
    pi=source.index(' := by',source.index('theorem '+name));pe=source.index('\n\n#print axioms',pi);proof=source[pi:pe];eq('proof.complete_current_body',proof,C['proof'].rstrip());ck('proof.parent_first_conjunct','refine ⟨hPrevious, ?_⟩'in proof);ck('proof.complete_parent_application',proof.count('t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine'),1)
    ck('proof.single_existing_witness_extraction',proof.count('obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hColumn49Body⟩'),1);ck('proof.same_whole_body_retained','a, p, V, W, hColumn49Body, ?_⟩'in proof)
    span=C['exact_49_derivation_span'];eq('proof.exact_parent_49_derivation',span,PC['exact_49_derivation_span']);ck('proof.parent_derivation_occurs',PC['proof'].count(span),1);ck('proof.current_derivation_occurs',proof.count(span),1);ck('proof.actual_four_conjunction_projection','have hBody := hColumn49Body.1.1.1.1\n'+span in proof);ck('proof.prior_three_conjunction_projection','have hBody := hForwardBody.1.1.1\n'+span in PC['proof'])
    ck('proof.projection_added_for_retained_parent',C['forward26_witness_projection'].count('.1'),PC['forward26_witness_projection'].count('.1')+1)
    decls=list(re.finditer(r'(?m)^(private theorem|theorem) ([A-Za-z0-9_]+)',source));ck('source.exact_declarations',[(m[1],m[2])for m in decls],[('private theorem','row_bit'),('private theorem','seven_index'),('private theorem','actual_growing_data'),('theorem',name)])
    copies=js('EXACT_COPIES.json')
    for i,d in enumerate(decls[:3]):
        actual=source[d.start():decls[i+1].start()].strip();row=next(x for x in copies['private_rows']if x['name']==d[2]);eq('copy.exact.'+d[2],actual,row['span'].strip());ck('copy.parent_contains.'+d[2],actual in parent)
    common=A['complete_common49'];ck('arguments.first48_same',[(x['formal'],x['actual'])for x in common[:48]],[(x['formal'],x['actual'])for x in PA['complete_common49'][:48]]);ck('arguments.common49',len(common),49);ck('arguments.current_U26_nine',[common[-1]['formal'],common[-1]['actual']],['hU26','hU26nine']);ck('arguments.parent_U26_one',PA['complete_common49'][-1]['actual'],'hU26one')
    savedobjects=state('SAVED_OBJECT_READS.json')
    for index,q in enumerate(A['suppliers']):
        k=q['key'];src=text(q['source_file']);aud=text(q['audit_file']);h=header(src,q['short_endpoint']);formal,_,sr=binders(h);eq(k+'.actual_header',('theorem '+q['short_endpoint']+h).rstrip(),q['header'].rstrip());ck(k+'.formal_count',len(formal),51);ck(k+'.first49_formals',[n for n,t in formal[:49]],[x['formal']for x in common]);ck(k+'.U26_type',formal[48][1],'U 26 = 9');ck(k+'.U28_type',formal[49][1],'U 28 = 1');ck(k+'.U29_type',formal[50][1],'U 29 = '+('9'if index==0 else'14'))
        examples=[]
        for m in re.finditer(r'(?m)^(?:example|theorem literal_'+re.escape(q['short_endpoint'])+r')\b',aud):
            e=aud.index(' :=',m.end());examples.append(aud[m.end():e])
        all51=[x for x in examples if len(binders(x)[0])==51];lits=[x for x in all51 if len(x)==max(map(len,all51))];ck(k+'.one_full51_literal',len(lits),1);lit=lits[0];lf,_,lr=binders(lit);ck(k+'.literal_formals',[(n,norm(t))for n,t in lf],[(n,norm(t))for n,t in formal]);ck(k+'.recorded_literal_result',norm(lr[1:].strip()),norm(q['literal_result']))
        start=proof.index(q['endpoint'])+len(q['endpoint']);end=proof.index('\n  · intro hU29fourteen',start)if index==0 else len(proof);actual=terms(proof[start:end]);want=[x['actual']for x in common]+['hU28one','hU29nine'if index==0 else'hU29fourteen'];ck(k+'.application51',len(actual),51)
        for i,w in enumerate(want):ck(k+'.argument'+str(i+1),actual[i],w)
        expanded=re.sub(r'\b(A|P|U)\b',lambda m:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[m[0]],lr[1:].strip());guarded=split_top(remove_outer(branches[index]),'→');ck(k+'.exact_returned_U29_guard',[norm(x)for x in guarded[:-1]],['columnSum d L 29 = '+('9'if index==0 else'14')]);ck(k+'.whole_expanded_result_substitution',norm(remove_outer(guarded[-1])),norm(remove_outer(expanded)));eq(k+'.expanded_metadata',expanded,q['expanded_result']);ck(k+'.no_later_implication_dropped',expanded.count('→'),guarded[-1].count('→'))
        v=js(q['receipt_file']);ck(k+'.status',v['status'],q['status']);ck(k+'.source_identity',fingerprint(src.encode()),v['source']);ck(k+'.audit_identity',fingerprint(aud.encode()),v['audit']);ck(k+'.object',q['object'],v['object']);ck(k+'.complete_saved_object',next(x['actual_complete_bytes']for x in savedobjects if x['key']==k),v['object']);ck(k+'.encoding_object',js('reference/'+k+'_OBJECT_ENCODING.json')['object'],v['object'])
        ck(k+'.saved_limits',v['limits'],{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864});ck(k+'.saved_stages',[x['stage']for x in v['stages']],['compile','official_replay','imported_audit']);ck(k+'.standard_axioms',sorted(v['axioms']),['Classical.choice','Quot.sound','propext']);ck(k+'.compiler',v['runtime']['compiler']['sha256'],'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023');ck(k+'.checker',v['runtime']['checker']['sha256'],'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
        for stage in v['stages']:
            n=k+'.stage.'+stage['stage'];ck(n+'.PASS',[stage['returncode'],stage['timed_out']],[0,False]);ck(n+'.bounded_wall',0<stage['seconds']<60);ck(n+'.object_unchanged',stage['object'],v['object']);ck(n+'.inputs_unchanged',stage['dependency_objects_unchanged']);log=(p/('reference/'+k+'_'+stage['stage']+'.log')).read_bytes();ck(n+'.log_sha',fingerprint(log)['sha256'],stage.get('log_sha256',stage.get('log_binding',{}).get('sha256')))
            if k=='nine':ck(n+'.foundation_runtime_unchanged',stage['foundation_unchanged']and stage['runtime_unchanged'])
            else:ck(n+'.exact_inputs_source_audit',stage['exact_overlay_objects_unchanged']and stage['exact_execution_source_audit_unchanged']);ck(n+'.CPU8',stage['actual_cpu_affinity'],[8])
        ck(k+'.empty_official_replay',text('reference/'+k+'_official_replay.log'),'')
        pattern=r"'([^']+)' depends on axioms: \[propext,\s*Classical.choice,\s*Quot.sound\]\s*"
        for logname in ['compile','imported_audit']:
            log=text('reference/'+k+'_'+logname+'.log');names=re.findall(pattern,log);ck(k+'.'+logname+'.whole_axiom_log',re.sub(pattern,'',log),'');ck(k+'.'+logname+'.actual_endpoint',any(x.endswith(q['short_endpoint'])for x in names));ck(k+'.'+logname+'.query_count',len(names),1 if k=='nine' else 2)
        pub=js('reference/'+k+'_PUBLICATION_COMPLETE.json');rb=js('reference/'+k+'_SOURCE_READBACK.json');ck(k+'.published_source',pub['candidate']['commit'],q['commit']);ck(k+'.readback_source',rb['candidate'],pub['candidate']);ck(k+'.published_readback',pub['readback']['commit'],q['readback_commit']);ck(k+'.readback_object',rb['object'],v['object'])
    closure=js('EXACT_SOURCE_CLOSURE.json');ck('closure.imports',re.findall(r'(?m)^import (.+)$',source),[x['module']for x in closure['direct_imports']]);ck('closure.no_current_native_manifest',closure['current_full_original_native_manifest'],None)
    maps={'nine':js('reference/nine_EXACT_OBJECT_OVERLAY.json')['module_path_and_whole_byte_bindings'],'fourteen':js('reference/fourteen_FIRST_RUN_PREPARATION.json')['module_bindings']};union={}
    for k,items in maps.items():
        for x in items:
            if x['module']in union:ck('closure.shared_identity.'+k+'.'+x['module'],union[x['module']],x['binding'])
            union[x['module']]=x['binding']
        q=next(x for x in A['suppliers']if x['key']==k);union[q['module']]=q['object'];ck('closure.'+k+'.input_plus_result_count',len(items)+1,closure['checked_supplier_union']['per_supplier_including_result'][k])
    expected={x['module']:x['binding']for x in closure['checked_supplier_union']['rows']};ck('closure.complete_actual_supplier_union',union,expected);ck('closure.unique_modules',len(union),84)
    ck('definitions.no_current_T_R_Q_redefinition',re.search(r'(?m)^(?:private )?(?:def|abbrev) (T|R|Q)\b',source)is None);ck('definitions.both_suppliers_same_generic_namespace',all('open P196.Research.SeventeenOneHistory24'in text(q['source_file'])for q in A['suppliers']));ck('definitions.prior_genuine12_reused',json.loads((root/'reused/DEFINITION_COMPATIBILITY.json').read_text())['failed'],0)
    ck('audit.sole_import',re.findall(r'(?m)^import (.+)$',audit),[T['module']]);ck('source.no_trust_escape',re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|opaque|partial|axiom)\b',source)is None);ck('audit.direct_original17_application',audit.endswith('  '+T['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms '+T['endpoint']+'\n'))
    correction=js('AUTHOR_SELECTOR_CORRECTION.json');oldchecker=text('history/interface_selector/AUTHOR_DATA_CHECKER.js');newchecker=text('AUTHOR_DATA_CHECKER.js');rebuilt=oldchecker
    for i,x in enumerate(correction['changes']):ck('author_history.unique_selector.'+str(i),rebuilt.count(x['before']),1);rebuilt=rebuilt.replace(x['before'],x['after'])
    eq('author_history.exact_checker_only_delta',rebuilt,newchecker);initial=js('history/interface_selector/AUTHOR_DATA_REPORT.json');current=js('AUTHOR_DATA_REPORT.json');ck('author_history.initial_three',initial['failed'],3);ck('author_history.explicit_failures',correction['initial_failures'],[x['id']for x in initial['records']if not x['pass']]);ck('author_history.source_unchanged',correction['source_audit_proof_object_changed'],False);ck('author_current.saved405',[current['passed'],current['failed'],len(current['records'])],[405,0,405]);ck('author_current.all_pass',all(x['pass']for x in current['records']));ck('author_current.report_manifest',fingerprint((p/'AUTHOR_DATA_REPORT.json').read_bytes()),manifest['data_report'])
    material=js('LOCAL_MATERIALIZATION_QUALIFICATIONS.json');ck('material.current_no_normalization',material['current_exact_reference_copies_need_normalization'],False);ck('material.source_native_unchanged',material['source_and_native_bytes_changed'],False);ck('material.fourteen_historical_pending_resolved',js('reference/fourteen_PARENT_CURRENT_RESOLUTION.json')['candidate']['commit'],'6745b74b956af018c0d057c7a1778c3c6c27129c')
    ck('authority.scope_handoff',[S['owner'],S['scope_event'],S['fence']],['Root468',13481,1]);ck('authority.no_execution',all(x==0 for x in S['execution'].values()));ck('authority.source_only',[auth['native_acceptance'],auth['new_object'],auth['control_approval']],[False,None,False]);ck('authority.P196',S['P196'],'UNDECIDED')
    failed=[x['name']for x in records if not x['passed']]
    return {'schema':1,'status':'PASS_CURRENT_INDEPENDENT_SOURCE_DATA_UNCOMPILED'if not failed else'FAIL_CURRENT_INDEPENDENT_SOURCE_DATA','checks':len(records),'passed':len(records)-len(failed),'failed':len(failed),'failed_names':failed,'records':records,'execution':{'Lean':0,'official_replay':0,'native_controller':0,'original_provider':0,'historical_suite':0,'current_author_DATA_reproduction':0},'saved_author_records_authenticated_without_execution':405,'prior_definition_checks_reused_without_execution':12}

if __name__=='__main__':
    root=Path(sys.argv[1]);out=Path(sys.argv[2]);report=verify(root);out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({k:report[k]for k in ['status','checks','passed','failed','failed_names']}));sys.exit(bool(report['failed']))
