from pathlib import Path
import hashlib,json,re,sys

def fingerprint(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def verify(root):
    root=Path(root); p=root/'input'; rows=[]
    def text(n): return (p/n).read_text()
    def js(n): return json.loads(text(n))
    def ck(name,a,b=True):
        rows.append({'name':name,'passed':a==b,'actual':a,'expected':b})
    def norm(s): return re.sub(r'\s+',' ',s).strip()
    def eqtext(name,a,b):
        rows.append({'name':name,'passed':a==b,'actual':fingerprint(a.encode()),'expected':fingerprint(b.encode())})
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
        match=re.search(r'(?m)^(?:private )?theorem '+re.escape(name)+r'\b',source)
        if not match:raise ValueError('Missing theorem '+name)
        end=source.index(' :=',match.end())
        return source[match.end():end]
    def binders(h):
        out=[];pos=0
        while pos<len(h):
            while pos<len(h) and h[pos].isspace():pos+=1
            if h[pos]!='(':break
            start=pos;depth=0
            while pos<len(h):
                c=h[pos];depth+=(c=='(')-(c==')');pos+=1
                if depth==0:break
            group=h[start+1:pos-1];name,typ=group.split(':',1)
            for n in name.split():out.append((n,typ.strip()))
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
    T=js('PUBLIC_TYPES.json');C=js('PUBLIC_COMPOSITION.json');A=js('ACTUAL_HISTORY_APPLICATIONS.json');S=js('SOURCE_SCOPE.json');auth=js('SOURCE_AUTHORITY.json')
    PT=js('reference/ParentPublicTypes.json');PC=js('reference/ParentPublicComposition.json');PA=js('reference/ParentActual51Applications.json');PR=js('reference/ParentIndependentSourceReview.json')
    source=text(T['source']['file']);audit=text(T['audit']['file']);parent=text('reference/ParentBranchesSource.lean.txt');name=T['endpoint'].split('.')[-1]
    raw=json.loads((root/'state/ACTUAL_RAW_COMMIT.json').read_text());tree=json.loads((root/'state/ACTUAL_PACKET_TREE.json').read_text());outside=json.loads((root/'state/ACTUAL_OUTSIDE_TREE_BINDINGS.json').read_text())
    ck('candidate.commit',raw['sha'],'6dcaf25d139d9a90f0d1f106c7b9ce2f33f6dbb9');ck('candidate.tree',raw['tree']['sha'],'1bb26463086e23edef62468f33f007b782eeceee');ck('candidate.sole_parent',[x['sha']for x in raw['parents']],['3670fe5a6eae8e9b3d0e50d27e85593119874ec3']);ck('candidate.packet',tree['sha'],'404d5548208c7b9a603d932bb74ba638837036af');ck('candidate.untruncated',tree['truncated'],False)
    ck('candidate.outside_levels',len(outside['levels']),3)
    for x in outside['levels']:ck('candidate.outside.'+str(x['level']),x['outside_equal'])
    leaves=[x for x in tree['tree']if x['type']=='blob'];ck('candidate.leaves',len(leaves),52);ck('candidate.complete_local_paths',sorted(str(f.relative_to(p))for f in p.rglob('*')if f.is_file()),sorted(x['path']for x in leaves))
    for x in leaves:
        pin=fingerprint((p/x['path']).read_bytes());ck('whole_git_identity.'+x['path'],[pin['bytes'],pin['git_blob_sha1'],pin['mode']],[x['size'],x['sha'],x['mode']])
    for key in ['source','audit']:
        q=T[key];ck('current.'+key,fingerprint((p/q['file']).read_bytes()),{k:q[k]for k in ['bytes','sha256','git_blob_sha1','mode']})
    current_h=header(source,name);parent_h=header(parent,PT['endpoint'].split('.')[-1]);args,telescope,body=binders(current_h);pargs,ptelescope,pbody=binders(parent_h)
    eqtext('public.extracted_header',current_h,T['full_type']);eqtext('parent.extracted_header',parent_h,PT['full_type']);eqtext('public.original_telescope',telescope,ptelescope)
    ck('public.names',[n for n,t in args],['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('public.binders',len(args),17);ck('public.premises',sum(n not in ['t','d','L']for n,t in args),14);ck('public.no_new_premise',T['new_public_premises'],0)
    ck('public.five_returned_guards',C['original_prefix'][len(T['public_telescope']):].count('→'),5);eqtext('public.same_original_prefix',C['original_prefix'],PT['full_type'][:len(C['original_prefix'])])
    eqtext('parent.source_goal',parent_h[len(C['original_prefix']):],C['parent_source_goal']);eqtext('parent.literal_goal',PT['full_literal_type'][len(C['original_prefix']):],C['parent_literal_goal'])
    eqtext('public.exact_source_composition',current_h,C['original_prefix']+'    ('+C['parent_source_goal']+') ∧\n    '+C['new_guarded_appendix']);eqtext('public.expanded_audit_composition',T['full_literal_type'],C['original_prefix']+'    ('+C['parent_literal_goal']+') ∧\n    '+C['new_guarded_appendix'])
    ast=audit.index('example')+len('example');aen=audit.index(' :=',ast);eqtext('audit.extracted_complete_type',audit[ast:aen],T['full_literal_type']);ck('audit.expanded_parent_once',T['full_literal_type'].count(C['parent_literal_goal']),1)
    ck('parent.genuine_reviewer',PR['reviewer']['agent'],'uniform_gluing');ck('parent.genuine_status',PR['status'],'PASS_UNCOMPILED');ck('parent.genuine_candidate',PR['candidate']['commit'],'ed1deb6b6633c03d0c6693061b3b7ff756d540a4');eqtext('parent.genuine_source_type',PR['complete_source_type'],parent_h);eqtext('parent.genuine_literal_type',PR['complete_literal_audit_type'],PT['full_literal_type']);ck('parent.no_native_claim',PR['compiled'],False)
    held=root/'reused'
    for here,there in [('reference/ParentIndependentSourceReview.json','PARENT_INDEPENDENT_SOURCE_REVIEW.json'),('reference/ParentIndependentSourceReadback.json','PARENT_SOURCE_READBACK.json')]:
        eqtext('parent.held_exact.'+here,text(here),(held/there).read_text())
    old_append=PC['new_guarded_appendix'];eqtext('parent.appendix',C['old_guarded_appendix'],old_append)
    old_arrows=split_top(remove_outer(old_append),'→');new_arrows=split_top(remove_outer(C['new_guarded_appendix']),'→');ck('appendix.old_guards',len(old_arrows)-1,9);ck('appendix.same_guards',list(map(norm,new_arrows[:-1])),list(map(norm,old_arrows[:-1])))
    old_at=old_arrows[-1].index('∃');new_at=new_arrows[-1].index('∃');old_ex=old_arrows[-1][old_at:];new_ex=new_arrows[-1][new_at:];old_comma=old_ex.index(',');new_comma=new_ex.index(',')
    ck('appendix.same_three_exclusions',list(map(norm,split_top(new_arrows[-1][:new_at].strip().rstrip('∧').strip(),'∧'))),list(map(norm,split_top(old_arrows[-1][:old_at].strip().rstrip('∧').strip(),'∧'))));eqtext('appendix.same_witness_binders',new_ex[:new_comma],old_ex[:old_comma]);ck('appendix.a_p_V_W',norm(new_ex[:new_comma]),'∃ (a p : Nat → Nat) (V W : Nat)')
    new_parts=split_top(remove_outer(new_ex[new_comma+1:]),'∧');ck('appendix.two_parts',len(new_parts),2);ck('appendix.entire_old_witness_body',norm(remove_outer(new_parts[0])),norm(remove_outer(old_ex[old_comma+1:])));ck('appendix.new_branch_position',norm(remove_outer(new_parts[1])),norm(remove_outer(C['new_conditional_branch'])))
    branch=split_top(remove_outer(new_parts[1]),'→');ck('appendix.four_returned_guards',list(map(norm,branch[:-1])),['Q (columnSum d L) L 23 = 1','Q (columnSum d L) L 24 = 9','Q (columnSum d L) L 25 = 9','columnSum d L 26 = 1']);branches=split_top(remove_outer(branch[-1]),'∧');ck('appendix.two_supplier_results',len(branches),2)
    proof=source[source.index(' := by',source.index('theorem '+name)):source.index('\n\n#print axioms',source.index('theorem '+name))];eqtext('proof.complete_current',proof,C['proof'].rstrip());ck('proof.parent_first','refine ⟨hPrevious, ?_⟩'in proof);ck('proof.parent_all17_and_five',proof.count('t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine'),1)
    ck('proof.one_witness_extraction',proof.count('obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBranchesBody⟩'),1);ck('proof.same_body_retained','a, p, V, W, hBranchesBody, ?_⟩'in proof)
    derived=C['exact_49_derivation_span'];eqtext('proof.derivation_exact_prior',derived,PC['exact_49_derivation_span']);ck('proof.prior_span_once',PC['proof'].count(derived),1);ck('proof.current_span_once',proof.count(derived),1);ck('proof.correct_added_projection','have hBody := hBranchesBody.1.1\n'+derived in proof)
    oldbody=split_top(remove_outer(old_ex[old_comma+1:]),'∧');ck('proof.parent_body_outer_two_parts',len(oldbody),2);ck('proof.parent_prior_projection','have hBody := hEntryBody.1\n'+derived in PC['proof'])
    decls=list(re.finditer(r'(?m)^(private theorem|theorem) ([A-Za-z0-9_]+)',source));ck('source.declarations',[(m[1],m[2])for m in decls],[('private theorem','row_bit'),('private theorem','seven_index'),('private theorem','actual_growing_data'),('theorem',name)])
    for i,d in enumerate(decls[:3]):
        span=source[d.start():decls[i+1].start()].strip();copy=next(x for x in js('EXACT_COPIES.json')['private_rows']if x['name']==d[2]);eqtext('private.body.'+d[2],span,copy['span'].strip());ck('private.parent_contains.'+d[2],span in parent)
    common=A['complete_common49'];ck('arguments.first48_reuse',common[:48],PA['complete_common49'][:48]);ck('arguments49_count',len(common),49);ck('arguments.onlyU26_changes',[common[-1]['formal'],common[-1]['actual']],['hU26','hU26one']);ck('arguments.prior_U26',PA['complete_common49'][-1]['actual'],'hU26nine')
    for index,q in enumerate(A['suppliers']):
        key=q['key'];src=text(q['source_file']);aud=text(q['audit_file']);h=header(src,q['short_endpoint']);formal,_,result=binders(h);eqtext(key+'.actual_source_type',h,q['source_type']);ck(key+'.formal_count',len(formal),49+index);ck(key+'.formal_common49',[n for n,t in formal[:49]],[x['formal']for x in common]);ck(key+'.U26_type',formal[48],('hU26','U 26 = 1'))
        examples=[]
        for m in re.finditer(r'(?m)^(?:example|theorem literal_'+re.escape(q['short_endpoint'])+r')\b',aud):
            e=aud.index(' :=',m.end());examples.append(aud[m.end():e])
        literals=[x for x in examples if len(binders(x)[0])==49+index];ck(key+'.one_full_literal',len(literals),1);lit=literals[0];lf,_,lr=binders(lit);ck(key+'.literal_formals',[(n,norm(t))for n,t in lf],[(n,norm(t))for n,t in formal]);ck(key+'.literal_full_result',norm(lr),norm(result))
        if index:ck(key+'.extra_U27_conclusion_guard',formal[-1],('hU27nine','U 27 = 9'))
        st=proof.index(q['endpoint'])+len(q['endpoint']);en=proof.index('\n  · intro hU27nine',st)if index==0 else len(proof);actual=terms(proof[st:en]);want=[x['actual']for x in common]+(['hU27nine']if index else[]);ck(key+'.application_count',len(actual),len(want))
        for i,w in enumerate(want):ck(key+'.argument'+str(i+1),actual[i],w)
        expanded=re.sub(r'\b(A|P|U)\b',lambda m:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[m[0]],lr[1:].strip())
        returned=branches[index]
        if index:
            br=split_top(remove_outer(returned),'→');ck(key+'.one_new_guard',len(br),2);ck(key+'.U27_guard',norm(br[0]),'columnSum d L 27 = 9');returned=br[1]
        ck(key+'.complete_supplier_result',norm(remove_outer(returned)),norm(remove_outer(expanded)));ck(key+'.all_result_guards_same',expanded.count('→'),q['expanded_result'].count('→'))
        v=js(q['receipt_file']);ck(key+'.saved_status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT');ck(key+'.saved_source_identity',fingerprint(src.encode()),v['source']);ck(key+'.saved_audit_identity',fingerprint(aud.encode()),v['audit']);ck(key+'.object_binding',q['object'],v['object']);ck(key+'.held_object_bytes',next(x['actual_complete_bytes']for x in json.loads((root/'state/SAVED_OBJECT_READS.json').read_text())if x['key']==key),v['object'])
        ck(key+'.saved_limits',v['limits'],{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864});ck(key+'.saved_stages',[x['stage']for x in v['stages']],['compile','official_replay','imported_audit']);ck(key+'.saved_axioms',sorted(v['axioms']),['Classical.choice','Quot.sound','propext'])
        for stage in v['stages']:
            sk=key+'.saved.'+stage['stage'];ck(sk+'.success',[stage['returncode'],stage['timed_out']],[0,False]);ck(sk+'.wall',0<stage['seconds']<60);ck(sk+'.unchanged_inputs',stage['dependency_objects_unchanged']);ck(sk+'.foundation',stage['foundation_sha256_after'],'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4');ck(sk+'.object',stage['object'],v['object']);ck(sk+'.log_sha',fingerprint((p/('reference/'+key+'_'+stage['log'])).read_bytes())['sha256'],stage['log_sha256']);res=stage['resource_evidence'];ck(sk+'.resources',[len(res['affinity']),res['cpu'],res['memory'],res['stack']],[1,[60,60],[8589934592,8589934592],[67108864,67108864]])
        ck(key+'.empty_replay',text('reference/'+key+'_official_replay.log'),'');ck(key+'.no_full_original_native',v['full_project_endpoint_compiled'],False)
    material=js('LOCAL_MATERIALIZATION_QUALIFICATIONS.json');ck('materialization.unchanged_originals',material['original_files_unchanged']);ck('materialization.no_native_rerun',material['no_native_rerun']);ck('materialization.eight_exact_copies',len(material['recovered_exact_copies']),8)
    for x in material['recovered_exact_copies']:
        local=(root/'reused/local_extra_lf'/Path(x['copied_file']).name).read_bytes();exact=(p/x['copied_file']).read_bytes();ck('materialization.before_pin.'+x['copied_file'],fingerprint(local),x['original_local_identity']);ck('materialization.after_pin.'+x['copied_file'],fingerprint(exact),x['exact_identity']);ck('materialization.unique_LF_inverse.'+x['copied_file'],local,exact+b'\n');rows[-1]['actual']=fingerprint(local);rows[-1]['expected']=fingerprint(exact+b'\n')
    closure=js('EXACT_SOURCE_CLOSURE.json');u=closure['standalone_checked_object_union'];saved=js('FORWARD48_SAVED_INPUT_OBJECTS.json')['saved_pre_post_pinned_dependencies'];ck('closure.not_global_manifest',closure['current_full_original_native_manifest'],None);ck('closure.path_count',len(saved),86);ck('closure.unique_modules',len(u['rows']),86);ck('closure.distinct_modules',len(set(x['module']for x in u['rows'])),86);ck('closure.input_unique_vs_result',[u['unique_input_modules'],u['result_objects'],u['path_count_including_result']],[85,1,87]);ck('closure.one_exact_alias',len(u['aliases']),1);alias=u['aliases'][0];ck('closure.alias_two_paths',len(alias['paths']),2);ck('closure.alias_same_bytes',all(saved[x]==alias['sha256']for x in alias['paths']));ck('closure.every_saved_path_retained',all(any(path in x['paths']and x['sha256']==sha for x in u['rows'])for path,sha in saved.items()))
    ck('definitions.no_new_aliases',re.search(r'(?m)^(?:private )?(?:def|abbrev) (T|R|Q)\b',source)is None);ck('definitions.generic_open',all('open P196.Research.SeventeenOneHistory24' in text(q['source_file'])for q in A['suppliers']));ck('definitions.prior_report_reused',json.loads((root/'reused/DEFINITION_COMPATIBILITY.json').read_text())['failed'],0)
    ck('source.imports',re.findall(r'(?m)^import (.+)$',source),[PT['module'],'SeventeenOneU26OneForward27','SeventeenOneU26OneReturn40FourFifteen48']);ck('audit.imports',re.findall(r'(?m)^import (.+)$',audit),[T['module']]);ck('source.no_trust_escape',re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|opaque|partial|axiom)\b',source)is None);ck('audit.direct_original17',audit.endswith('  '+T['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms '+T['endpoint']+'\n'))
    ck('authority.scope_handoff',[S['owner'],S['scope_event'],S['fence']],['Root468',13343,1]);ck('authority.no_current_execution',all(x==0 for x in S['execution'].values()));ck('authority.source_only',[auth['full_source_compiled'],auth['native_acceptance'],auth['new_object'],auth['control_approval']],[False,False,None,False]);ck('authority.P196',S['P196'],'UNDECIDED')
    author=(root/'REPRODUCED_CURRENT_AUTHOR_DATA.json').read_bytes();ck('author.current_byte_exact',author,(p/'AUTHOR_DATA_REPORT.json').read_bytes());rows[-1]['actual']=fingerprint(author);rows[-1]['expected']=fingerprint((p/'AUTHOR_DATA_REPORT.json').read_bytes());ar=json.loads(author);ck('author.current341',ar['checks'],341);ck('author.no_failures',ar['failed'],0)
    failed=[x['name']for x in rows if not x['passed']]
    return {'schema':1,'status':'PASS_CURRENT_INDEPENDENT_SOURCE_DATA_UNCOMPILED'if not failed else'FAIL_CURRENT_INDEPENDENT_SOURCE_DATA','checks':len(rows),'passed':len(rows)-len(failed),'failed':len(failed),'failed_names':failed,'records':rows,'execution':{'Lean':0,'official_replay':0,'native_controller':0,'original_provider':0,'historical_suite':0,'current_author_DATA_reproduction':1},'prior_completed_definition_checks_reused_without_execution':12}

if __name__=='__main__':
    root=Path(sys.argv[1]);out=Path(sys.argv[2]);report=verify(root);out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({k:report[k]for k in ['status','checks','passed','failed','failed_names']}));sys.exit(bool(report['failed']))
