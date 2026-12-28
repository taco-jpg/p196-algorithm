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
    T=js('PUBLIC_TYPES.json');C=js('PUBLIC_COMPOSITION.json');A=js('ACTUAL51_APPLICATIONS.json');S=js('SOURCE_SCOPE.json');authority=js('SOURCE_AUTHORITY.json')
    source=text(T['source']['file']);audit=text(T['audit']['file']);name=T['endpoint'].split('.')[-1]
    PT=js('reference/ParentPublicTypes.json');PC=js('reference/ParentPublicComposition.json');PR=js('reference/ParentIndependentSourceReview.json')
    parent=text('reference/ParentUniformEntrySource.lean.txt');parent_audit=text('reference/ParentUniformEntryAudit.lean.txt')
    raw=json.loads((root/'state/ACTUAL_RAW_COMMIT.json').read_text());tree=json.loads((root/'state/ACTUAL_PACKET_TREE.json').read_text());outside=json.loads((root/'state/ACTUAL_OUTSIDE_TREE_BINDINGS.json').read_text())
    ck('candidate.commit',raw['sha'],'ed1deb6b6633c03d0c6693061b3b7ff756d540a4');ck('candidate.whole_tree',raw['tree']['sha'],'7ac656074984e52acbc752562bcc22660d1a3d1a');ck('candidate.sole_parent',[x['sha']for x in raw['parents']],['146627920cf02dc3e5644caeff3427b8f58aea14'])
    ck('candidate.packet_tree',tree['sha'],'e2872b5efa89ef6afcb6e6989a54e9c45439bfe6');ck('candidate.untruncated',tree.get('truncated'),False);ck('candidate.outside_comparisons',len(outside['levels']),3)
    for x in outside['levels']:ck('candidate.outside_equal.'+str(x['level']),x['outside_equal'])
    leaves=[x for x in tree['tree']if x['type']=='blob'];ck('candidate.leaf_count',len(leaves),45)
    ck('candidate.exact_local_paths',sorted(str(f.relative_to(p))for f in p.rglob('*')if f.is_file()),sorted(x['path']for x in leaves))
    for x in leaves:
        f=fingerprint((p/x['path']).read_bytes());ck('input.git_identity.'+x['path'],[f['git_blob_sha1'],f['bytes'],f['mode']],[x['sha'],x['size'],x['mode']])
    for key in ['source','audit']:
        expected=T[key];ck('current.'+key+'.identity',fingerprint((p/expected['file']).read_bytes()),{k:expected[k]for k in ['bytes','sha256','git_blob_sha1','mode']})
    current_h=header(source,name);parent_h=header(parent,PT['endpoint'].split('.')[-1]);current_args,telescope,body=binders(current_h);parent_args,parent_tel,parent_body=binders(parent_h)
    eqtext('public.extracted_header',current_h,T['full_type']);eqtext('parent.extracted_header',parent_h,PT['full_type']);eqtext('public.exact_17_telescope',telescope,parent_tel)
    ck('public.original_argument_names',[n for n,t in current_args],['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('public.binder_count',len(current_args),17);ck('public.premise_count',sum(n not in ['t','d','L']for n,t in current_args),14)
    ck('public.no_new_premise',T['new_public_premises'],0);ck('scope.no_new_premise',S['additional_public_premises'],0)
    eqtext('public.prefix_same_source_literal',C['original_prefix'],PT['full_type'][:len(C['original_prefix'])]);ck('public.prefix_five_implications',C['original_prefix'][len(T['public_telescope']):].count('→'),5)
    eqtext('parent.complete_source_goal',parent_h[len(C['original_prefix']):],C['parent_source_goal']);eqtext('parent.complete_literal_goal',PT['full_literal_type'][len(C['original_prefix']):],C['parent_literal_goal'])
    eqtext('public.exact_source_composition',current_h,C['original_prefix']+'    ('+C['parent_source_goal']+') ∧\n    '+C['new_guarded_appendix'])
    eqtext('public.exact_expanded_audit_composition',T['full_literal_type'],C['original_prefix']+'    ('+C['parent_literal_goal']+') ∧\n    '+C['new_guarded_appendix'])
    audit_start=audit.index('example')+len('example');audit_end=audit.index(' :=',audit_start)
    eqtext('audit.actual_complete_literal_type',audit[audit_start:audit_end],T['full_literal_type']);ck('audit.parent_literal_occurs_once',T['full_literal_type'].count(C['parent_literal_goal']),1)
    ck('parent.genuine_reviewer',PR['reviewer']['agent'],'cap_continuation');ck('parent.genuine_candidate',PR['candidate']['commit'],authority['parent']['commit']);ck('parent.genuine_source_only',PR['status'],'PASS_UNCOMPILED');ck('parent.not_compiled',PR['compiled'],False);eqtext('parent.review_complete_type',PR['complete_source_type'],parent_h);eqtext('parent.review_full_literal',PR['complete_literal_audit_type'],PT['full_literal_type'])
    old_append=PC['current_guarded_appendix'];eqtext('parent.appendix_exact',C['old_guarded_appendix'],old_append)
    old_arrows=split_top(remove_outer(old_append),'→');new_arrows=split_top(remove_outer(C['new_guarded_appendix']),'→');ck('appendix.nine_old_guards',len(old_arrows)-1,9);ck('appendix.guard_preservation',[norm(x)for x in new_arrows[:-1]],[norm(x)for x in old_arrows[:-1]])
    old_at=old_arrows[-1].index('∃');new_at=new_arrows[-1].index('∃');old_terms=split_top(old_arrows[-1][:old_at].strip().rstrip('∧').strip(),'∧');new_terms=split_top(new_arrows[-1][:new_at].strip().rstrip('∧').strip(),'∧');ck('appendix.three_exclusions_before_exists',len(new_terms),3);ck('appendix.prior_exclusions',[norm(x)for x in new_terms],[norm(x)for x in old_terms])
    old_ex=old_arrows[-1][old_at:];new_ex=new_arrows[-1][new_at:];old_comma=old_ex.index(',');new_comma=new_ex.index(',');eqtext('appendix.exact_same_existential_binders',new_ex[:new_comma],old_ex[:old_comma]);ck('appendix.same_a_p_V_W',norm(new_ex[:new_comma]),'∃ (a p : Nat → Nat) (V W : Nat)')
    new_parts=split_top(remove_outer(new_ex[new_comma+1:]),'∧');ck('appendix.old_body_and_extension',len(new_parts),2);ck('appendix.complete_same_witness_body',norm(remove_outer(new_parts[0])),norm(remove_outer(old_ex[old_comma+1:])));ck('appendix.branch_as_right_conjunct',norm(remove_outer(new_parts[1])),norm(remove_outer(C['new_conditional_branch'])))
    branch=split_top(remove_outer(new_parts[1]),'→');ck('appendix.five_returned_guards',list(map(norm,branch[:-1])),['Q (columnSum d L) L 23 = 1','Q (columnSum d L) L 24 = 9','Q (columnSum d L) L 25 = 9','columnSum d L 26 = 9','columnSum d L 28 = 1']);branches=split_top(remove_outer(branch[-1]),'∧');ck('appendix.two_exit_implications',len(branches),2)
    current_proof=source[source.index(' := by',source.index('theorem '+name)):source.index('\n\n#print axioms',source.index('theorem '+name))]
    eqtext('public.complete_proof_exact',current_proof,C['proof'].rstrip())
    ck('proof.parent_17_plus_five',C['proof'].count('t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine'),1)
    ck('proof.parent_direct_conjunct','refine ⟨hPrevious, ?_⟩'in C['proof']);ck('proof.one_witness_extraction',C['proof'].count('obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hEntryBody⟩'),1);ck('proof.return_exact_existing_body','a, p, V, W, hEntryBody, ?_⟩'in C['proof'])
    derived=C['exact_49_derivation_span'];ck('proof.derivation_in_parent_once',PC['public_proof'].count(derived),1);ck('proof.derivation_in_current_once',C['proof'].count(derived),1);ck('proof.forward_projection','have hBody := hEntryBody.1\n'+derived in C['proof'])
    decls=list(re.finditer(r'(?m)^(private theorem|theorem) ([A-Za-z0-9_]+)',source));ck('source.exact_declarations',[(m[1],m[2])for m in decls],[('private theorem','row_bit'),('private theorem','seven_index'),('private theorem','actual_growing_data'),('theorem',name)])
    for i,d in enumerate(decls[:3]):
        span=source[d.start():decls[i+1].start()].strip();expected=next(x['span']for x in js('EXACT_COPIES.json')['private_rows']if x['name']==d[2]).strip();eqtext('private.exact_body.'+d[2],span,expected);ck('private.parent_contains.'+d[2],expected in parent)
    common=A['complete_common49'];PA=js('reference/ParentActual49Application.json');ck('argument.common49_reuse',common,PA['rows']);ck('argument.common49_count',len(common),49)
    for index,supplier in enumerate(A['suppliers']):
        key=supplier['key'];src=text(supplier['source']);aud=text(supplier['audit']);short=supplier['short_endpoint'];h=header(src,short);lit=header(aud,'literal_'+short);formal,_,_=binders(h);literal_formal,_,lit_body=binders(lit)
        ck(key+'.formal_count',len(formal),51);ck(key+'.literal_binders',[(n,norm(t))for n,t in literal_formal],[(n,norm(t))for n,t in formal]);ck(key+'.common49_formals',[n for n,t in formal[:49]],[x['formal']for x in common]);ck(key+'.two_new_formals',[n for n,t in formal[49:]],['hOne','hNine'if key=='nine'else'hFourteen'])
        start=C['proof'].index(supplier['endpoint'])+len(supplier['endpoint']);end=C['proof'].index('\n  · intro hU29fourteen',start)if index==0 else len(C['proof']);actual=terms(C['proof'][start:end]);expected=[x['actual']for x in common]+['hU28one','hU29nine'if key=='nine'else'hU29fourteen'];ck(key+'.actual_count',len(actual),51)
        for i,(got,want)in enumerate(zip(actual,expected),1):ck(key+'.argument.'+str(i),got,want)
        expanded=re.sub(r'\b(A|P|U)\b',lambda m:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[m[0]],lit_body[1:].strip())
        b=split_top(remove_outer(branches[index]),'→');ck(key+'.one_exit_guard',len(b),2);ck(key+'.actual_exit_guard',norm(b[0]),'columnSum d L 29 = '+('9'if key=='nine'else'14'));ck(key+'.complete_literal_supplier_result',norm(remove_outer(b[1])),norm(remove_outer(expanded)));ck(key+'.no_new_opaque_alias',re.search(r'\b(Matched|SixteenExitRows|FourteenNextValues|FourteenAncestorRows)\b',expanded)is None)
        v=js(supplier['receipt']);ck(key+'.saved_status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT');ck(key+'.saved_source',fingerprint(src.encode()),v['source']);ck(key+'.saved_literal_audit',fingerprint(aud.encode()),v['audit']);ck(key+'.saved_stage_names',[x['stage']for x in v['stages']],['compile','official_replay','imported_audit']);ck(key+'.saved_axioms',sorted(v['axioms']),['Classical.choice','Quot.sound','propext'])
        for st in v['stages']:
            prefix=key+'.saved.'+st['stage'];ck(prefix+'.success',[st['returncode'],st['timed_out']],[0,False]);ck(prefix+'.bounded',0<st['seconds']<60);ck(prefix+'.same_object',st['object'],v['object']);ck(prefix+'.all_inputs_unchanged',[st['dependency_objects_unchanged'],st['foundation_unchanged'],st['runtime_unchanged']],[True,True,True]);ck(prefix+'.whole_log',fingerprint((p/('reference/'+key+'_'+st['log'])).read_bytes()),st['log_binding'])
        ck(key+'.empty_replay',text('reference/'+key+'_official_replay.log'),'')
    ck('source.imports',re.findall(r'(?m)^import (.+)$',source),[PT['module'],'NormalSixteenExit','NormalOneFourteenCompletePorts']);ck('audit.imports',re.findall(r'(?m)^import (.+)$',audit),[T['module']]);ck('source.no_trust_escape',re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|opaque|partial|axiom)\b',source)is None)
    ck('audit.direct_17_arg_application',audit.endswith('  '+T['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms '+T['endpoint']+'\n'))
    for key in ['compiled','native_acceptance','control_approval']:ck('authority.'+key,authority['full_source_compiled'if key=='compiled'else key],False)
    ck('authority.no_new_object',authority['new_object'],None);ck('scope.P196',S['P196'],'UNDECIDED');ck('scope.execution_zero',all(v==0 for v in S['execution'].values()));ck('closure.not_operational_manifest',js('EXACT_SOURCE_CLOSURE.json')['current_full_original_native_manifest'],None)
    author=(root/'REPRODUCED_CURRENT_AUTHOR_DATA.json').read_bytes();ck('author.current_exact_reproduction',author,(p/'AUTHOR_DATA_REPORT.json').read_bytes());rows[-1]['actual']=fingerprint(author);rows[-1]['expected']=fingerprint((p/'AUTHOR_DATA_REPORT.json').read_bytes());ar=json.loads(author);ck('author.current_count',ar['checks'],263);ck('author.current_failed',ar['failed'],0)
    failed=[x['name']for x in rows if not x['passed']]
    return {'schema':1,'status':'PASS_CURRENT_INDEPENDENT_SOURCE_DATA_UNCOMPILED'if not failed else'FAIL_CURRENT_INDEPENDENT_SOURCE_DATA','checks':len(rows),'passed':len(rows)-len(failed),'failed':len(failed),'failed_names':failed,'records':rows,'execution':{'Lean':0,'official_replay':0,'native_controller':0,'original_provider':0,'historical_suite':0,'current_author_DATA_reproduction':1}}

if __name__=='__main__':
    root=Path(sys.argv[1]);out=Path(sys.argv[2]);report=verify(root);out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({k:report[k]for k in ['status','checks','passed','failed','failed_names']}));sys.exit(bool(report['failed']))
