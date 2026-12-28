"""Bounded independent source integration review. No Lean/Node/provider execution."""
import hashlib, json, pathlib, re

BASE = pathlib.Path(__file__).parent
ROOTS = {
    'column24': pathlib.Path('/workspace/scratch/audit-seventeen-one-column24-consumer-0001/packet'),
    'forward26': pathlib.Path('/workspace/scratch/audit-seventeen-one-forward26-consumer-0001/packet'),
    'parent': pathlib.Path('/home/agent/cap_seventeen_rows_review_0001/current'),
}

def fp(b):
    if isinstance(b, str): b=b.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(), git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), mode='100644')

def read(key, path):
    p=ROOTS[key]/path
    if p.is_file(): return p.read_text()
    if path.startswith('parent/'):
        return read('column24' if key=='forward26' else 'parent', path[7:])
    raise FileNotFoundError(str(p))

def tree_hash(rows):
    node={}
    for r in rows:
        parts=r['path'].split('/'); n=node
        for part in parts[:-1]: n=n.setdefault(part,{})
        n[parts[-1]]=(r['mode'],r.get('sha',r.get('git_blob_sha1')))
    def go(n):
        entries=[]
        for name,v in n.items():
            mode,h=('40000',go(v)) if isinstance(v,dict) else v
            entries.append((name+('/' if mode=='40000' else ''),mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(h)))
        b=b''.join(v for _,v in sorted(entries))
        return hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
    return go(node)

def declaration(s,name):
    m=re.search(r'(?m)^(?:private )?(?:theorem|def|abbrev) '+re.escape(name)+r'(?=\s|\()',s)
    if m is None: raise ValueError('Missing '+name)
    tail=s[m.start():]
    end=re.search(r'\n(?=(?:private )?(?:theorem|def|abbrev) |#print axioms|end )',tail)
    return tail[:end.start() if end else len(tail)].rstrip('\n')+'\n'

def whole_type(s,name):
    at=s.index('theorem '+name)+len('theorem '+name)
    return s[at:s.index(' := by',at)]

def audit_type(s):
    at=s.index('example')+7
    return s[at:s.index(' := by',at)]

def unparen(s):
    s=s.strip()
    while s.startswith('(') and s.endswith(')'):
        d=0; complete=True
        for i,c in enumerate(s):
            d+=(c=='(')-(c==')')
            if d==0 and i<len(s)-1: complete=False;break
        if not complete: break
        s=s[1:-1].strip()
    return s

def top_split(s,sep='∧'):
    s=unparen(s);depth=0;start=0;out=[]
    for i,c in enumerate(s):
        if c=='(': depth+=1
        elif c==')': depth-=1
        elif c==sep and depth==0: out.append(s[start:i].strip());start=i+1
    return out+[s[start:].strip()]

def compact(s): return re.sub(r'\s+','',unparen(s))
def subst(s):
    for a,b in [('A','(columnSum a V)'),('P','(columnSum p W)'),('U','(columnSum d L)')]:
        s=re.sub(r'\b'+a+r'\b',lambda _:b,s)
    return s

def review(key):
    records=[]
    def check(name,ok,detail=None):
        r={'name':name,'pass':bool(ok)}
        if detail is not None:r['detail']=detail
        records.append(r)
    J=lambda p:json.loads(read(key,p))
    auth=json.loads((BASE/key/'AUTHENTICATED_GIT_INPUT.json').read_text())
    rows=[r for r in auth['actual_recursive_packet']['tree'] if r['type']=='blob']; actual={r['path']:r for r in rows}
    check('immutable:packet-not-truncated',auth['actual_recursive_packet']['truncated'] is False)
    check('immutable:complete-Git-tree',tree_hash(rows)==auth['candidate']['packet_tree'])
    spine=auth['path_spine'];check('immutable:raw-and-path-spine',auth['raw']['tree']['sha']==auth['candidate']['whole_tree']==spine[0]['tree'] and spine[0]['entry']['sha']==spine[1]['tree'] and spine[1]['entry']['sha']==spine[2]['tree'] and spine[2]['entry']['sha']==auth['candidate']['packet_tree'])
    m=J('SOURCE_PACKET_MANIFEST.json');g=m.get('parent',m.get('parent_graft')); own=m['own_rows']+[{'path':'SOURCE_PACKET_MANIFEST.json',**fp(read(key,'SOURCE_PACKET_MANIFEST.json'))}]
    check('immutable:sole-parent',len(auth['raw']['parents'])==1 and auth['raw']['parents'][0]['sha']==g['commit'])
    check('immutable:manifest-exact-complete-leaf-set',set(actual)=={r['path'] for r in own+g['rows']})
    coverage=[]
    for r in own:
        body=read(key,r['path']);p=fp(body);git=actual[r['path']]
        check('whole-current:'+r['path'],all(p[x]==r[x] for x in p) and git['sha']==p['git_blob_sha1'] and git['size']==p['bytes'] and git['mode']==p['mode'])
        coverage.append({'path':r['path'],**p,'coverage':'COMPLETE_LOCAL_BODY_AUTHENTICATED_BY_CURRENT_IMMUTABLE_GIT_BLOB'})
    check('immutable:entire-parent-tree',tree_hash([{**r,'path':r['path'][7:]} for r in g['rows']])==g['packet_tree'])
    check('immutable:parent-rows-byte-identities',all(actual[r['path']]['sha']==r['git_blob_sha1'] and actual[r['path']]['size']==r['bytes'] and actual[r['path']]['mode']==r['mode'] for r in g['rows']))
    recipe=J('AUTHOR_DATA_INPUT_RECIPE.json')
    for r in recipe['inputs']:
        p=fp(read(key,r['path']));git=actual[r['path']]
        check('ordered-required-body:'+r['path'],all(p[x]==r[x] for x in ['bytes','sha256','git_blob_sha1']) and git['sha']==p['git_blob_sha1'] and git['size']==p['bytes'])
    P=J('PUBLIC_TYPES.json');C=J('PUBLIC_COMPOSITION.json');N=J('NEW_PROOF_BINDINGS.json');S=J('SOURCE_SCOPE.json');B=J('EXACT_PRIVATE_COPIES.json');G=J('EXACT_SOURCE_CLOSURE.json')
    source=read(key,recipe['source']);audit=read(key,'draft/FullTypeAudit.lean.txt');ep=P['endpoint'].split('.')[-1]
    parentP=J('parent/PUBLIC_TYPES.json');parentKey='parent' if key=='column24' else 'column24'
    parentSource=read(parentKey, next(r['path'] for r in json.loads(read(parentKey,'SOURCE_PACKET_MANIFEST.json'))['own_rows'] if r['path'].startswith('draft/') and r['path']!='draft/FullTypeAudit.lean.txt'))
    parentAudit=read(parentKey,'draft/FullTypeAudit.lean.txt')
    st=whole_type(source,ep);at=audit_type(audit);pst=whole_type(parentSource,parentP['endpoint'].split('.')[-1]);pat=audit_type(parentAudit)
    check('full-type:source',st==P['complete_source_type']==P['full_type'])
    check('full-type:literal-audit',at==P['complete_literal_audit_type']==P['full_literal_type'])
    check('full-type:actual-parent-source-and-literal',pst==parentP['complete_source_type'] and pat==parentP['complete_literal_audit_type'])
    check('full-type:exact-source-audit-pins',fp(source)==P['source'] and fp(audit)==P['audit'])
    check('full-type:fresh-Git-source-audit-joins',all(fp(s)[x]==auth[a][x] for s,a in [(source,'fresh_source_read'),(audit,'fresh_audit_read')] for x in ['bytes','sha256','git_blob_sha1']))
    check('boundary:17-14-five-no-extra', [P[x] for x in ['original_binders','original_premises','conclusion_implications','new_public_premises']]==[17,14,5,0])
    check('boundary:whole-initial-telescope',P['public_telescope']==parentP['public_telescope'] and st.startswith(P['public_telescope']))
    marker='columnSum d L 9 = 17 →\n'; cut=pst.index(marker)+len(marker);acut=pat.index(marker)+len(marker)
    prefix=pst[:cut];pp=pst[cut:];pa=pat[acut:]
    check('boundary:initial-five-implications',prefix==pat[:acut] and st.startswith(prefix) and at.startswith(prefix))
    src_parts=top_split(st[len(prefix):]);aud_parts=top_split(at[len(prefix):]);appendix=P['same_witness_appendix']
    check('boundary:entire-parent-source-first-conjunct',len(src_parts)==2 and compact(src_parts[0])==compact(pp) and P['whole_parent_source_conclusion']==pp)
    check('boundary:entire-expanded-parent-audit-first-conjunct',len(aud_parts)==2 and compact(aud_parts[0])==compact(pa) and P['whole_parent_literal_conclusion']==pa)
    check('boundary:identical-new-source-literal-appendix',compact(src_parts[1])==compact(aud_parts[1])==compact(appendix))
    check('boundary:expanded-audit-no-three-retained-aliases',not re.search(r'\b(?:NineteenSupport|NinePlateau|TwentiethMiddleRows)\b',at) and st!=at)
    check('boundary:sole-parent-import',re.findall(r'^import (.+)$',source,re.M)==[parentP['module']])
    check('boundary:literal-target-import',re.findall(r'^import (.+)$',audit,re.M)==[P['module']])
    check('boundary:one-public-theorem',re.findall(r'^theorem (\w+)',source,re.M)==[ep])
    check('boundary:no-placeholders-or-new-axioms',not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe)\b',source) and not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe)\b',audit))
    check('boundary:literal-example-applies-original-seventeen',('exact '+P['endpoint']+' t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree') in audit)
    copies=B.get('copies',B.get('rows'));visibility=0
    for r in copies:
        before=r.get('source',r.get('before'));after=r.get('current',r.get('after'));vis=r.get('visibility_changed',r.get('visibility_only'));visibility+=vis
        check('complete-copy:'+r['name'],declaration(read(key,r['provider']),r['name'])==before and declaration(source,r['name'])==after and after==('private '+before if vis else before) and fp(before)==r.get('source_pin',r.get('before_pin')) and fp(after)==r.get('current_pin',r.get('after_pin')))
    extras=N.get('new_private',N.get('new_private_proofs'))
    check('private:exact-copy-inventory',len(copies)==B['count']==(19 if key=='column24' else 21) and visibility==(4 if key=='column24' else 9))
    check('private:only-declared-new-proofs',len(extras)==(1 if key=='column24' else 0) and set(re.findall(r'^private theorem (\w+)',source,re.M))=={r['name'] for r in copies}|{r['name'] for r in extras})
    for r in extras:
        d=declaration(source,r['name']);check('new-private:'+r['name'],d==r['declaration'] and all(fp(d)[x]==r[x] for x in fp(d)))
    pub=declaration(source,ep);proof=pub.split(' := by\n',1)[1];metaproof=C.get('proof',C.get('public_proof'))
    check('public:complete-proof-binding',proof==metaproof and fp(proof)==(N['public_proof'] if key=='column24' else C['public_proof_pin']))
    check('public:no-omega-or-enumeration',not re.search(r'\b(?:omega|interval_cases|native_decide|decide\s*\+kernel)\b',proof))
    check('public:original-parent-application',parentP['endpoint'] in proof and 't ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine' in proof and 'refine ⟨hPrevious, ?_⟩' in proof)
    check('public:same-existential-witnesses', 'a, p, V, W, hBody⟩ := hExisting' in proof and 'a, p, V, W, hBody, ?_⟩' in proof)
    check('public:conditional-after-same-witness',appendix.index('∃ (a p')<appendix.index('Q (columnSum d L) L 23 = 1 →') and proof.index('a, p, V, W, hBody, ?_⟩')<proof.index('intro hQ23one'))
    oldbody=C.get('old_witness_body',C.get('parent_same_witness_body'))
    check('public:complete-old-witness-body-retained','        (\n'+oldbody+'\n        ) ∧' in appendix)
    check('public:same-canonical-history-admissibility',all(t in proof for t in ['NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V','NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W','NormalizationBridge.canonical_admissible (orbit 196 t) d L','actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal']))
    if key=='column24':
        check('column24:three-exact-correlated-rows',C['column24_rows']==[[7,17,14,9,9,0,0,1],[8,18,16,14,8,0,1,0],[8,18,16,14,9,0,1,1]])
        check('column24:all-ten-other-Q23-rows-excluded-by-equality',len(re.findall(r'False.elim',proof))==10 and C['excluded_q23_equalities']==[2,6,7,8,10,11,12,15,16,17])
        check('column24:matched-history-48-arguments',len(N['checked_history_application'])==48 and [r['parameter'] for r in N['checked_history_application'][:6]]==['A','P','U','V','W','L'])
        call='same_one_correlated24 '+' '.join(r['actual'] for r in N['checked_history_application'])
        check('column24:complete-ordered-history-application',re.sub(r'\s+',' ',call).strip() in re.sub(r'\s+',' ',proof))
        check('column24:Q19-derived-from-retained-middle-rows','middle_eleven_twelve_q19' in proof and 'hRows' in proof and 'unfold TwentiethMiddleRows at hRows\n  omega' in extras[0]['declaration'])
        check('column24:complete-history-conclusion-in-source-and-audit',C['instantiated_correlated_conclusion']==subst(C['generic_correlated_conclusion']) and C['instantiated_correlated_conclusion'] in st and C['instantiated_correlated_conclusion'] in at)
        newjoins=[('same_one_correlated24','generic_correlated_conclusion')]
    else:
        check('forward26:checked-column25-same-ancestor-call','same_one_correlated25 (columnSum a V) (columnSum p W) (columnSum d L)' in proof and 'hA0 hA23 hAl24 hPl24 hcU hcT hcR hR23 hRows24' in proof)
        check('forward26:second-column25-branch-excluded-by-bit-bound','Nat.add_le_add_left hBit 1' in proof and '(9 : Nat) ≤ 2' in proof)
        check('forward26:no-new-column26-premise','intro hQ24nine hQ25nine' in proof and appendix.index('Q (columnSum d L) L 24 = 9 →')<appendix.index('Q (columnSum d L) L 25 = 9 →'))
        check('forward26:actual-future-row-call','one_nine_nine_future25_forced_carries (Q (columnSum d L) L) L' in proof and 'hQ20twelve hQ21ten hQ22seventeen hQ23one hQ24nine hQ25nine' in proof)
        check('forward26:matched-current-three-row-projection','hOne24.1 hOne24.2.1 hR23 hOne24.2.2 hU25 hT25 hR25 hUh26 hTh26 hRh26' in proof)
        check('forward26:two-future-cuts-explicit','refine ⟨hFuture.1, hFuture.2, ?_⟩' in proof)
        check('forward26:full-seven-row-provider-result','same_nine_nine_forward26_seven_rows (columnSum d L) L' in proof and C['column26_instantiated_conclusion'] in st and C['column26_instantiated_conclusion'] in at)
        api=N['new_core_api'];check('forward26:exact-core-Nat-header',fp(read(key,api['file']))==api['source'] and read(key,api['file']).count(api['header'])==1)
        newjoins=[('same_one_correlated25','column25_generic_conclusion'),('same_nine_nine_forward26_seven_rows','column26_generic_conclusion')]
    for name,field in newjoins:
        d=declaration(source,name);header=d[:d.index(' := by')];conclusion=header[header.rindex(') :\n')+5:]
        check('provider-full-conclusion:'+name,compact(conclusion)==compact(C[field]))
        instfield={'generic_correlated_conclusion':'instantiated_correlated_conclusion','column25_generic_conclusion':'column25_instantiated_conclusion','column26_generic_conclusion':'column26_instantiated_conclusion'}[field]
        check('provider-same-substitution:'+name,C[instfield]==subst(C[field]) and C[instfield] in appendix)
    E=J('COMPONENT_EVIDENCE_BINDINGS.json');components=E.get('components',E.get('rows'))
    for r in components:
        label=r.get('key')
        if key=='column24':
            refs=r['references'];v=J(refs['verification']['path']);good=all(all(fp(read(key,x['path']))[z]==x[z] for z in ['bytes','sha256','git_blob_sha1']) for x in refs.values());stages=r['saved_stages']; obj=r['object']
        else:
            v=J(r['verification_file']);good=fp(read(key,r['reference_source']))==r['source'] and fp(read(key,r['reference_audit']))==r['audit'];stages=r['successful_stages'];obj=r['object']
        check('component:exact-frozen-text-bindings:'+label,good)
        check('component:three-saved-stages-only:'+label,len(stages)==3 and [x['stage'] for x in stages]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and x['timed_out'] is False for x in stages))
        check('component:standard-axioms-no-full-consumer-acceptance:'+label,set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} and (r.get('full_consumer_compiled') is False if key=='column24' else r['component_success_does_not_compile_current_consumer'] is True))
        check('component:object-present-in-verbatim-verification:'+label,obj['sha256'] in read(key, r['references']['verification']['path'] if key=='column24' else r['verification_file']))
    check('closure:historical-publication-scope', [G['accepted_inputs'],len(G['pending_suppliers']),G['target_modules'],G['total_nodes'],G['project_edges'],G['standard_edges']]==([62,8,1,71,108,5] if key=='column24' else [62,9,1,72,109,5]))
    check('scope:source-only-native-zero',S['native_acceptance'] is False and S['accepted_pool_change']==0 and S['P196']=='UNDECIDED' and all(x==0 for x in S['execution'].values()))
    report=J('AUTHOR_DATA_REPORT.json'); rr=report.get('checks',report.get('records'))
    check('saved-author:complete-authenticated-records-no-rerun',report['check_count']==len(rr)==(346 if key=='column24' else 504) and all(r['pass'] is True for r in rr) and report.get('failure_count',report.get('failed'))==0)
    rb=json.loads((ROOTS[key].parent/'readback/SOURCE_READBACK.json').read_text())
    check('author-readback:actual-current-locator',rb['candidate']['commit']==auth['candidate']['commit'] and rb['candidate']['packet_tree']==auth['candidate']['packet_tree'])
    check('author-readback:whole-authenticated-body',fp((ROOTS[key].parent/'readback/SOURCE_READBACK.json').read_bytes())['sha256']==auth['author_readback']['sha256'])
    failed=[r for r in records if not r['pass']]
    result={'schema':1,'status':'PASS_SOURCE_ONLY_INDEPENDENT_DATA' if not failed else 'FAIL','candidate':auth['candidate'],'check_count':len(records),'failed':len(failed),'records':records,'failures':failed,'current_whole_body_coverage':coverage,'actual_leaf_count':len(rows),'parent_identity_reuses':len(g['rows']),'execution':{'independent_source_data':1,'author_suite_rerun':0,'old_source_suite_rerun':0,'lean':0,'checker':0,'provider_original':0,'native':0},'qualification':'Structural/source-integration review; full original196 endpoint remains uncompiled. Saved component stages are authenticated as prior evidence, not rerun.'}
    (BASE/key/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    return {'key':key,'checks':len(records),'failed':len(failed),'failures':failed}

if __name__=='__main__':
    print(json.dumps([review(k) for k in ['column24','forward26']],ensure_ascii=False))
