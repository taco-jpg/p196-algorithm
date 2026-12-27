#!/usr/bin/env python3
"""Pure byte/type/import/provenance DATA checks. Never evaluates Lean or a model."""
import argparse, hashlib, json, pathlib, re
ROOT='research/checkpoints/f86-fourteen-nine-first-departure-source-20261225'
CANDIDATE='f420645ffe127637e981d5424d641d51bb5273ba'
PARENT='44cd8c7877b0561c0d818ab7398b63e20b91a19c'
TREE='79f61ca106543b5d47657b7156ce3706c73a3093'
PACKET='ce09e31d05b435f07764b4cc9066473db132b42f'
def fp(b):
    if isinstance(b,str): b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def git_trees(files):
    trie={}; result={}
    for p,b in files.items():
        cur=trie; parts=p.split('/')
        for x in parts[:-1]:cur=cur.setdefault(x,{})
        cur[parts[-1]]=b
    def visit(cur,prefix):
        rows=[]
        for n,v in cur.items():
            isdir=isinstance(v,dict); sha=visit(v,prefix+n+'/') if isdir else fp(v)['git_blob_sha1']
            mode='40000' if isdir else '100644'; key=n+'/' if isdir else n
            rows.append((key.encode(),mode.encode()+b' '+n.encode()+b'\0'+bytes.fromhex(sha)))
        b=b''.join(v for _,v in sorted(rows)); sha=hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
        result[prefix.rstrip('/')]=sha; return sha
    return visit(trie,''),result
def imports(s):return [x for l in s.splitlines() if l.startswith('import ') for x in l[7:].split()]
def header(s,n):
    m=re.search(r'^(?:private |protected )?(?:theorem|lemma|def) '+re.escape(n)+r'\b',s,re.M)
    return None if m is None else s[m.start():s.index(':=',m.start())].rstrip()
def declarations(s):
    ms=list(re.finditer(r'^(?:(private|protected) )?(def|theorem|lemma) (\w+)\b',s,re.M)); out={}
    for i,m in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else s.index('\n#print axioms',m.start())
        out[m[3]]=dict(kind=m[2],private=m[1]=='private',body=s[m.start():end].strip())
    return out
def run(packet,evidence,reproduced,authority):
    files={str(p.relative_to(packet)):p.read_bytes() for p in packet.rglob('*') if p.is_file()}
    texts={p:b.decode() for p,b in files.items()}; j=lambda p:json.loads(texts[p]); checks=[]
    def eq(n,a,b):checks.append(dict(id=n,passed=a==b,actual=a,expected=b))
    def ok(n,a,d=None):checks.append(dict(id=n,passed=bool(a),detail=d))
    def bound(n,b,r,keys=('bytes','sha256','git_blob_sha1','mode')):
        h=fp(b)
        for k in keys:eq(n+'.'+k,h[k],r[k])
    eq('packet.count',len(files),96)
    ok('packet.no_private_transfer',not any('TRANSFER_PRIVATE' in p for p in files))
    raw=evidence['raw_commit']; tree=evidence['packet_tree']; diff=evidence['compare']
    eq('git.commit',raw['sha'],CANDIDATE);eq('git.parent',[x['sha'] for x in raw['parents']],[PARENT])
    eq('git.whole_tree',raw['tree']['sha'],TREE);eq('git.packet_tree',tree['sha'],PACKET)
    eq('git.not_truncated',tree.get('truncated'),False)
    blobs={x['path']:x for x in tree['tree'] if x['type']=='blob'}
    eq('git.file_set',sorted(blobs),sorted(files))
    for p,b in sorted(files.items()):
        r=blobs[p];f=fp(b)
        eq('git.mode:'+p,r['mode'],'100644');eq('git.size:'+p,r['size'],f['bytes']);eq('git.blob:'+p,r['sha'],f['git_blob_sha1'])
    computed,subtrees=git_trees(files);eq('git.reconstructed_packet',computed,PACKET)
    for r in tree['tree']:
        if r['type']=='tree':eq('git.subtree:'+r['path'],subtrees[r['path']],r['sha'])
    eq('git.compare_head',diff['head'],CANDIDATE);eq('git.compare_base',diff['base'],PARENT);eq('git.additions',len(diff['files']),91)
    early=j('EARLY_SOURCE_READBACK.json'); ep={r['path'] for r in early['files']}
    eq('git.delta_set',sorted(r['filename'] for r in diff['files']),sorted(ROOT+'/'+p for p in files if p not in ep))
    for r in diff['files']:eq('git.delta_added:'+r['filename'],r['status'],'added')
    for r in early['files']:bound('early.unchanged:'+r['path'],files[r['path']],r)
    for r in evidence['directory']:
        p=r['path'][len(ROOT)+1:];expected=fp(files[p])['git_blob_sha1'] if r['type']=='file' else subtrees[p]
        eq('git.directory:'+p,r['sha'],expected)
    for n,count in [('SOURCE_MANIFEST.json',95),('BODY_BINDINGS.json',94)]:
        m=j(n);eq('manifest.count:'+n,len(m['rows']),count)
        eq('manifest.set:'+n,sorted(r['path'] for r in m['rows']),sorted(set(files)-set(m['excluded'])))
        for r in m['rows']:bound('manifest:'+n+':'+r['path'],files[r['path']],r)
    pub=j('PUBLIC_TYPES.json');scope=j('CURRENT_SOURCE_SCOPE.json');dt=j('PUBLIC_TYPE_DELTA.json')
    s=texts[pub['source']['file']];a=texts[pub['audit']['file']]
    bound('target.source',s,pub['source']);bound('target.audit',a,pub['audit'])
    name=pub['endpoint'].rsplit('.',1)[1];st=s.split('theorem '+name,1)[1].split(' := by',1)[0];at=a.split('\nexample',1)[1].split(' :=\n',1)[0]
    eq('type.source',st,pub['complete_source_type']);eq('type.audit',at,pub['complete_literal_audit_type'])
    eq('type.source_hash',fp(st)['sha256'],pub['source_type_sha256']);eq('type.audit_hash',fp(at)['sha256'],pub['literal_audit_type_sha256'])
    for k,v in [('original_binders',17),('original_premises',14),('conclusion_implications',5),('new_universal_premises',0)]:eq('type.'+k,pub[k],v)
    names=[x for n in re.findall(r'\(([\w ]+)\s*:',pub['public_telescope']) for x in n.split()]
    eq('type.binder_names',names,['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
    eq('type.arrow_count',pub['original_five_implications'].count('→'),5)
    prefix=pub['public_telescope']+pub['original_five_implications'];ok('type.source_prefix',st.startswith(prefix));ok('type.audit_prefix',at.startswith(prefix))
    eq('type.delta_telescope',dt['old_telescope'],dt['new_telescope']);eq('type.delta_arrows',dt['old_five_implications'],dt['new_five_implications']);eq('type.delta_current',dt['new_source_type'],st)
    ps=texts['pending/Pruning/Source.lean.txt'];pr=j('pending/Pruning/INDEPENDENT_SOURCE_REVIEW.json');pn=pr['endpoint'].rsplit('.',1)[1]
    pt=ps.split('theorem '+pn,1)[1].split(' := by',1)[0];eq('type.actual_prior',pt,dt['old_source_type'])
    eq('type.prior_telescope',pt[:len(pub['public_telescope'])],pub['public_telescope']);ok('type.prior_conclusion',dt['old_conclusion'] in st)
    pa=texts['pending/Pruning/Audit.lean.txt'].split('\nexample',1)[1].split(' :=\n',1)[0]
    ok('type.prior_literal_authority',dt['old_literal_conclusion'] in pa);ok('type.prior_literal_retained',dt['old_literal_conclusion'] in at)
    ds=declarations(s);body=lambda n:ds[n]['body'].split(':=',1)[1].strip()
    subst=lambda t,e:re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:e.get(m[0],m[0]),t)
    expanded=body('NineFirstDeparture');frame=body('NineFrame');dep=body('DepartureRows')
    for old,i,b in [('NineFrame (columnSum p W) U W L j base delta','(j)','(base)'),('NineFrame (columnSum p W) U W L k b delta','(k)','(b)'),('NineFrame (columnSum p W) U W L (k + 1) (9 - b) delta','(k + 1)','(9 - b)')]:
        eq('expansion.occurrence:'+old,expanded.count(old),1)
        expanded=expanded.replace(old,'('+subst(frame,{'P':'(columnSum p W)','i':i,'base':b,'d':'delta'})+')')
    expanded=expanded.replace('DepartureRows U L j delta',subst(dep,{'i':'j','d':'delta'}))
    expanded=subst(expanded,{'U':'(columnSum d L)'}).replace('columnSum p W j','(columnSum p W) j')
    norm=lambda t:re.sub(r'\s+','',t)
    eq('expansion.from_actual_definitions',norm(expanded),norm(pub['new_expanded_literal_conclusion']))
    ok('expansion.full_audit',pub['new_expanded_literal_conclusion'] in at)
    for n in ['NineFrame','DepartureRows','NineFirstDeparture']:ok('expansion.no_alias:'+n,not re.search(r'\b'+n+r'\b',at))
    eq('audit.examples',a.count('\nexample\n'),1);ok('audit.no_duplicate_intro','intro t ht' not in a)
    ok('audit.direct_application',':=\n  '+pub['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in a)
    eq('audit.axiom_command',a.count('#print axioms '+pub['endpoint']),1);eq('source.axiom_command',s.count('#print axioms '+name),1)
    for word in ['sorry','admit','axiom','native_decide','by_contra','run_tac','unsafe','implemented_by']:ok('source.forbidden:'+word,not re.search(r'\b'+word+r'\b',s))
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000']:eq('source.option:'+option,s.count(option),1)
    eq('source.import',imports(s),['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning'])
    heads=j('PROOF_TYPES.json');eq('declarations.count',len(ds),30);eq('declarations.names',list(ds),[r['name'] for r in heads['declarations']])
    for r in heads['declarations']:
        n=r['name'];d=ds[n];eq('declaration.header:'+n,header(s,n),r['header'])
        eq('declaration.kind:'+n,d['kind'],r['kind']);eq('declaration.private:'+n,d['private'],r['private'])
        eq('declaration.bytes:'+n,fp(d['body'])['bytes'],r['complete_declaration_bytes']);eq('declaration.hash:'+n,fp(d['body'])['sha256'],r['complete_declaration_sha256'])
    eq('declarations.theorems',sum(x['kind']=='theorem' for x in ds.values()),27);eq('declarations.definitions',sum(x['kind']=='def' for x in ds.values()),3)
    copies=j('EXACT_COPIES.json');provider_paths={'Fourth':'pending/Fourth/Source.lean.txt','AcceptedNineCorridor':'reference/AcceptedNineCorridor.lean.txt'}
    eq('copies.count',len(copies['copies']),15)
    for r in copies['copies']:
        n=r['name'];t=r['text'];provider=texts[provider_paths[r['provider']]]
        eq('copy.target_count:'+n,s.count(t),1);eq('copy.provider_count:'+n,provider.count(t),1);bound('copy.span:'+n,t,r)
    for k,p in provider_paths.items():bound('copy.complete_provider:'+k,texts[p],copies['providers'][k])
    composition=j('SOURCE_COMPOSITION.json');eq('adaptations.count',len(composition['adaptations']),2)
    for r in composition['adaptations']:
        n=r['current_name'];ok('adaptation.original:'+n,r['original_text'] in texts[r['provider_file']]);ok('adaptation.current:'+n,r['current_text'] in s)
        bound('adaptation.old:'+n,r['original_text'],r['original_fingerprint']);bound('adaptation.new:'+n,r['current_text'],r['current_fingerprint'])
    api=j('API_BINDINGS.json');eq('api.count',len(api['bindings']),15)
    for r in api['bindings']:eq('api.header:'+r['name'],header(texts[r['file']],r['name']),r['header']);bound('api.body:'+r['name'],files[r['file']],r)
    eq('authority.generic_source_fresh',files['reference/AcceptedNineCorridor.lean.txt'],(authority/'GenericSource.lean.txt').read_bytes())
    eq('authority.generic_admission_fresh',files['authority/AcceptedNineCorridor_NATIVE_ADMISSION.json'],(authority/'GenericAdmission.json').read_bytes())
    adm=j('authority/AcceptedNineCorridor_NATIVE_ADMISSION.json')
    eq('authority.generic_status',adm['status'],'ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM')
    eq('authority.generic_source_owner',adm['source_owner'],'eb858255619becdea31314ffc2a64b1bebcdc62b')
    eq('authority.generic_admission_blob',fp(files['authority/AcceptedNineCorridor_NATIVE_ADMISSION.json'])['git_blob_sha1'],'843341ce19440a8b31a97a131303cd599ebe20ca')
    eq('authority.generic_source_sha',fp(files['reference/AcceptedNineCorridor.lean.txt'])['sha256'],adm['source']['sha256'])
    accepted=j('authority/accepted_source_inputs51.json');bindings=j('ACCEPTED_SOURCE_BINDINGS.json')
    eq('accepted.count',accepted['accepted_count'],51);eq('accepted.rows',len(accepted['imports']),51);eq('accepted.source_count',len(bindings['bindings']),51)
    bmap={r['module']:r for r in bindings['bindings']};graph={};descriptors=[]
    for r in accepted['imports']:
        m=r['module'];b=bmap[m];t=texts[b['path']];f=fp(t)
        eq('accepted.source_bytes:'+m,f['bytes'],r['source']['bytes']);eq('accepted.source_sha:'+m,f['sha256'],r['source']['sha256']);bound('accepted.current_body:'+m,t,b)
        eq('accepted.imports:'+m,imports(t),r['imports']);eq('accepted.bound_imports:'+m,imports(t),b['imports']);eq('accepted.original_mode:'+m,b['original_mode'],r['source'].get('original_mode'))
        graph[m]=imports(t);descriptors.append(dict(module=m,record_sha256=fp(json.dumps(r,sort_keys=True,separators=(',',':'),ensure_ascii=False))['sha256'],record=r))
    pending=j('PENDING_DEPENDENCIES.json');eq('pending.count',len(pending['entries']),2)
    for p in pending['entries']:
        n=p['name'];review=j(p['review']['file']);t=texts[p['source']['file']]
        for role in ['source','audit','review']:bound('pending.'+role+':'+n,files[p[role]['file']],p[role])
        eq('pending.review_status:'+n,review['status'],'PASS_UNCOMPILED');eq('pending.review_commit:'+n,review['candidate']['commit'],p['candidate']['commit'])
        eq('pending.review_source:'+n,review['source']['sha256'],p['source']['sha256']);eq('pending.review_audit:'+n,review['audit']['sha256'],p['audit']['sha256'])
        eq('pending.object_not_promoted:'+n,p['native_acceptance'],None);graph[p['module']]=imports(t)
    graph[pub['module']]=imports(s);closure=j('EXACT_SOURCE_CLOSURE.json');eq('graph.exact',graph,closure['graph']);eq('graph.nodes',len(graph),54)
    seen=set();active=set();order=[];edges=[]
    def walk(m):
        if m in seen or m not in graph:return
        ok('graph.acyclic:'+m,m not in active)
        if m in active:return
        active.add(m)
        for dep in graph[m]:edges.append([m,dep]);walk(dep)
        active.remove(m);seen.add(m);order.append(m)
    walk(pub['module'])
    eq('graph.all_reachable',sorted(seen),sorted(graph));eq('graph.order',order,closure['topological_order'])
    eq('graph.project_edges',sum(b in graph for a,b in edges),90);eq('graph.standard_edges',sum(b not in graph for a,b in edges),5)
    eq('graph.standard_names',sorted({b for a,b in edges if b not in graph}),['Std']);ok('graph.generic_not_imported',not any('OneLowTwoBackNineCorridor' in b for a,b in edges))
    historical=j('historical/Fifth_EXACT_SOURCE_CLOSURE.json');eq('graph.accepted_inherited',closure['accepted_graph'],historical['accepted_graph']);eq('graph.pending_inherited',closure['pending_graph'],historical['pending_graph'])
    for k in ['third','fourteen']:
        r=j('NATIVE_ADMISSION_RESOLUTION.json')[k];bound('admission.record:'+k,files[r['file']],r)
    for token in ['have hindex : L - 1 - i = L - (i + 1)','have hSelected : columnSum d L (W - 1) = 7','exact hs.symm.trans hUone','first_departure (columnSum p W) (columnSum d L) W L 15 (W - 1)','NineFrame P U W L (i + 1) (9 - base) d','base ≤ U i + 1','induction gap with']:
        ok('proof.reviewed_join:'+token,token in s)
    for k,v in scope['operations'].items():eq('scope.no_execution:'+k,v,0)
    eq('scope.native_pending',scope['native_acceptance'],None);eq('scope.new_object_absent',scope['new_object'],None)
    eq('author.reproduction',reproduced,j('AUTHOR_DATA_CHECKS.json'));eq('author.check_count',reproduced['check_count'],1067);eq('author.failed',reproduced['failed'],[])
    def compact(x):
        if isinstance(x,bytes):return fp(x)
        if isinstance(x,str) and len(x)>500:return dict(text_identity=fp(x))
        if isinstance(x,(dict,list)) and len(json.dumps(x,ensure_ascii=False,default=str))>1500:return dict(canonical_json_identity=fp(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,default=str)))
        return x
    out=[{('pass' if k=='passed' else k):compact(v) for k,v in x.items()} for x in checks];failed=[x for x in out if not x['pass']]
    return dict(schema=1,status='PASS_INDEPENDENT_DATA' if not failed else 'FAIL_INDEPENDENT_DATA',candidate=CANDIDATE,check_count=len(out),failed=failed,checks=out,
        complete_bodies=[dict(path=p,**fp(b)) for p,b in sorted(files.items())],accepted_provider_record_bindings=descriptors,
        limitations=['Pure DATA; no Lean elaboration, axiom computation or model evaluation.','Historical dependency labels are retained; no later admission inferred.','The Fourth copy path requires the separately requested metadata correction before final source approval.'])
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('packet');ap.add_argument('evidence');ap.add_argument('reproduced');ap.add_argument('authority');ap.add_argument('output');a=ap.parse_args()
    result=run(pathlib.Path(a.packet),json.loads(pathlib.Path(a.evidence).read_text()),json.loads(pathlib.Path(a.reproduced).read_text()),pathlib.Path(a.authority))
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],checks=result['check_count'],failed=result['failed']),ensure_ascii=False))
