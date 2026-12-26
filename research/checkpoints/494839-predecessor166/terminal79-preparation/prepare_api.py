from pathlib import Path
import re,json,hashlib
R=Path(__file__).resolve().parent
W=R.parent
def pin(v):
    b=v.encode() if isinstance(v,str) else v
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(n,v):
    p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');return pin(p.read_bytes())
def record(file,name,module):
    src=(R/file).read_text();cmd=re.compile(r'(?m)^(?:(?:private|protected|noncomputable)\s+)?(def|theorem|structure|inductive|elab)\s+(?:"([^"\n]+)"|([^\s(:]+))')
    ms=list(cmd.finditer(src));found=[(i,m) for i,m in enumerate(ms) if (m.group(2) or m.group(3)).strip()==name];assert len(found)==1,(file,name,len(found))
    i,m=found[0];end=ms[i+1].start() if i+1<len(ms) else len(src);tail=src[m.start():end]
    stop=re.search(r'(?m)^(?:/--|/-!|#print\b|end\b|namespace\b|set_option\b)',tail)
    if stop:end=m.start()+stop.start()
    full=src[m.start():end].rstrip()+'\n';kind=m.group(1)
    if kind=='theorem':z=re.search(r'\s:=\s+by\b',full)
    elif kind in ['structure','inductive']:z=re.search(r'\swhere\b',full)
    elif kind=='elab':z=re.search(r'\s=>\s+do\b',full)
    elif name in ['norm','members','contains']:z=re.search(r'\n(?=\s+\|)',full)
    else:z=re.search(r':=',full)
    assert z,(file,name);typ=full[:z.start()].rstrip();delimiter=z.group();body=full[z.end():]
    return dict(name=name,kind=kind,module=module,source_file=file,source=pin(src),start_byte=len(src[:m.start()].encode()),end_byte=len(src[:m.start()].encode())+len(full.encode()),full=full,type=typ,body=body,delimiter=delimiter,full_pin=pin(full),type_pin=pin(typ),body_pin=pin(body),private=full.startswith('private '))
M='P196.W20ScalarT240.'
specs=[('Spec','Spec',['leftRows','leftRow','scalar','clock','advance','cut','norm','leftLow','leftHigh','leftHighDigit','scalarCarry','scalarDigit','rawWindow','edgeB','capsB']),('ExceptionalPrefix','ExceptionalPrefix',['partialRaw','partialEdgeB']),('HeadDomains','HeadDomains',['headDomain','headDomainCheck','headDomainCheck_all','head_domain_of_next','headAnchorDistance','caps_head_domain']),('OuterHead','OuterHead',['headDigit','HeadData','caps_head_data']),('LowCoreSupport','Terminal20ThreeFiveFourteenLowCoreSupport',['retainedLowProfiles%','partial_bounds','take_succ_getD','three_prefix','caps_edge']),('Terminal16To18LowProfiles','Terminal16To18LowProfiles',['partial_bounds','take_succ_getD','three_prefix','caps_edge']),('ActualPrefixLateForward','ActualPrefixLateForward',['caps_window_partial_edge78','caps_tree_forward_mem78']),('PrefixTreeMembership','PrefixTreeMembership',['PrefixTree','key','members','contains','contains_mem','treeStepClaim']),('ActualPrefixForward','ActualPrefixForward',['partial_edge_forward']),('PrefixPhysical','PrefixPhysical',['edge_partial_prefix']),('PrefixTransport','PrefixTransport',['partialEdgeB_add80','partialEdgeB_add160'])]
called=[record('reference/'+fn+'.lean.txt',n,M+mod) for fn,mod,names in specs for n in names]
own=[record('source/P196/W20ScalarT240/'+fn+'.lean.txt',n,M+fn) for fn,names in [('Terminal65FourPrefixThrough79Guards',['headGuard','universe65','seed_mem','caps_actual_head_guard79','caps_phase65_universe_mem']),('Terminal65FourPrefixThrough79CertificateConsumer',['caps_negative_tree_excluded','caps_phase65_four_prefix_survives'])] for n in names]
sources=[]
for p in sorted((R/'reference').glob('*.lean.txt')):
    s=p.read_text();f=p.relative_to(R).as_posix();mod=next((x['module'] for x in called if x['source_file']==f),M+p.name[:-9]);sources.append(dict(path=f,module=mod,**pin(s),imports=re.findall(r'(?m)^import\s+([^\s]+)',s)))
api=save('COMPLETE_API.json',dict(schema='p196-terminal65-through79-complete-project-api-v1',status='AUTHOR_COMPLETE_SOURCE_TYPES_BODIES_NOT_INVOKED',own=own,called=called,source_files=sources,standard_library_names=['List.mem_flatMap','List.mem_range','List.mem_map','List.mem_singleton','List.getD_eq_getElem?_getD','List.getElem?_take_of_lt','List.all_eq_true','List.not_mem_nil','of_decide_eq_true','decide_eq_true_eq','Nat.lt_succ_of_le','False.elim'],macro_scope=dict(accessor='retainedLowProfiles%',module=M+'Terminal16To18LowProfiles',private_root='_private.P196.W20ScalarT240.Terminal16To18LowProfiles.0.W20ScalarT240.Terminal16To18LowProfiles',selected_private_leaves=['partial_bounds','take_succ_getD','three_prefix','caps_edge'],environment_presence_check=True),type_split_qualification='Equation definitions norm/members/contains split before the first equation branch; theorem bodies split at := by, not return-type let bindings. Exact source intervals and full declarations are retained.',Lean_invocations=0,query_invocations=0))
rest=json.loads((W/'semantic_terminal65_restoration/RESTORATION.json').read_text());imports=dict(rest['imports']);subjects=[]
for p in sorted((R/'source/P196/W20ScalarT240').glob('*.lean.txt')):
    mod=M+p.name[:-9];s=p.read_text();imports[mod]=re.findall(r'(?m)^import\s+([^\s]+)',s);subjects.append(dict(module=mod,source=pin(s),imports=imports[mod],status='NOT_INVOKED',source_path=p.relative_to(R).as_posix(),prints=re.findall(r'(?m)^#print axioms\s+(.+)$',s)))
external=set();seen=set();active=set();order=[]
def visit(m):
    if m in seen:return
    if m not in imports:external.add(m);return
    assert m not in active,('cycle',m)
    active.add(m)
    for d in imports[m]:visit(d)
    active.remove(m);seen.add(m);order.append(m)
for s in subjects:visit(s['module'])
original={x['module']:x for x in rest['foundation_bundle']['selected']+rest['original_objects']};late=M+'ActualPrefixLateForward';unresolved=seen-set(original)-{s['module'] for s in subjects}-{late};assert not unresolved,unresolved
graph=save('IMPORTS_AND_QUALIFICATIONS.json',dict(schema='p196-terminal65-through79-preparation-imports-v1',status='SOURCE_ONLY_NO_NEW_NATIVE_SCOPE',subjects=subjects,build_order=order,imports={m:imports[m] for m in sorted(seen)},external=sorted(external),original_records=[original[m] for m in order if m in original],lateforward=next(x for x in rest['subjects'] if x['module']==late),lateforward_history=rest['prior_native103_unknown'],source_basis=pin((W/'semantic_terminal65_restoration/RESTORATION.json').read_bytes()),counts=dict(nodes=len(seen),originals=len(seen&set(original)),new_sources=2,pending_LateForward=1,prints=sum(len(x['prints']) for x in subjects)),qualification='No Native65 result or original LateForward outcome is inferred. The source-reviewed dependency retains prior Native103 UNKNOWN and pending separate Native65 verification.'))
src=(R/'reference/Spec.lean.txt').read_text();ports=json.loads((R/'SPEC_PORT_ROWS.json').read_text());a=src.index(':= [',src.index('def leftRows'))+3;b=src.index('\n]\n',a)+2;literal=json.loads(src[a:b]);assert literal==ports['leftRows'];assert len(literal)==8 and all(len(x)==20 for x in literal)
checks=[]
for x in own+called:
    s=(R/x['source_file']).read_bytes();c=dict(name=x['module']+'.'+x['name'],source_pin_exact=pin(s)==x['source'],full_source_interval=s[x['start_byte']:x['end_byte']].decode()==x['full'],full_hash=pin(x['full'])==x['full_pin'],type_hash=pin(x['type'])==x['type_pin'],body_hash=pin(x['body'])==x['body_pin']);checks.append(c)
assert all(all(v for k,v in x.items() if k!='name') for x in checks)
assert next(x for x in called if x['name']=='norm')['type']=='def norm : List Nat → Nat → List Nat × Nat'
checkpin=save('AUTHOR_API_CHECKS.json',dict(schema='p196-terminal65-through79-author-source-checks-v1',status='STATIC_PASS_NOT_INVOKED',api=api,graph=graph,own_declarations=len(own),called_declarations=len(called),source_files=len(sources),interval_checks=checks,Spec_leftRows_literal_exact=True,ports_field='leftRows',transition_evaluations=0,Lean_invocations=0))
print(json.dumps(dict(api=api,graph=graph,checks=checkpin,own=len(own),called=len(called),sources=len(sources),nodes=len(seen))))
