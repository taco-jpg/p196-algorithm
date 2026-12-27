"""Source/data identity packaging only; never evaluate a transition predicate."""
from pathlib import Path
import json,hashlib,re,shutil,gzip,base64
R=Path('/workspace/scratch/494839441414');P=R/'semantic_third79_certificate_preparation';O=P/'generated_late_delta_attempt01'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,j):
    t=json.dumps(j,ensure_ascii=False,indent=2)+'\n';p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
checks=[]
def check(n,v):checks.append({'id':n,'pass':bool(v)});assert v,n
idx=json.loads((O/'SOURCE_INDEX.json').read_text());data=json.loads((P/'late_delta_selection/RESULT.json').read_text());parts=json.loads((O/'PARTITIONS.json').read_text());trees=json.loads((O/'TREES.json').read_text())
sources={r['module']:r for r in idx['sources']};byphase={r['phase']:r for r in data['levels']}
pat=re.compile(r'(?m)^(?:def|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b')
decls=[];interfaces=[]
for m,r in sources.items():
    raw=(O/r['path']).read_bytes();s=raw.decode();check(m+'.source',pin(raw)=={k:r[k] for k in ['git_blob','bytes','sha256']})
    check(m+'.imports',re.findall(r'^import (.*)$',s,re.M)==r['imports'])
    check(m+'.namespace','namespace '+idx['namespace']+'\n' in s)
    check(m+'.prints',[idx['namespace']+'.'+x for x in re.findall(r'^#print axioms (.*)$',s,re.M)]==r['axiom_commands'])
    check(m+'.no_escape',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s))
    for dm in pat.finditer(s):
        start=dm.start();tail=s[dm.end():];n=re.search(r'(?m)^(?:def |theorem |/--|#print|end )',tail);end=dm.end()+n.start() if n else len(s)
        while s[end-1].isspace():end-=1
        end+=1;full=s[start:end];name=dm.group(1)
        delimiter=':= by' if ':= by' in full else '\n  |' if name=='forests' else ':='
        ty,body=full.split(delimiter,1);ty=ty.rstrip()
        d={'module':m,'namespace':idx['namespace'],'name':name,'qualified_name':idx['namespace']+'.'+name,'source_file':r['path'],'source':pin(raw),'start_byte':len(s[:start].encode()),'end_byte':len(s[:end].encode()),'full':full,'type':ty,'body':body,'delimiter':delimiter,'full_pin':pin(full),'type_pin':pin(ty),'body_pin':pin(body)}
        check(m+'.'+name+'.interval',raw[d['start_byte']:d['end_byte']].decode()==full)
        decls.append(d)
        if 'Group' not in m:interfaces.append(d)
lookup={r['name']:r for r in decls}
for t in trees['records']:
    s=t['phase'];check(f'tree{s}.saved_rows',t['rows']==byphase[s]['rows'])
    body=lookup[f'deltaTree{s}']['body']
    listed=[json.loads(x) for x in re.findall(r'\[(?:\d+,)*\d+\]',body)]
    check(f'tree{s}.all_literal_rows',listed==t['rows'])
    check(f'tree{s}.node_count',body.count('.node')==len(t['rows']))
    check(f'tree{s}.old_leaf',f'.join (.leaf Terminal53PersistentThreeColumnLateCut.tree{s}) (.leaf deltaTree{s})' in lookup[f'joined{s}']['body'])
for p in parts['parts']:
    s,n=p['phase'],p['part'];r=lookup[f'partRows{s}_{n:03}'];literal=json.loads(r['body'].strip())
    check(f'part{s}_{n}.saved_rows',literal==byphase[s]['rows'][32*n:32*n+32]==p['source_rows'])
    check(f'part{s}_{n}.bounded',0<len(literal)<=32)
    pr=lookup[f'partStep{s}_{n:03}'];check(f'part{s}_{n}.full_guard_implication',f'forestStepClaim {s} partRows{s}_{n:03} joined{s+1} (targetGuard {s+1})' in pr['type'])
    check(f'part{s}_{n}.uninvoked_kernel_proof',pr['body'].strip()=='unfold forestStepClaim\n  decide +kernel')
    check(f'part{s}_{n}.whole_block',p['full_block'] in (O/r['source_file']).read_text())
for g in parts['groups']:
    s,n=g['phase'],g['group'];check(f'group{s}_{n}.expression',lookup[g['rows_name']]['body'].strip()==g['append_expression'])
    check(f'group{s}_{n}.association',g['explicit_right_association'] and (' ++ ' not in g['append_expression'] or ' ++ (' in g['append_expression']))
    check(f'group{s}_{n}.binary_reuse','append_sources' in lookup[g['step_name']]['body'] or len(g['parts'])==1)
for s in range(53,65):
    step=lookup[f'step{s}'];check(f'step{s}.old_exact_type',f'Terminal53PersistentThreeColumnLateCut.step{s}' in step['body'])
    check(f'step{s}.old_no_reproof','decide' not in step['body'] and 'from_tree_step' in step['body'] and 'forest_step_strengthen_guard' in step['body'] and 'extend_right' in step['body'] and 'append_sources' in step['body'])
check('selected220_literal',json.loads(lookup['selected53']['body'].strip())==byphase[53]['rows'])
check('selected220_count',len(byphase[53]['rows'])==220)
check('sources53',len(sources)==53);check('parts170',len(parts['parts'])==170);check('groups24',len(parts['groups'])==24);check('declarations470',len(decls)==470);check('interface82',len(interfaces)==82)
check('print234',sum(len(x['axiom_commands']) for x in sources.values())==234)
oldroot=R/'frontier_terminal65_negative_certificate';oldapi=json.loads((oldroot/'PUBLIC_API.json').read_text());called=[]
for r0 in oldapi['declarations']:
    r=dict(r0);p=oldroot/'source'/Path(*r['module'].split('.')).with_suffix('.lean.txt')
    # Module paths contain no suffix until the explicit .lean.txt extension.
    if not p.exists():p=oldroot/'source'/('/'.join(r['module'].split('.'))+'.lean.txt')
    raw=p.read_bytes();text=raw.decode();check('old_api.'+r['name']+'.full_exact',r['full'] in text)
    for k in ['full','type','body']:check('old_api.'+r['name']+'.'+k,pin(r[k])==r[k+'_pin'])
    r['source']=pin(raw);r['source_file']=str(p);r['reuse_status']='EXACT_EXISTING_SOURCE_ONLY_NO_FINITE_PREDICATE_REPLAY';called.append(r)
forest=json.loads((P/'forest_consumer_corrected/COMPLETE_API.json').read_text())
for r in forest['own']+forest['called']:
    if r['name'] in ['forest_step_strengthen_guard','caps_late_negative_forest_excluded','Forest','forestMembers','forestStepClaim','from_tree_step','extend_right','append_sources','terminalGuard']:
        for k in ['full','type','body']:check('forest_api.'+r['name']+'.'+k,pin(r[k])==r[k+'_pin'])
        called.append(r)
all_decl=save('DECLARATIONS.json',{'schema':'p196-selected220-complete-declarations-v1','records':decls,'count':len(decls),'source_index':pin((O/'SOURCE_INDEX.json').read_bytes())})
interface=save('PUBLIC_API.json',{'schema':'p196-selected220-public-consumer-interface-v1','records':interfaces,'count':len(interfaces),'all470_declarations':all_decl,'selection':'All non-Group declarations are supplied in full here; all Group and part declarations remain complete in DECLARATIONS.json.','source_index':pin((O/'SOURCE_INDEX.json').read_bytes()),'subject_status':'NOT_INVOKED'})
calledpin=save('CALLED_API.json',{'schema':'p196-selected220-full-called-api-v1','records':called,'count':len(called),'old63_api':pin((oldroot/'PUBLIC_API.json').read_bytes()),'forest_api':pin((P/'forest_consumer_corrected/COMPLETE_API.json').read_bytes()),'native_dependency_acceptance':'UNOBSERVED_PENDING_EXACT_ORIGINAL_OUTCOMES','old63_append_source_risk':'Concrete analogous source-pattern risk reported to parent and assigned to Frontier; active Native65 source unchanged.'})
deps=save('DEPENDENCIES.json',{'schema':'p196-selected220-explicit-dependencies-v1','direct_external_imports':sorted({m for r in sources.values() for m in r['imports'] if m not in sources}),'old63_source_index':'b297dc0fe7f796a124c0614f6a3ce4c0d2b9bb9e','old63_full_packet':'0cad724614ff3d2ac26fb13d0f32be746b7d04f8','current_forest_source':'d61c982b003c8807c2896e6b47460eea72e40b19','forest_peer':'11aaeecc8504135fde12064b56807b8d0168b5b7','forest_comparison':'fe95b94392376fc8c15c95f8d24be7740b07d201','late_endpoint_supplier':'11cf5894b3c3615bbf750ecfb00db3b6034cfb09','late_endpoint_peer':'b4dc9f406b78ea079bbea6e364539b04c884253c','phase65_live_supplier':'f2cd8ac3f316754d6d27d288944e0017496b431a','no_native_acceptance_inferred':True,'old_finite_predicate_replays':0})
comparison=save('AUTHOR_COMPARISON.json',{'schema':'p196-selected220-author-source-data-comparison-v1','checks':checks,'count':len(checks),'all_pass':all(x['pass'] for x in checks),'data_result':pin((P/'late_delta_selection/RESULT.json').read_bytes()),'source_index':pin((O/'SOURCE_INDEX.json').read_bytes()),'full_implications_not_executed':True,'query_calls':0,'native_calls':0})
arg=save('ARGUMENT.json',{'schema':'p196-selected220-finite-actual-argument-v1','result':'The actual phase53 seven-prefix is excluded from the exact selected220 list under capsB, base0/80/160 and explicitwidth15, conditional on native acceptance of all current and exact inherited sources.','steps':'Each of12 forests joins the unchanged old63 tree and the delta tree. Old tree certificates are converted to leaves, strengthened by guard implication and enlarged on the right. Only170 new32-row finite implications are emitted.','same_row':'The independently reviewed d61c consumer supplies all12 actual inward carries and depths7,6,5,4; no independently chosen carry is introduced.','endpoint':'Both old and new trees are empty at65. The complete phase65 live45 predicate is retained through terminalGuard.','append_association':'Every new append_sources expression matches a fully parenthesized right-associated source list. This does not alter any old63 source or active native scope.','upstream_gap':data['early_context_qualification'],'qualifications':['No original15 exclusion of the11 roots is claimed by the selected220 theorem alone.','Every saved absent edge remains a full partialEdgeB/guard implication in a pending Lean theorem.','Old63 assembly risk is explicit; its exact sources remain unchanged and no original outcome is assumed.','All53 current sources are NOT_INVOKED; no query, model, native compiler or old finite predicate was executed.']})
shutil.copyfile(__file__,O/'build_late_delta_packet.py')
manifest=save('MANIFEST.json',{'schema':'p196-selected220-finite-actual-manifest-v1','status':'AUTHOR_FROZEN_PENDING_FULL_INDEPENDENT_REVIEW_AND_NATIVE','source_index':pin((O/'SOURCE_INDEX.json').read_bytes()),'source_count':53,'new_rows':5313,'parts':170,'groups':24,'declarations':470,'prints':234,'public_api':interface,'declarations_file':all_decl,'called_api':calledpin,'dependencies':deps,'comparison':comparison,'argument':arg,'selection_handoff':'3c56c484a0e0700290bdaa27185935d25d34a751','actual_source':{k:sources['P196.W20ScalarT240.Terminal53Stronger79LateDeltaActual'][k] for k in ['git_blob','bytes','sha256']},'subject_status':'NOT_INVOKED','query_calls':0,'native_calls':0})
files=[{'path':str(p.relative_to(O)),**pin(p.read_bytes())} for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O)) not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-selected220-complete-packet-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'SOURCE_ONLY_PENDING_INDEPENDENT_PEER','manifest':manifest,'index':index,'source_index':pin((O/'SOURCE_INDEX.json').read_bytes()),'public_api':interface,'called_api':calledpin,'comparison':comparison,'actual_source':{k:sources['P196.W20ScalarT240.Terminal53Stronger79LateDeltaActual'][k] for k in ['git_blob','bytes','sha256']},'source_count':53,'prints':234,'upstream_original15_gap':data['early_context_qualification'],'query_calls':0,'native_calls':0})
print(json.dumps({'source_index':pin((O/'SOURCE_INDEX.json').read_bytes()),'public_api':interface,'called_api':calledpin,'comparison':comparison,'manifest':manifest,'index':index,'handoff':handoff,'checks':len(checks),'records':len(decls),'interface':len(interfaces),'called':len(called)},indent=2))
