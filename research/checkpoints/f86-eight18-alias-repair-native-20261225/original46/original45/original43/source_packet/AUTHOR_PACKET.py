from pathlib import Path
import ast
import hashlib
import json
import re
import shutil

BASE = Path('/workspace/scratch/f86b97150128/root_eight_ninth42_review_0001/packet')
REVIEW = BASE.parent / 'INDEPENDENT_SOURCE_REVIEW.json'
WORK = Path('/home/agent/uniform_eight31_source_0001')
OUT = WORK / 'packet'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport'
PENDING = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility'
OLD_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightEighthContinuation'
OLD_ENDPOINT = 'actual196_0001000_ten_ninth_eight_eighth_continuation'
PARENT = 'c065e0c6308ab1f319d3a881cecd6b5ac11c42cc'
ROOT = 'research/checkpoints/f86-ten-eight-thirty-one-support-source-20261225'
BASE_ROOT = 'research/checkpoints/f86-ten-eight-ninth-compatibility-source-20261225'

def ident(v):
    if isinstance(v, Path): v = v.read_bytes()
    if isinstance(v, str): v = v.encode()
    return {'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest(),
            'mode':'100644'}

def save(name, obj):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    if not isinstance(obj, str): obj=json.dumps(obj,ensure_ascii=False,indent=2)+'\n'
    p.write_text(obj)
    return ident(p)

reuses=[]
def reuse(src, dest, origin_path=None, origin_commit=PARENT):
    p=OUT/dest;p.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,p)
    reuses.append({'file':dest,**ident(p),'origin':{'repository':'taco-jpg/p196-algorithm',
        'commit':origin_commit,'path':origin_path or BASE_ROOT+'/'+str(src.relative_to(BASE))}})

reuse(BASE/'ACCEPTED_INPUTS42.json','authority/ACCEPTED_INPUTS42.json')
reuse(BASE/'ACCEPTED42_HANDOFF.json','authority/ACCEPTED42_HANDOFF.json')
reuse(BASE/'ACCEPTED_SOURCE_IDENTITIES.json','authority/ACCEPTED_SOURCE_IDENTITIES.original42.json')
reuse(BASE/'SOURCE_CLOSURE.json','pending/EIGHT42_SOURCE_CLOSURE.json')
reuse(BASE/'ENDPOINTS.json','pending/EIGHT42_ENDPOINTS.json')
reuse(BASE/'SOURCE_STATUS.json','pending/EIGHT42_SOURCE_STATUS.original.json')
reuse(BASE/'draft/OuterElevenTenEighthNinthCompatibility.lean.txt','pending/OuterElevenTenEighthNinthCompatibility.lean.txt')
reuse(BASE/'FullTypeAudit.lean.txt','pending/EIGHT42.FullTypeAudit.lean.txt')
reuse(REVIEW,'pending/EIGHT42.INDEPENDENT_SOURCE_REVIEW.json',BASE_ROOT+'/INDEPENDENT_SOURCE_REVIEW.json')
reuse(BASE/'prior/INDEPENDENT_EIGHT_EIGHTH_SOURCE_REVIEW.json','prior/INDEPENDENT_EIGHT_EIGHTH_SOURCE_REVIEW.json')
reuse(BASE/'API_BINDINGS.json','prior/EIGHT42_API_BINDINGS.json')
for p in sorted((BASE/'reference/accepted_sources').rglob('*.lean.txt')):
    reuse(p,str(p.relative_to(BASE)))
for p in sorted((BASE/'accepted_eight').rglob('*')):
    if p.is_file(): reuse(p,str(p.relative_to(BASE)))
reuse(WORK/'build_source.py','AUTHOR_SOURCE.py',ROOT+'/AUTHOR_SOURCE.py',None)

source_path=OUT/'draft/OuterElevenTenEighthThirtyOneSupport.lean.txt'
audit_path=OUT/'FullTypeAudit.lean.txt'
source=source_path.read_text();audit=audit_path.read_text()
old=(OUT/'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt').read_text()
ep=json.loads((OUT/'ENDPOINTS.json').read_text())
data=json.loads((OUT/'FINITE_CERTIFICATE_DATA_CHECK.json').read_text())
prior_graph=json.loads((BASE/'SOURCE_CLOSURE.json').read_text())
graph=dict(prior_graph['graph']);graph[MODULE]=[PENDING]
accepted_graph=prior_graph['accepted_graph']
assert len(accepted_graph)==42 and len(graph)==44
seen=set();order=[]
def visit(m,active):
    if m=='Std':return
    assert m in graph,m
    assert m not in active,('cycle',m)
    if m in seen:return
    for d in graph[m]:visit(d,active|{m})
    seen.add(m);order.append(m)
visit(MODULE,set())
assert seen==set(graph)
project_edges=sum(d!='Std' for ds in graph.values() for d in ds)
standard_edges=sum(d=='Std' for ds in graph.values() for d in ds)
assert project_edges==80 and standard_edges==5
pending_review=json.loads(REVIEW.read_text())
assert ident(REVIEW)['sha256']=='49df9226005bd72aa2bd20e181cc866e5ded89fb47b0f7655282f194dcb408ea'
assert ident(OUT/'prior/FullTypeAudit.original35.lean.txt')['sha256']=='2ed301ee2b56197761f2602f4ea9b7c5fd830fe064d0d9f1d0380dade01af430'
save('SOURCE_CLOSURE.json',{'schema':1,'status':'SOURCE_ONLY_CLOSED_GRAPH_WITH_ONE_PENDING_DEPENDENCY',
    'genuinely_accepted_input_count':42,'pending_input_count':1,'proposed_input_count_after_acceptance':43,
    'new_modules':1,'endpoints':1,'total_nodes':44,'project_edges':project_edges,'standard_edges':standard_edges,
    'direct_imports':[PENDING],'accepted_graph':accepted_graph,
    'pending_graph':{PENDING:graph[PENDING]},'target_graph':{MODULE:graph[MODULE]},'graph':graph,
    'topological_order':order,'all_nodes_reachable':True,'pending_dependency_modules':[PENDING],
    'new_source_acceptance':None,'pending_dependency_object':None,
    'qualification':'The 43 proposed inputs are 42 accepted inputs plus one pending Eight42 module. The current accepted manifest remains exactly the original42 manifest.'})

save('PENDING_DEPENDENCY.json',{'schema':1,'module':PENDING,'status':'SOURCE_REVIEWED_NATIVE_PENDING',
    'source_commit':'e38454022a8ffc08819593ca56689a5f80ebeb09','source':{'file':'pending/OuterElevenTenEighthNinthCompatibility.lean.txt',**ident(OUT/'pending/OuterElevenTenEighthNinthCompatibility.lean.txt')},
    'audit':{'file':'pending/EIGHT42.FullTypeAudit.lean.txt',**ident(OUT/'pending/EIGHT42.FullTypeAudit.lean.txt')},
    'independent_source_review':{'commit':PARENT,'file':'pending/EIGHT42.INDEPENDENT_SOURCE_REVIEW.json',**ident(REVIEW)},
    'original_run':None,'object':None,'trace':None,'canonical_replay_key':None,'native_acceptance':None,
    'required_before_native_consumer':'A genuine original Eight42 compile, original-object replay, full imported audit, exact source/object/type/axiom and accepted-input/runtime preservation receipt must be supplied and independently authenticated.',
    'current_author_restorations':0,'current_author_artifact_acquisitions':0})

old_start=old.index('private theorem finite_eighth_certificate ')
old_end=old.index('/-- SAME-history necessary U8 restriction;')
src_start=source.index('private theorem finite_eighth_certificate ')
src_end=source.index('/-- SAME-history necessary U8 restriction;')
assert old[old_start:old_end]==source[src_start:src_end]
old_proof=old[old.index(' := by',old.index('theorem '+OLD_ENDPOINT))+len(' := by'):old.index('#print axioms '+OLD_ENDPOINT)]
new_proof=source[source.index(' := by',source.index('private theorem original_thirty_five_support'))+len(' := by'):source.index('/- The preserved original35 result is private;')]
assert old_proof==new_proof
old_defspan=old[old.index('private structure Nine'):old.index('private theorem finite_eighth_4')]
new_defspan=source[source.index('private structure Nine'):source.index('private def smallNineTest')]
assert old_defspan==new_defspan

save('SOURCE_COMPOSITION.json',{'schema':1,'status':'AUTHOR_COMPOSITION_SOURCE_ONLY',
    'original35':{'commit':'57d61d9d688d08fa6fc237f01ba82e4919822b03','file':'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt',**ident(old),
       'independent_source_review_commit':'ea20d8416f7bb98784bf79e030438fdf54ffe8eb','native_acceptance':None},
    'unchanged_original_definitions_and_support_predicate':ident(old_defspan),
    'unchanged_original_physical_incoming_canonical_helper_span':ident(old[old_start:old_end]),
    'unchanged_original_public_proof_now_private':ident(old_proof),
    'new_finite_layer':{'original_types_preserved':7,'closed_rows':70,'leaves_per_row':64,'total_closed_boolean_leaves':4480,
       'proof_method':'Fin.forall_fin_succ on only the six Fin2 inputs, hEmpty base case, explicit And splitting, rfl on Boolean guards. Ten value rows are joined by Fin.cases. Boolean soundness is proved separately.',
       'original_universal_decide_removed':True,'association_normalization':['and_assoc','or_assoc'],
       'resource_fit':'UNMEASURED; no Lean process has been run for this candidate.'},
    'same_history_join':{'old_call_arguments':'t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour hUfive',
       'new_call_arguments':'t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour hUfive',
       'same_canonical_witness':True,'fresh_witness_premise':False,'new_age_or_width_premise':False},
    'removed_pairs':data['removed_pairs'],'retained_pairs':data['new_pairs31'],
    'retained_Q_correlations':['U7=4,U8=9: (Q6,Q7,Q8)=(9,9,9) or (10,0,0)',
       'U7=9,U8=7: (Q6,Q7,Q8)=(10,15,9)',
       'U7=9,U8 in {9,14}: (Q6,Q7,Q8)=(14,0,0)'],
    'width17':'Retained old consequence, not claimed as novel; the accepted Foundation already yields a stronger width bound under the original palindrome premise.',
    'unselected_Eight42_conclusions':'The two U9=9 conditional conclusions remain available in the imported pending theorem but are not added to this selected endpoint.',
    'reachability_or_full_exclusion_claim':False})

save('SOURCE_STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','author':'/root/uniform_gluing',
    'source':{'file':str(source_path.relative_to(OUT)),**ident(source_path)},
    'audit':{'file':str(audit_path.relative_to(OUT)),**ident(audit_path)},
    'exact_source_scope':{'new_modules':1,'endpoints':1},'original_binders':17,'original_premises':14,
    'current_accepted_inputs':42,'pending_inputs':[PENDING],'expected_input_count_after_authentic_acceptance':43,
    'source_review':None,'native_acceptance':None,'new_object':None,'old_native_reexecutions':0,
    'Lean_processes':0,'controller_executions':0,'provider_acquisitions':0,'artifact_acquisitions':0,'ref_mutations':0,
    'limitations':['This complete source has not been compiled or independently reviewed.',
       'The Eight42 dependency has source review only at authoring time and is not promoted to accepted by this packet.',
       'Static finite data checks establish no actual-word witness and no performance bound.']})

checks=[]
def check(name,actual,expected=True):
    assert actual==expected,(name,actual,expected)
    checks.append({'name':name,'actual':actual,'expected':expected,'passed':True})

check('old_source_sha256',ident(old)['sha256'],'5612054674b813763869b49a46601412195984aad1f3da7a0ae2b17200d37e9b')
check('full_literal_audit_type',audit[audit.index('example')+7:audit.index(' := by',audit.index('example'))],ep['literal_type'])
old_binders=old[old.index('\n    (t : Nat)',old.index('theorem '+OLD_ENDPOINT)):old.index(' :\n',old.index('theorem '+OLD_ENDPOINT))+2]
new_binders=ep['literal_type'].split(' :\n')[0]+' :'
check('all_original_binder_bytes',new_binders,old_binders)
check('unchanged_original_definitions',old_defspan==new_defspan)
check('unchanged_original_helper_span',old[old_start:old_end]==source[src_start:src_end])
check('unchanged_original_endpoint_proof',old_proof==new_proof)
check('only_selected_public_theorem',re.findall(r'^theorem ([A-Za-z0-9_]+)',source,re.M),[ep['endpoint'].split('.')[-1]])
check('single_project_import',re.findall(r'^import (\S+)',source,re.M),[PENDING])
check('no_forbidden_proof_escape',not bool(re.search(r'\b(sorry|admit|axiom|native_decide)\b',source)))
check('no_old_universal_decide','all_goals decide' not in source)
check('closed_rows',source.count('all_goals rfl'),70)
check('finite_assignments',data['assignments'],4480)
check('old_support_pairs',len(data['old_pairs35']),35)
check('new_support_pairs',len(data['new_pairs31']),31)
check('exact_removed_pairs',data['removed_pairs'],[[6,7],[7,5],[10,10],[11,9]])
check('accepted_count',len(accepted_graph),42)
check('pending_count',1)
check('complete_graph_nodes',len(graph),44)
check('project_edges',project_edges,80)
check('Std_edges',standard_edges,5)
check('all_nodes_reachable',seen==set(graph))
for x in [4,6,7,8,9,10,11]:
    old_h=re.search(rf'private theorem finite_eighth_{x} :.*? := by',old,re.S).group()
    new_h=re.search(rf'private theorem finite_eighth_{x} :.*? := by',source,re.S).group()
    check('original_finite_statement_'+str(x),new_h,old_h)
for r in reuses:
    if r['origin']['commit'] is not None:
        check('exact_reused_body:'+r['file'],ident(OUT/r['file']),{k:r[k] for k in ['bytes','sha256','git_blob','mode']})
for f in [WORK/'build_source.py',Path(__file__)]:ast.parse(f.read_text())
save('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_AUTHOR_STATIC_CHECKS_UNCOMPILED',
    'check_count':len(checks),'checks':checks,'executed':['Python source generation','Python finite-data checks','Python AST and JSON checks'],
    'not_executed':['Lean','kernel checker','imported audit','controller','provider restoration','artifact acquisition','ref mutation']})

save('PROVENANCE.json',{'schema':1,'source_parent':{'commit':PARENT,'tree':'c7315373a1568307008c0bd23e194012182a14d8'},
    'old35_source_review_retained':True,'accepted42_records_preserved_exact':True,
    'pending42_source_review_retained':True,'genuine_accepted_eight_receipts_retained':True,
    'reused_bodies':[r for r in reuses if r['origin']['commit'] is not None],
    'original35_audit':{'commit':'57d61d9d688d08fa6fc237f01ba82e4919822b03',
        'path':'research/checkpoints/f86-ten-ninth-eight-eighth-continuation-source-20261225/FullTypeAudit.lean.txt',
        'local_file':'prior/FullTypeAudit.original35.lean.txt',**ident(OUT/'prior/FullTypeAudit.original35.lean.txt')},
    'author_self_review_is_not_independent':True})
save('README.md',f'''# Eight thirty-one support — source only

The selected endpoint `{ep['endpoint']}` retains the original seventeen binders and fourteen premises, the old width consequence, and all old Q-column correlations. It removes exactly four pairs from the preserved uncompiled thirty-five-pair draft: `(6,7)`, `(7,5)`, `(10,10)`, and `(11,9)`.

The original physical, incoming, canonical, and public proof bodies are preserved inside the module. Only the seven universal finite-certificate proofs are replaced by seventy bounded Boolean rows of sixty-four closed leaves, with a separate Boolean-to-proposition proof. The new composition calls both results on exactly the same `t`, `d`, `L`, canonical witness, carries, and palindrome hypothesis.

There are forty-two genuinely accepted dependency records and one explicitly pending Eight42 dependency. The complete source graph has forty-four nodes, eighty project edges, and five external Std edges. This packet does not claim forty-three accepted inputs. No new object, theorem acceptance, compiler run, provider restoration, or reference update is present.

The complete expanded literal endpoint appears in `FullTypeAudit.lean.txt`. `EXACT_SOURCE_DELTA.json` reconstructs both directions to the original draft. `FINITE_CERTIFICATE_DATA_CHECK.json` checks all 4,480 arithmetic assignments; it is supporting data, not a kernel receipt or actual-word witness.

Native resource behavior is unmeasured. Independent source review and genuine Eight42 original acceptance remain required before a native consumer can be proposed for activation.
''')
save('AUTHOR_PACKET.py',Path(__file__).read_text())
files=sorted(p for p in OUT.rglob('*') if p.is_file() and p.name not in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json'])
rows=[{'file':str(p.relative_to(OUT)),**ident(p)} for p in files]
save('SOURCE_MANIFEST.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','files':rows,'excludes':['SOURCE_MANIFEST.json','BODY_BINDINGS.json']})
rows.append({'file':'SOURCE_MANIFEST.json',**ident(OUT/'SOURCE_MANIFEST.json')})
save('BODY_BINDINGS.json',{'schema':1,'files':sorted(rows,key=lambda x:x['file']),'excludes':['BODY_BINDINGS.json']})
all_rows=[{'file':str(p.relative_to(OUT)),**ident(p)} for p in sorted(OUT.rglob('*')) if p.is_file()]
new_paths=[r['file'] for r in all_rows if not any(q['file']==r['file'] and q['origin']['commit'] is not None for q in reuses)]
plan={'repository':'taco-jpg/p196-algorithm','parent':PARENT,'base_tree':'c7315373a1568307008c0bd23e194012182a14d8',
      'packet_root':ROOT,'file_count':len(all_rows),'total_bytes':sum(r['bytes'] for r in all_rows),
      'records':all_rows,'new_paths':new_paths,'source':ident(source_path),'audit':ident(audit_path),'author_check_count':len(checks)}
(WORK/'PUBLICATION_PLAN.json').write_text(json.dumps(plan,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in plan.items() if k not in ['records','new_paths']},indent=2))
