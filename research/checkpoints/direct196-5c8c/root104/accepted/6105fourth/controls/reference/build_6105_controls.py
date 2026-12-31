from pathlib import Path
import ast,difflib,hashlib,json,re
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
W=B/'root103-six-ten-five-fourth-native-v1'
T=B/'root101-thirteen-zero-eleven-native-v1'
H=Path('/workspace/library-files/p196-root103-6105-fourth-authority-helper-5c8c105226cc')
RETAINED=('P196.Direct196Overflow.BThirteenZeroElevenReturn','P196.Direct196Overflow.BThreeFiveTwoFourthBound')
OLD_RETAINED=('P196.Direct196Overflow.BSixteenSixteenReturn','P196.Direct196Overflow.BSixFourteenFourteenReturn','P196.Direct196Overflow.BThirteenNineNineReturn','P196.Direct196Overflow.BSixNineThirdBound')
HIST="dict(inherited_accepted_providers=130,additional_scoped_parents=2,inherited_baseline_qualifications_preserved=True,additional_original_historical_gate_records=5,historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)"
OLDHIST="dict(inherited_accepted_providers=126,additional_scoped_parents=4,inherited_baseline_qualifications_preserved=True,additional_original_historical_gate_records=5,historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)"
assert not (W/'stage').exists() and not (W/'controls/config.json').exists()
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.exists() or (not p.is_symlink() and p.read_bytes()==b),str(p)
 p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
copied=[]
def copy(p,q,e=None):
 assert p.is_file() and not p.is_symlink(),str(p)
 b=p.read_bytes()
 if e:assert dig(b)==norm(e),str(p)
 put(q,b);copied.append(dict(source=str(p),destination=rec(q)))
hm=json.loads((H/'path_map.json').read_bytes())
assert dig((H/'path_map.json').read_bytes())['git_blob']=='5903855c5ac9000b8013d9bd3ea8abe70611d8cb'
copy(H/'path_map.json',W/'input/control_helper_review/path_map.json')
for e in hm['files']:copy(H/e['path'],W/'input/control_helper_review'/e['path'],e)
assert hm['executed_readonly_checks']==5541 and hm['failed']==0 and hm['negative_fixtures_rejected']==4
for p in sorted((H/'fixture/input').rglob('*')):
 if p.is_file():
  assert p.suffix!='.olean'
  copy(p,W/'input'/p.relative_to(H/'fixture/input'))
copy(H/'fixture/fixture_config.json',W/'input/control_helper_review/fixture_config.json')
copy(H/'fixture/fixture_providers.json',W/'input/control_helper_review/fixture_providers.json')
copy(H/'provider_authority.py',W/'controls/provider_authority.py',hm['helper'])
for name in ['runner.original.py','common.original.py']:copy(T/'reference'/name,W/'reference'/name)
copy(T/'controls/reference_gate_utility.py',W/'controls/reference_gate_utility.py')
copy(Path(__file__).parent/'source_peer_6105.py',W/'controls/source_peer.py')
def once(s,b,a):
 assert s.count(b)==1,('nonunique adaptation',b,s.count(b))
 return s.replace(b,a,1)
def common_scope(s):
 s=s.replace('BThirteenZeroElevenReturn','BSixTenFiveFourthReturn').replace('thirteen_zero_eleven','six_ten_five_fourth').replace('thirteen-zero-eleven-portable','six-ten-five-fourth-portable')
 s=s.replace('p196.13011.','p196.6105fourth.').replace('exact130','exact132').replace('selected130','selected132').replace('130/131','132/133').replace('one130','one132').replace('Root-only13011','Root-only6105Fourth')
 s=re.sub(r'\b130\b','132',s);s=re.sub(r'\b131\b','133',s)
 s=s.replace('inherited1616','inherited13011')
 transformed_old=tuple(x.replace('BThirteenZeroElevenReturn','BSixTenFiveFourthReturn') for x in OLD_RETAINED)
 s=s.replace(repr(transformed_old),repr(RETAINED))
 s=s.replace("source_peer_authors=['/root/lean_environment/retained169_scope_check']","source_peer_authors=['/root/issue_frontier']")
 s=s.replace("C['source_peer_authors']==['/root/lean_environment/retained169_scope_check']","C['source_peer_authors']==['/root/issue_frontier']")
 s=s.replace(OLDHIST,HIST)
 s=s.replace('full2/two-predicate/four endpoints','full4/two-predicate/six endpoints').replace('full2/two-predicate','full4/two-predicate')
 s=s.replace('Pure130-provider','Pure132-provider').replace('Fixed13011 authority','Fixed6105Fourth authority').replace('STAGED_EXACT_EXISTING_130_PROVIDERS','STAGED_EXACT_EXISTING_132_PROVIDERS')
 s=s.replace('all130 complete','all132 complete')
 return s
edits={}
orig=(T/'prepare_recovery.py').read_text();s=common_scope(orig)
s=once(s,"STAGES=tuple(BASE/x/'stage' for x in ('root95-sixteen-sixteen-unused-native-retry-v2','root95-six-fourteen-fourteen-native-recovery-v1','root95-thirteen-nine-nine-native-recovery-v1','root94-six-nine-thirteen-native-repair-v3'))","STAGES=tuple(BASE/x/'stage' for x in ('root101-thirteen-zero-eleven-native-v1','root102-three-five-two-bound-native-v1'))")
start=s.index("need(author['target']['module']==NAMES[0]")
end=s.index("for e in pmap['files']:",start)
s=s[:start]+"""need(author['target']['module']==NAMES[0] and author['accepted_provider_count']==130 and author['pending_parent_count']==2 and author['graph_count']==133,'fixed132/133 plan differs')
need(oldp['providers']==author['accepted_providers'] and len(oldp['providers'])==130,'literal original130 provider table differs')
joins=json.loads((W/'input/pending_parent_acceptance_join.json').read_bytes())
fixture=json.loads((W/'input/control_helper_review/fixture_config.json').read_bytes())
need(set(joins)==set(author['pending_parents'])==set(RETAINED),'two selected parent joins differ')
selected=dict(author['accepted_providers'])
for n in RETAINED:
    need(joins[n]['original_row']==author['pending_parents'][n],'whole frozen pending row differs')
    selected[n]=joins[n]['selected_row']
    need(selected[n]['status']=='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE' and all(selected[n][k]==v for k,v in author['pending_parents'][n].items() if k!='status'),'pending-to-actual join changed source contract')
need(len(selected)==132 and json.loads((W/'input/control_helper_review/fixture_providers.json').read_bytes())['providers']==selected,'complete selected132 differs from exact helper fixture')
"""+s[end:]
s=s.replace("set(order)==set(author['providers'])","set(order)==set(selected)")
s=s.replace("providers=author['providers']","providers=selected")
s=s.replace('exact existing accepted126 closure and four actual parent objects; no new proof or restoration','exact existing accepted130 closure and two actual parent objects; no new proof or restoration')
s=s.replace("len(theorem)==len(defs)==2","len(theorem)==4 and len(defs)==2")
s=s.replace("ap='audits/'+short+'.full2.audit.lean'","ap='audits/'+short+'.full4.audit.lean'")
s=s.replace('full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,credit_classification=','full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,credit_classification=')
s=s.replace("runtime_manifest=W/'input/inherited13011/input/runtime_manifest.json';runtime_report=W/'input/inherited13011/input/runtime_recovery_report.json'","runtime_manifest=W/'input/inherited13011/input/inherited1616/input/runtime_manifest.json';runtime_report=W/'input/inherited13011/input/inherited1616/input/runtime_recovery_report.json'")
start=s.index("write(W/'input/peer_selection.json'")
end=s.index("C={k:original[k]",start)
s=s[:start]+"""write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/review.json'),passed=1120,failed=0,mathematical_assessments=18,source_author='/root',reviewer='/root/issue_frontier',reviewer_supplier_authorship_disclosed=True,reviewer_matcher_correction_retained=True,source_or_audit_changed=False,native_actions=0))
retained=fixture['retained_acceptances']
for tag,n in zip(('13011','352'),RETAINED):
    D=W/('input/accepted'+tag)
    registry=json.loads((D/'stage/accepted.json').read_bytes())
    need(set(registry)=={n} and selected[n]['original_accepted_record']==registry[n],'original completed parent registry differs')
    e=retained[n]
    need(e['original_row']==author['pending_parents'][n] and e['selected_row']==selected[n],'retained pending-to-actual descriptor differs')
    need(e['files']==[rec(p) for p in sorted(D.rglob('*')) if p.is_file()],'complete owned parent metadata set differs')
    e.update(source=selected[n]['source'],object=selected[n]['object'],contract=rec(D/'controls/config.json'),manifest=rec(D/'controls/manifest.json'))
"""+s[end:]
s=s.replace('fixed_graph_count=133,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4','fixed_graph_count=133,full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6')
start=s.index("provider_authority=dict(inherited_root='input/inherited13011'")
end=s.index("\nC['authority_inputs']",start)
s=s[:start]+"provider_authority=fixture['provider_authority'])"+s[end:]
s=s.replace('one full2/two-predicate target','one full4/two-predicate target')
s=s.replace('inherited_provider_count=126,retained_native_provider_count=4,active_provider_count=132+index','inherited_provider_count=130,retained_native_provider_count=2,active_provider_count=132+index')
s=s.replace("'full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,successful_proof_actions=4'","'full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,successful_proof_actions=4'")
s=s.replace('full_theorems=2,predicates=2,axiom_endpoints=4','full_theorems=4,predicates=2,axiom_endpoints=6')
edits['prepare_recovery.py']=(orig,s)
orig=(T/'controls/common.template.py').read_text();s=common_scope(orig)
s=s.replace("==(2,2,2,4)","==(4,2,2,6)")
s=once(s,"need(P['providers']==author['providers'] and NAMES==(author['target']['module'],),'literal author provider records or singleton changed')","joins=json.loads((W/'input/pending_parent_acceptance_join.json').read_bytes())\n    selected=dict(author['accepted_providers'])\n    selected.update({n:j['selected_row'] for n,j in joins.items()})\n    need(P['providers']==selected and NAMES==(author['target']['module'],),'literal130 plus two additive accepted parent records changed')")
s=s.replace("len(theorem)==t['full_theorem_assertions']==2","len(theorem)==t['full_theorem_assertions']==4")
s=s.replace("len(re.findall(r'^example\\b',aud.decode(),re.M))==4","len(re.findall(r'^example\\b',aud.decode(),re.M))==6")
edits['controls/common.template.py']=(orig,s)
orig=(T/'preflight.py').read_text();s=common_scope(orig)
s=once(s,"check(c.P['providers']==author['providers'] and len(c.P['providers'])==132,'all132 complete author provider records literal')","joins=json.loads((W/'input/pending_parent_acceptance_join.json').read_bytes())\n    selected=dict(author['accepted_providers']);selected.update({n:j['selected_row'] for n,j in joins.items()})\n    check(c.P['providers']==selected and len(c.P['providers'])==132 and len(author['accepted_providers'])==130,'all130 frozen rows plus two actual parent records literal')")
s=s.replace('==(133,1,2,2,2,4)','==(133,1,4,2,2,6)')
s=s.replace("inherited['portable_recovery_authority']['historical_fourth_gate_imputed']","inherited['historical_boundaries']['historical_fourth_gate_imputed']")
s=s.replace('original126 qualifications plus four actual accepted parents retained','original130 qualifications plus two actual accepted parents retained').replace('original126 historical boundary unchanged','original130 historical boundary unchanged')
s=s.replace('full_theorems=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoints=4','full_theorems=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoints=6')
edits['preflight.py']=(orig,s)
orig=(T/'seal_controls.py').read_text();s=common_scope(orig)
s=s.replace('full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4','full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6')
edits['seal_controls.py']=(orig,s)
for name,(orig,s) in edits.items():
 ast.parse(s);put(W/name,s.encode())
 put(W/'reference/control_template13011'/name,orig.encode())
 put(W/'reference/control_template13011'/(name.replace('/','__')+'.diff'),''.join(difflib.unified_diff(orig.splitlines(True),s.splitlines(True),fromfile='13011/'+name,tofile='6105fourth/'+name)).encode())
put(W/'README.md',b'''# Fixed 6105 fourth continuation

One new module, BSixTenFiveFourthReturn, has four complete theorem assertions, two complete predicate signatures and bodies, and six axiom endpoints. Its whole source, audit and original source plan are unchanged.

The original source plan has 130 accepted providers and two pending-at-freeze parent records. Both parent proofs have now actually passed their original four gates. The new132-provider/133-node selection adds those exact completed records while retaining the entire two frozen pending records. No original source-plan label is overwritten.

The literal original130 pure authority helper is retained and invoked only over owned original metadata. Both direct parents retain full original config/manifest/provider inventory, source/audit, outcome/registry/completion and all action JSON/log bodies. The352 table has122 whole-identical rows and two different qualification prose fields for1399 and61414; all124 source/object/import identities and their original acceptance evidence agree. Both original metadata forms remain exact. Historical three-gate/1210-second qualifications are not upgraded.

The independent whole source/API peer remains1120/0 plus18 assessments, with the reviewer's matcher-only correction and disclosed prior supplier authorship retained. This preparation is an authority/source binding, not a repeated mathematical peer or native verification.

Root alone may invoke native execution after controller review. The original four action bodies, shared input checks,1200-second/8GiB/one-thread limits and official exact compiler/checker are retained. Pure preparation/preflight/seal use CPU6; Root native uses CPU7. No accepted-provider proof is built or replayed.

Preparation: taskset -c 6 python prepare_recovery.py, then preflight.py, then seal_controls.py. The seal prints the exact manifest digest and Root-only launch command.
''')
copy(Path(__file__),W/'reference/build_6105_controls.py')
write(W/'input/authority_materialization.json',dict(schema='p196.6105fourth.authority-materialization.v1',status='EXACT_ORIGINAL_METADATA_COPIED',records=copied,native_actions=0,provider_object_reads=0,provider_rebuilds=0,provider_replays=0))
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name!='capsule_inputs.json')
write(W/'capsule_inputs.json',dict(schema='p196.6105fourth.preparation-seed.v1',status='SOURCE_AND_AUTHORITY_READY_NO_NATIVE',files=[rec(p) for p in files],native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
print(json.dumps(dict(status='ASSEMBLED_EXACT_INPUTS',files=len(files),authority_copies=len(copied),controls=[rec(W/n) for n in edits],native_actions=0),indent=2))
