from pathlib import Path
import ast,difflib,hashlib,json,re
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
W=B/'root101-thirteen-zero-eleven-native-v1'
T=B/'root101-six-fourteen-fifteen-native-v1'
PARENTS={
 '1616':B/'root95-sixteen-sixteen-unused-native-retry-v2',
 '61414':B/'root95-six-fourteen-fourteen-native-recovery-v1',
 '1399':B/'root95-thirteen-nine-nine-native-recovery-v1',
 '69':B/'root94-six-nine-thirteen-native-repair-v3'}
RETAINED=('P196.Direct196Overflow.BSixteenSixteenReturn','P196.Direct196Overflow.BSixFourteenFourteenReturn','P196.Direct196Overflow.BThirteenNineNineReturn','P196.Direct196Overflow.BSixNineThirdBound')
HIST="dict(inherited_accepted_providers=126,additional_scoped_parents=4,inherited_baseline_qualifications_preserved=True,additional_original_historical_gate_records=5,historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)"
OLDHIST="dict(original84=84,additional_historical=13,additional_scoped_parents=2,original_historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)"
assert not (W/'controls/config.json').exists() and not (W/'stage').exists()
def bp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x.get(k,x.get('blob')) for k in ['bytes','sha256','git_blob']}
def rec(p):return dict(relative_path=str(p.relative_to(W)),**bp(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.exists() or p.read_bytes()==b,str(p)
 p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
copied=[]
def copy(src,dst,expected=None):
 assert src.is_file() and not src.is_symlink(),str(src)
 b=src.read_bytes()
 if expected is not None:assert bp(b)==norm(expected),(src,expected,bp(b))
 put(dst,b);copied.append(dict(source=str(src),destination=rec(dst)))
old=PARENTS['1616'];OC=json.loads((old/'controls/config.json').read_text());OM=json.loads((old/'controls/manifest.json').read_text());mf={x['relative_path']:x for x in OM['files']}
required={'controls/config.json','input/providers.json','stage/restoration.json','input/baseline120.json','input/original84.json','input/portable136.json','input/runtime_readiness.json'}
A=OC['portable_recovery_authority']
for key in ['scope_copy','priority9_result','extra_recovery_index','portable136','decoder_repair_history']:
 required.add(A[key]['relative_path'])
for key in ['provider_result','runtime_report','runtime_manifest']:
 required.add(A['baseline120'][key]['relative_path'])
for e in A['additional_historical_gates'].values():required.add(e['relative_path'])
for rel in sorted(required):copy(old/rel,W/'input/inherited1616'/rel,mf[rel])
copy(old/'controls/manifest.json',W/'input/inherited1616/controls/manifest.json')
req=json.loads((W/'input/control_helper_review/input_requirements.json').read_text())
for x in req['literal_helper_copies']:copy(old/x['relative_path'],W/x['relative_path'],x)
for tag,D in PARENTS.items():
 C=json.loads((D/'controls/config.json').read_text());registry=json.loads((D/'stage/accepted.json').read_text());assert len(registry)==1
 n=next(iter(registry));assert n==RETAINED[list(PARENTS).index(tag)]
 a=registry[n];o=json.loads(Path(a['outcome']).read_text());assert o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4
 rels={'controls/config.json','controls/manifest.json','input/providers.json','input/runtime_readiness.json','stage/restoration.json','stage/accepted.json','stage/completion.json'}
 rels.add('controls/'+Path(o['runner']['path']).name)
 for k in ['source_path','audit_path']:rels.add(C['targets'][0][k])
 for p in sorted(Path(a['outcome']).parent.iterdir()):
  assert p.is_file() and p.suffix in ['.json','.log','.lean']
  rels.add(str(p.relative_to(D)))
 for rel in sorted(rels):copy(D/rel,W/('input/accepted'+tag)/rel)
copy(W/'input/control_helper_review/provider_authority.py',W/'controls/provider_authority.py',dict(bytes=26606,sha256='c5859827c6cec6f1f8b82d63d0c25352daa08ba84c153646405e5f2a0f155587',git_blob='cb5ef867fa4ebcc2499875bf623b869b9c2a02c4'))
copy(W/'input/source_peer_adapter_review/source_peer.py',W/'controls/source_peer.py',dict(bytes=15912,sha256='9549d804ad2731f3542fe467110a40f80aa81be6cc253d3e2647f8d23c795925',git_blob='c4f04b569b26f841e06e7ab5af88d83bae6edde7'))
for name in ['runner.original.py','common.original.py']:copy(T/'reference'/name,W/'reference'/name)
copy(T/'controls/reference_gate_utility.py',W/'controls/reference_gate_utility.py')
edits={}
def once(s,b,a):
 assert s.count(b)==1,('nonunique edit',b,s.count(b))
 return s.replace(b,a,1)
def common_scope(s):
 s=s.replace('BSixFourteenFifteenReturn','BThirteenZeroElevenReturn').replace('six_fourteen_fifteen','thirteen_zero_eleven').replace('six-fourteen-fifteen-portable','thirteen-zero-eleven-portable')
 s=s.replace('p196.61415.','p196.13011.').replace('exact99','exact130').replace('selected99','selected130').replace('99/100','130/131').replace('one99','one130').replace('Root-only61415','Root-only13011')
 s=re.sub(r'\b99\b','130',s);s=re.sub(r'\b100\b','131',s)
 s=s.replace('inherited61414','inherited1616')
 oldret="('P196.Direct196Overflow.BSixFourteenFourteenReturn','P196.Direct196Overflow.BFifteenEightFamilyReturn')"
 s=s.replace(oldret,repr(RETAINED))
 s=s.replace("source_author='/root/issue_frontier',mathematical_contributor='/root',source_peer_authors=['/root']","source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/lean_environment/retained169_scope_check']")
 s=s.replace("C['source_author']=='/root/issue_frontier' and C['mathematical_contributor']=='/root' and C['source_peer_authors']==['/root']","C['source_author']=='/root' and C['mathematical_contributor']=='/root' and C['source_peer_authors']==['/root/lean_environment/retained169_scope_check']")
 s=s.replace("source_author='/root/issue_frontier'","source_author='/root'")
 s=s.replace(OLDHIST,HIST)
 s=s.replace('Pure99-provider','Pure130-provider')
 s=s.replace('Fixed61415 authority','Fixed13011 authority')
 s=s.replace('STAGED_EXACT_EXISTING_99_PROVIDERS','STAGED_EXACT_EXISTING_130_PROVIDERS')
 s=s.replace('all99 complete','all130 complete')
 s=s.replace('original97 historical boundary unchanged','original126 historical boundary unchanged')
 return s
s=(T/'prepare_recovery.py').read_text();orig=s;s=common_scope(s)
s=once(s,"H=BASE/'root95-six-fourteen-fourteen-native-recovery-v1'/'stage'\nF=BASE/'root95-fifteen-eight-family-native-recovery-v1'/'stage'","STAGES=tuple(BASE/x/'stage' for x in ('root95-sixteen-sixteen-unused-native-retry-v2','root95-six-fourteen-fourteen-native-recovery-v1','root95-thirteen-nine-nine-native-recovery-v1','root94-six-nine-thirteen-native-repair-v3'))")
s=once(s,"second=json.loads((W/'input/accepted1518/input/providers.json').read_bytes())\n","")
s=once(s,"need(len(oldp['providers'])==97 and len(second['providers'])==97 and all(oldp['providers'].get(n)==r for n,r in second['providers'].items()),'exact97 second-parent subset differs')","need(len(oldp['providers'])==126,'literal126 provider count differs')")
s=s.replace('literal97 plus two parents differs','literal126 plus four parents differs')
s=s.replace('exact existing accepted97 closure and two actual parent objects; no new proof or restoration','exact existing accepted126 closure and four actual parent objects; no new proof or restoration')
s=once(s,"for D in (H,F):","for D in STAGES:")
s=once(s,"source=W/'input/source_packet'/a['source']['path'];audit=W/'input/source_packet'/a['audit']['path']","source=W/'input/source_packet'/Path(a['source']['path']).name;audit=W/'input/source_packet'/Path(a['audit']['path']).name")
s=once(s,"write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/report.json'),passed=412,failed=0,mathematical_assessments=16,source_author='/root',mathematical_contributor='/root',reviewer='/root',prior_mathematical_discussion_disclosed=True,native_actions=0))","write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/review.json'),original_observed_passed=402,original_observed_failed=0,mathematical_assessments=20,source_author='/root',reviewer='/root/lean_environment/retained169_scope_check',original_raw_check_array='LOST_UNSEALED_NOT_RECONSTRUCTED',original_checker='LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT',new_metadata_adapter=rec(W/'controls/source_peer.py'),original_mathematical_peer_reexecuted=False,native_actions=0))")
s=once(s,"for tag,n in [('61414',RETAINED[0]),('1518',RETAINED[1])]:","for tag,n in zip(('1616','61414','1399','69'),RETAINED):")
s=once(s,"need(author['providers'][n]['original_accepted_record']==registry[n],'original parent accepted record changed')","need((all(author['providers'][n].get(k)==v for k,v in registry[n].items()) if tag=='69' else author['providers'][n]['original_accepted_record']==registry[n]),'original parent accepted record changed')")
s=once(s,"provider_authority=dict(inherited_root='input/inherited1616',inherited_helpers=[rec(W/'input/inherited1616/controls/subset_authority.py')],exact_parent_roots={'61414':'input/accepted61414','1518':'input/accepted1518'},accepted_dependency_rebuilds=0,accepted_dependency_replays=0)","provider_authority=dict(inherited_root='input/inherited1616',inherited_helpers=[rec(W/'controls/portable_authority.py'),rec(W/'controls/baseline120_authority.py')],exact_parent_roots={x:'input/accepted'+x for x in ('1616','61414','1399','69')},accepted_dependency_rebuilds=0,accepted_dependency_replays=0)")
s=s.replace("inherited_provider_count=97,retained_native_provider_count=2,active_provider_count=130+index","inherited_provider_count=126,retained_native_provider_count=4,active_provider_count=130+index")
s=s.replace('one full2/two-predicate target, exact130 providers','one full2/two-predicate target, exact130 providers')
s=s.replace('"""Pure130-provider preparation','"""Pure130-provider preparation')
edits['prepare_recovery.py']=(orig,s)
for name in ['controls/common.template.py','preflight.py','seal_controls.py']:
 orig=(T/name).read_text();s=common_scope(orig)
 if name=='preflight.py':
  s=s.replace('original97 qualifications plus two actual accepted parents retained','original126 qualifications plus four actual accepted parents retained')
 edits[name]=(orig,s)
for name,(orig,s) in edits.items():
 ast.parse(s);put(W/name,s.encode())
 put(W/'reference/control_template61415'/name,orig.encode())
 put(W/'reference/control_template61415'/(name.replace('/','__')+'.diff'),''.join(difflib.unified_diff(orig.splitlines(True),s.splitlines(True),fromfile='61415/'+name,tofile='13011/'+name)).encode())
readme="""# Fixed 13011 native preparation

This fresh scope contains one new module, BThirteenZeroElevenReturn: two complete theorem assertions, two complete predicate signatures and bodies, and four axiom endpoints. The selected source, audit and source plan are byte-identical to the reviewed packet.

The exact130-provider/131-node graph consists of the literal126 accepted-provider inventory used by the accepted1616 scope, plus four original completed supplier records:1616,61414,1399 and69. Every original source/object tuple and historical qualification is retained. Original historical three-gate/1210-second records are not upgraded. No accepted-provider compile or checker replay is planned.

The independent whole source/API peer reports the observed402/0 result and20 assessments. Its original unsealed raw check array and checker working text were lost during runtime replacements; they are not reconstructed. The exact whole report,165-payload input map and fresh source-peer adapter preserve that limitation.

Root alone may invoke the new four native gates after independent controller review. Pure preparation, preflight and sealing use CPU6; native execution uses CPU7, one thread,1200 seconds and8GiB per action. The four action bodies and the complete shared stage checks are literal copies of the accepted reference.

Preparation:
  taskset -c 6 python prepare_recovery.py
  taskset -c 6 python preflight.py
  taskset -c 6 python seal_controls.py

The exact manifest digest and Root-only launch command are produced by the seal. No target native action has occurred during assembly.
"""
put(W/'README.md',readme.encode())
copy(Path(__file__),W/'reference/build_13011_controls.py')
write(W/'input/authority_materialization.json',dict(schema='p196.13011.authority-materialization.v1',status='EXACT_ORIGINAL_METADATA_COPIED',records=copied,native_actions=0,provider_object_reads=0,provider_rebuilds=0,provider_replays=0))
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name!='capsule_inputs.json')
write(W/'capsule_inputs.json',dict(schema='p196.13011.preparation-seed.v1',status='SOURCE_AND_AUTHORITY_READY_NO_NATIVE',files=[rec(p) for p in files],native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
print(json.dumps(dict(status='ASSEMBLED_EXACT_INPUTS',files=len(files),authority_copies=len(copied),controls=[rec(W/n) for n in edits],native_actions=0),indent=2))

