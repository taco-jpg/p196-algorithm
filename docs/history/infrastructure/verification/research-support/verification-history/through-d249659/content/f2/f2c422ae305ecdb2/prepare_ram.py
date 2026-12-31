from pathlib import Path
import ast,copy,hashlib,json,shutil
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc');O=B/'root105-six-two-one-native-v1';T=B/'root107-six-two-one-ram-native-retry-v2'
W=B/'root108-five-nine-five-fourteen-native-v1';R=Path('/dev/shm/p196-5c8c-root108-59514-v1');OR=Path('/dev/shm/p196-5c8c-root107-621-ram-v2')
L=Path('/workspace/library-files');S=W/'input/source_packet';Q=W/'peers/independent';H=L/'p196-root95-coordination-5c8c105226cc';D=H
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(b,x):assert dig(b)=={k:x[k] for k in ('bytes','sha256','git_blob')}
def meta_rel(x):return x.get('relative_path') or x.get('name') or Path(x['path']).name
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b;return
 p.write_bytes(b)
def dump(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def edit(s,a,b,rows):assert s.count(a)==1,(a,s.count(a));rows.append(dict(before=a,after=b));return s.replace(a,b,1)
assert W.is_dir() and not (W/'controls/config.json').exists() and (not R.exists() or (W/'preparation_history/first_prepare_failure.json').is_file())
base=json.loads((O/'controls/config.json').read_bytes());P=json.loads((O/'input/providers.json').read_bytes());plan=json.loads((S/'dependency_plan.json').read_bytes());mp=json.loads((Q/'path_map.json').read_bytes())
assert dig((O/'controls/config.json').read_bytes())['git_blob']=='a96836ca55bf1a7e81a31815ea924b15a376ce68'
assert dig((O/'input/providers.json').read_bytes())['git_blob']=='78ea1351b97ce7611f4d3d843a64c1040b101294'
assert dig((S/'dependency_plan.json').read_bytes())['git_blob']=='bcabc5c3b55f9f218eebc124b870186765236de1' and plan['providers']==P['providers'] and len(P['providers'])==124
assert mp['check_count']==566 and mp['failure_count']==0 and mp['findings']==[] and mp['assessment_count']==26
for x in mp['files']:exact((Q/meta_rel(x)).read_bytes(),x)
author=json.loads((S/'path_map.json').read_bytes())
for x in author['payloads']:exact((S/meta_rel(x)).read_bytes(),x)
helper_join=json.loads((W/'input/source_peer_helper.json').read_text());assert dig((H/'59514_source_peer.py').read_bytes())=={k:helper_join[k] for k in ('bytes','sha256','git_blob')}
W.mkdir(parents=True,exist_ok=True)
for x in author['payloads']:put(W/'input/source_packet'/meta_rel(x),(S/meta_rel(x)).read_bytes())
put(W/'input/source_packet/path_map.json',(S/'path_map.json').read_bytes())
for x in mp['files']:put(W/'peers/independent'/meta_rel(x),(Q/meta_rel(x)).read_bytes())
put(W/'peers/independent/path_map.json',(Q/'path_map.json').read_bytes())
put(W/'input/source_plan.selected.json',(S/'dependency_plan.json').read_bytes());put(W/'input/providers.json',(O/'input/providers.json').read_bytes())
put(W/'input/runtime_readiness.json',(O/'input/runtime_readiness.json').read_bytes())
for name in ['common.py','run_six_two_one.py','config.json']:put(W/'reference/template'/name,(T/'controls'/name).read_bytes())
for name in ['reference_gate_utility.py']:put(W/'controls'/name,(T/'controls'/name).read_bytes())
put(W/'controls/provider_authority.py',(D/'59514_provider_authority.py').read_bytes());put(W/'controls/ram_guard.py',(D/'59514_ram_guard.py').read_bytes());put(W/'controls/source_peer.py',(H/'59514_source_peer.py').read_bytes())
N=plan['target']['module'];ns='Direct196Overflow.'+N.rsplit('.',1)[1];source=(S/'BFiveNineFiveFourteenReturn.lean').read_bytes();audit=(S/'BFiveNineFiveFourteenReturn.full2.audit.lean').read_bytes();exact(source,plan['target']['source']);exact(audit,plan['target']['audit'])
source_rel='sources/'+N.replace('.','/')+'.lean';audit_rel='audits/BFiveNineFiveFourteenReturn.full2.audit.lean';put(W/source_rel,source);put(W/audit_rel,audit)
dump(W/'input/dependency_graph.json',plan['graph']);gp=dict(schema='p196.59514.minimal-source-graph.v1',graph=plan['graph'],provider_order=P['topological_order'],target_order=[N],standard_runtime_roots=['Lean','Std'],provider_count=124,node_count=125,accepted_provider_count=124,pending_provider_count=0)
dump(W/'input/source_graph_plan.json',gp)
total=sum(x['object']['bytes'] for x in P['providers'].values());assert shutil.disk_usage('/dev/shm').free>total+32*1024*1024
if not R.exists():R.mkdir(mode=0o700)
(W/'stage').mkdir(exist_ok=True)
copied=[]
for n,x in P['providers'].items():
 row={'module':n}
 for k,folder,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
  rel=Path(folder)/Path(*n.split('.')).with_suffix(suffix);p=OR/rel;assert p.is_file() and not p.is_symlink();b=p.read_bytes();exact(b,x[k]);put(R/rel,b);exact((R/rel).read_bytes(),x[k]);row[k]=dict(source_path=str(p),stage_path=str(R/rel),**dig(b))
 copied.append(row)
put(R/source_rel,source);put(R/audit_rel,audit)
dump(W/'stage/restoration.json',dict(schema='p196.59514.exact124-ram-restoration.v1',status='RESTORED_EXACT124',providers=124,object_bytes=total,pairs=copied,target_source=dig(source),target_audit=dig(audit),native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0))
C=copy.deepcopy(base);C.update(schema='p196.59514.ram-native-contract.v1',status='PREPARED_SOURCE_PEER_COMPLETE_NATIVE_NOT_RUN',source_peer_authors=['/root/lean_environment/retained169_scope_check'],full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,ram_stage=str(R),persistent_evidence_root=str(W/'stage'),fixed_order=[N],fixed_graph_count=125)
theorems=[ns+'.previous_five_nine_five_fourteen',ns+'.actual_five_nine_five_fourteen_width'];defs=[ns+'.FiveNineFiveFourteenEarlierAt'];target=copy.deepcopy(plan['target']);target.update(source_path=source_rel,audit_path=audit_rel,endpoints=theorems+defs,source_endpoints=theorems+defs,theorem_endpoints=theorems,definition_endpoints=defs,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root');C['targets']=[target]
C['closure']=dict(combined_inventory=dict(path=str(W/'input/providers.json'),**dig((W/'input/providers.json').read_bytes())),providers=124,source_bytes=sum(x['source']['bytes'] for x in P['providers'].values()),object_bytes=total)
C['source_graph_plan']=dict(path=str(W/'input/source_graph_plan.json'),**dig((W/'input/source_graph_plan.json').read_bytes()))
C['source_packet_maps']=[rec(W/'input/source_packet/path_map.json')];C['source_packet_payloads']=[rec(W/'input/source_packet'/meta_rel(x)) for x in author['payloads']]
C['source_peers']=[rec(W/'peers/independent/path_map.json')];C['source_peer_payloads']=[rec(W/'peers/independent'/meta_rel(x)) for x in mp['files']]
old_refs={}
for name,rel in [('config','controls/config.json'),('providers','input/providers.json'),('helper','controls/provider_authority.py'),('source_plan','input/source_plan.selected.json'),('reference_inventory','input/original124_reference.json')]:old_refs[name]=dict(relative_path=rel,**dig((O/rel).read_bytes()))
C['provider_authority'].update(immutable_621_context=dict(root=str(O),files=old_refs),old621_target_acceptance_imputed=False,selected_plan=rec(W/'input/source_plan.selected.json'))
C['authority_inputs']=[rec(p) for root in [W/'input',W/'peers'] for p in sorted(root.rglob('*')) if p.is_file()]
dump(W/'controls/config.json',C)
common=(T/'controls/common.py').read_text();ce=[]
for a,b in [
 ('Fixed621 authority: exact124 accepted providers and one full4/no-predicate target.','Fixed59514 authority: exact124 accepted providers and one full2/one-predicate target.'),
 ("NAMES=('P196.Direct196Overflow.BSixTwoOneObstruction',)","NAMES=('P196.Direct196Overflow.BFiveNineFiveFourteenReturn',)"),
 (dig((T/'controls/config.json').read_bytes())['sha256'],dig((W/'controls/config.json').read_bytes())['sha256']),
 ("==(4,0,0,4),'full4/no-predicate accounting changed'","==(2,1,1,3),'full2/one-predicate accounting changed'"),
 ("C['source_peer_authors']==['/root/lean_environment']","C['source_peer_authors']==['/root/lean_environment/retained169_scope_check']"),
 ("len(theorem)==t['full_theorem_assertions']==4 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==0,'full4/no-predicate accounting changed'","len(theorem)==t['full_theorem_assertions']==2 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==1,'full2/one-predicate accounting changed'"),
 ("checked==defs==[] and examples==theorem and len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==0 and len(re.findall(r'^example\\b',aud.decode(),re.M))==4 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==0,'complete four theorem examples/no-predicate audit inventory changed'","checked==defs and len(defs)==1 and examples==theorem and len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==1 and len(re.findall(r'^example\\b',aud.decode(),re.M))==3 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==1,'complete two theorem examples/one full predicate-body audit inventory changed'")
]:common=edit(common,a,b,ce)
put(W/'controls/common.py',common.encode())
oldrun=(T/'controls/run_six_two_one.py').read_text();runner=oldrun;re=[]
for a,b in [
 ('Root-only621 continuation: one full4/no-predicate target, exact124 providers, unchanged four gates.','Root-only59514 continuation: one full2/one-predicate target, exact124 providers, unchanged four gates.'),
 ("schema='p196.six-two-one-ram-native-retry.v2'","schema='p196.five-nine-five-fourteen-ram-native.v1'"),
 ('full_theorem_assertions=4,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=4,successful_proof_actions=4','full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4')
]:runner=edit(runner,a,b,re)
put(W/'controls/run_five_nine_five_fourteen.py',runner.encode())
gate=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode();assert gate(runner)==gate(oldrun)
dump(W/'controls/control_delta.json',dict(schema='p196.59514.control-adaptation.v1',common_edits=ce,runner_edits=re,four_gate_body=dig(gate(runner)),four_gate_body_literal=True,shared_check_inputs_literal=True,original_template_root=str(T),original124_reference_root=str(O),pending621_imported=False,whole_provider_rows_literal=124,selected_source=dig(source),selected_audit=dig(audit),source_peer=rec(W/'peers/independent/path_map.json'),native_actions=0,accepted_provider_replays=0))
for src,dst in [('preflight_59514_ram.py','preflight.py'),('seal_59514_ram.py','seal_controls.py')]:put(W/dst,(D/src).read_bytes())
put(W/'prepare_ram.py',Path(__file__).read_bytes())
for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_NO_NATIVE',root=str(W),ram=str(R),provider_count=124,graph_count=125,full_theorems=2,predicates=1,config=rec(W/'controls/config.json'),runner=rec(W/'controls/run_five_nine_five_fourteen.py')),indent=2))
