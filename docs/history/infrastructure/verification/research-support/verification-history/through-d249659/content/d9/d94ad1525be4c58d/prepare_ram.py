from pathlib import Path
import ast,copy,hashlib,json,shutil
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc');L=Path('/workspace/library-files')
O=B/'root105-six-two-one-native-v1';T=B/'root108-five-nine-five-fourteen-native-v1';A=B/'root107-six-two-one-normalized-ram-retry-v3'
W=B/'root108-twelve-four-two-native-v1';R=Path('/dev/shm/p196-5c8c-root108-1242-v1');OR=Path('/dev/shm/p196-5c8c-root107-621-ram-v2')
S=L/'p196-root108-twelve-four-two-source-5c8c105226cc';Q=L/'p196-root108-twelve-four-two-review-5c8c105226cc';D=Path(__file__).resolve().parent
N='P196.Direct196Overflow.BSixTwoOneObstruction';NEW='P196.Direct196Overflow.BTwelveFourTwoObstruction'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(b,x):assert dig(b)==dict(bytes=x['bytes'],sha256=x['sha256'],git_blob=x.get('git_blob',x.get('sha',x.get('blob'))))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b;return
 p.write_bytes(b)
def dump(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def edit(s,a,b,rows):assert s.count(a)==1,(a,s.count(a));rows.append(dict(before=a,after=b));return s.replace(a,b,1)
assert W.is_dir() and not (W/'controls/config.json').exists() and not R.exists()
base=json.loads((O/'controls/config.json').read_bytes());oldP=json.loads((O/'input/providers.json').read_bytes());plan=json.loads((S/'dependency_plan.json').read_bytes())
packet=(W/'input/source_packet.json').read_bytes();assert dig(packet)['git_blob']=='0b0d94ec32711df950556ed1122102e3d61905fa';author=json.loads(packet)
assert dig((S/'dependency_plan.json').read_bytes())['git_blob']=='325b16e6d63fa848f6ca333eee223c05c7e2191c'
assert {n:x for n,x in plan['providers'].items() if n!=N}==oldP['providers'] and len(plan['providers'])==125
assert plan['topological_order']==oldP['topological_order']+[N,NEW]
for x in author['paths']:
 p=S/x['path'];b=p.read_bytes();exact(b,x);put(W/'input/source_packet'/x['path'],b)
put(W/'input/source_plan.selected.json',(S/'dependency_plan.json').read_bytes())
mp=json.loads((Q/'path_map.json').read_bytes());assert dig((Q/'path_map.json').read_bytes())['git_blob']=='09aa27d8520ff3a66bb45b304b6cdf73680b4b88'
assert mp['passed']==348 and mp['failed']==mp['unresolved_findings']==0 and mp['assessment_count']==15
put(W/'peers/independent/path_map.json',(Q/'path_map.json').read_bytes())
for x in mp['files']:b=(Q/x['relative_path']).read_bytes();exact(b,x);put(W/'peers/independent'/x['relative_path'],b)
P=copy.deepcopy(oldP);P.update(schema='p196.1242.exact125-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_PROVIDERS',providers=plan['providers'],topological_order=plan['topological_order'][:-1],source_plan=dict(path=str(W/'input/source_plan.selected.json'),**dig((W/'input/source_plan.selected.json').read_bytes())))
dump(W/'input/providers.json',P);put(W/'input/runtime_readiness.json',(O/'input/runtime_readiness.json').read_bytes())
for name in ['common.py','run_five_nine_five_fourteen.py','config.json']:put(W/'reference/template'/name,(T/'controls'/name).read_bytes())
put(W/'controls/reference_gate_utility.py',(T/'controls/reference_gate_utility.py').read_bytes())
for src,dst in [('1242_provider_authority.py','provider_authority.py'),('1242_source_peer.py','source_peer.py'),('1242_ram_guard.py','ram_guard.py')]:put(W/'controls'/dst,(D/src).read_bytes())
assert dig((W/'controls/source_peer.py').read_bytes())['git_blob']=='4997f4ed5f93ab7169b2859af4597623c53ac386'
source=(S/'BTwelveFourTwoObstruction.lean').read_bytes();audit=(S/'BTwelveFourTwoObstruction.full1.audit.lean').read_bytes();exact(source,plan['target']['source']);exact(audit,plan['target']['audit'])
source_rel='sources/'+NEW.replace('.','/')+'.lean';audit_rel='audits/BTwelveFourTwoObstruction.full1.audit.lean';put(W/source_rel,source);put(W/audit_rel,audit)
dump(W/'input/dependency_graph.json',plan['graph']);dump(W/'input/source_graph_plan.json',dict(schema='p196.1242.minimal-source-graph.v1',graph=plan['graph'],provider_order=P['topological_order'],target_order=[NEW],standard_runtime_roots=['Lean','Std'],provider_count=125,node_count=126,accepted_provider_count=125,pending_provider_count=0))
reg=json.loads((A/'stage/accepted.json').read_bytes());assert list(reg)==[N] and reg[N]==plan['providers'][N]['original_acceptance_record']
attempt=Path(reg[N]['outcome']).parent;o=json.loads((attempt/'outcome.json').read_bytes());assert o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4
roles={};frozen_roles={}
inputs={'outcome':attempt/'outcome.json','registry':A/'stage/accepted.json','completion':A/'stage/completion.json','config':A/'controls/config.json','manifest':A/'controls/manifest.json','providers':A/'input/providers.json','runner':A/'controls/run_six_two_one.py','runtime_readiness':A/'input/runtime_readiness.json','restoration':A/'stage/restoration.json','source':Path(reg[N]['source']['path']),'audit':Path(reg[N]['audit']['path']),'imported_audit':attempt/'ImportedAudit.lean','delta_map':A/'peers/native_delta/path_map.json','delta_report':A/'peers/native_delta/review.json','repair_record':A/'input/native_repair/author/repair_record.json','historical_source':A/'input/native_repair/failed_source.lean','failed_v2_outcome':A/'input/native_repair/failure/outcome.json','old_unknown_outcome':A/'input/host_interruption/outcome.original.json','whole_peer_map':A/'peers/independent/path_map.json','whole_peer_report':A/'peers/independent/review.json','evidence_map':L/'p196-621-accepted-evidence-5c8c105226cc/remote_map.json','publication_receipt':L/'p196-621-accepted-evidence-5c8c105226cc/publication_receipt.json'}
mf={x['relative_path']:x for x in json.loads((A/'controls/manifest.json').read_bytes())['files']}
for key,p in inputs.items():
 dst=W/'input/accepted621'/(key+p.suffix);put(dst,p.read_bytes());roles[key]=rec(dst)
 if p.is_relative_to(A) and str(p.relative_to(A)) in mf:exact(dst.read_bytes(),mf[str(p.relative_to(A))]);frozen_roles[key]=str(p.relative_to(A))
actions=[]
for name in ['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']:
 row={}
 for kind,suffix in [('record','.json'),('log','.log')]:p=attempt/(name+suffix);dst=W/'input/accepted621/actions'/p.name;put(dst,p.read_bytes());row[kind]=rec(dst)
 actions.append(row)
desc=dict(original_context=str(A),original_status='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE',qualification='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE',new_mathematical_credit_for_reused_provider=0,accepted_dependency_replays=0,roles=roles,actions=actions,files=[rec(p) for p in sorted((W/'input/accepted621').rglob('*')) if p.is_file()],frozen_role_paths=frozen_roles,prior_interrupted60305_status='UNKNOWN_ABANDONED_AFTER_HOST_LOSS_WITHOUT_RESULT',prior68294_status='FAILED_PRESERVED',selected_source_compatibility='EXACT_PLUS99_PROOF_TYPE_NORMALIZATION_ONLY',original_whole_source_peer='96693022a141480f0c3f796cb0ec3381e37071a5',new_delta_peer='43dc5104d4c4cff41bcf39941944346f41dd04f7',complete_native_control_capsule='a3c78907aae8f0217c792da5aa07a8a170ec7408')
total=sum(x['object']['bytes'] for x in P['providers'].values());assert shutil.disk_usage('/dev/shm').free>total+32*1024*1024;R.mkdir(mode=0o700);(W/'stage').mkdir(exist_ok=True);copied=[]
for n,x in P['providers'].items():
 row={'module':n}
 for k,folder,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
  rel=Path(folder)/Path(*n.split('.')).with_suffix(suffix)
  p=Path(x['persistent_object_path']) if n==N and k=='object' else Path(x['source']['path']) if n==N else OR/rel
  assert p.is_file() and not p.is_symlink();b=p.read_bytes();exact(b,x[k]);put(R/rel,b);exact((R/rel).read_bytes(),x[k]);row[k]=dict(source_path=str(p),stage_path=str(R/rel),**dig(b))
 copied.append(row)
put(R/source_rel,source);put(R/audit_rel,audit)
dump(W/'stage/restoration.json',dict(schema='p196.1242.exact125-ram-restoration.v1',status='RESTORED_EXACT125',providers=125,object_bytes=total,pairs=copied,target_source=dig(source),target_audit=dig(audit),native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0))
C=copy.deepcopy(base);C.update(schema='p196.1242.ram-native-contract.v1',status='PREPARED_SOURCE_PEER_COMPLETE_NATIVE_NOT_RUN',source_peer_authors=['/root/issue_frontier'],full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,ram_stage=str(R),persistent_evidence_root=str(W/'stage'),fixed_order=[NEW],fixed_graph_count=126,inherited_retained_acceptances=copy.deepcopy(base['retained_acceptances']),additional_scoped_native_provider_count=1)
target=copy.deepcopy(plan['target']);eps=target['axiom_endpoints'];target.update(source_path=source_rel,audit_path=audit_rel,endpoints=eps,source_endpoints=eps,theorem_endpoints=eps,definition_endpoints=[],credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root');C['targets']=[target]
C['retained_acceptances'][N]=desc;C['retained_provider_reference_roots']={n:C['provider_authority']['original_root'] for n in base['retained_acceptances']};C['retained_provider_reference_roots'][N]=str(W)
C['closure']=dict(combined_inventory=dict(path=str(W/'input/providers.json'),**dig((W/'input/providers.json').read_bytes())),providers=125,source_bytes=sum(x['source']['bytes'] for x in P['providers'].values()),object_bytes=total)
C['source_graph_plan']=dict(path=str(W/'input/source_graph_plan.json'),**dig((W/'input/source_graph_plan.json').read_bytes()))
C['source_packet_maps']=[rec(W/'input/source_packet.json')];C['source_packet_payloads']=[rec(W/'input/source_packet'/x['path']) for x in author['paths']]
C['source_peers']=[rec(W/'peers/independent/path_map.json')];C['source_peer_payloads']=[rec(W/'peers/independent'/x['relative_path']) for x in mp['files']]
refs={name:dict(relative_path=rel,**dig((O/rel).read_bytes())) for name,rel in [('config','controls/config.json'),('providers','input/providers.json'),('helper','controls/provider_authority.py'),('source_plan','input/source_plan.selected.json'),('reference_inventory','input/original124_reference.json')]}
C['provider_authority'].update(immutable_old124_context=dict(root=str(O),files=refs),selected_plan=rec(W/'input/source_plan.selected.json'),new_scoped_native_provider_count=1,accepted621_full_four_gate_join=True)
C['authority_inputs']=[rec(p) for root in [W/'input',W/'peers'] for p in sorted(root.rglob('*')) if p.is_file()]
dump(W/'controls/config.json',C)
common=(T/'controls/common.py').read_text();ce=[]
for a,b in [
 ('Fixed59514 authority: exact124 accepted providers and one full2/one-predicate target.','Fixed1242 authority: exact125 accepted providers and one full1/no-predicate target.'),
 ("NAMES=('P196.Direct196Overflow.BFiveNineFiveFourteenReturn',)","NAMES=('P196.Direct196Overflow.BTwelveFourTwoObstruction',)"),
 ("RETAINED=('P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn')","RETAINED=('P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn','P196.Direct196Overflow.BSixTwoOneObstruction')"),
 (dig((T/'controls/config.json').read_bytes())['sha256'],dig((W/'controls/config.json').read_bytes())['sha256']),
 ("len(P['providers'])==124 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed1/124 scope changed'","len(P['providers'])==125 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed1/125 scope changed'"),
 ("==(2,1,1,3),'full2/one-predicate accounting changed'","==(1,0,0,1),'full1/no-predicate accounting changed'"),
 ("C['source_peer_authors']==['/root/lean_environment/retained169_scope_check']","C['source_peer_authors']==['/root/issue_frontier']"),
 ("len(theorem)==t['full_theorem_assertions']==2 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==1,'full2/one-predicate accounting changed'","len(theorem)==t['full_theorem_assertions']==1 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==0,'full1/no-predicate accounting changed'"),
 ("checked==defs and len(defs)==1 and examples==theorem and len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==1 and len(re.findall(r'^example\\b',aud.decode(),re.M))==3 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==1,'complete two theorem examples/one full predicate-body audit inventory changed'","checked==defs==[] and examples==theorem and len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==0 and len(re.findall(r'^example\\b',aud.decode(),re.M))==1 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==0,'one complete theorem example/no-predicate audit inventory changed'"),
 ("len(graph)==125 and roots=={'Lean','Std'},'minimal124/125 source graph changed'","len(graph)==126 and roots=={'Lean','Std'},'minimal125/126 source graph changed'"),
 ("plan['provider_count']==124 and plan['node_count']==125","plan['provider_count']==125 and plan['node_count']==126")
]:common=edit(common,a,b,ce)
put(W/'controls/common.py',common.encode())
oldrun=(T/'controls/run_five_nine_five_fourteen.py').read_text();runner=oldrun;re=[]
for a,b in [
 ('Root-only59514 continuation: one full2/one-predicate target, exact124 providers, unchanged four gates.','Root-only1242 continuation: one full1/no-predicate target, exact125 providers, unchanged four gates.'),
 ("schema='p196.five-nine-five-fourteen-ram-native.v1'","schema='p196.twelve-four-two-ram-native.v1'"),
 ('inherited_provider_count=122,retained_native_provider_count=2,active_provider_count=124+index','inherited_provider_count=122,retained_native_provider_count=3,active_provider_count=125+index'),
 ("retained_provider_acceptances=C['retained_acceptances'],retained_provider_reference_root=C['provider_authority']['original_root'],","retained_provider_acceptances=C['retained_acceptances'],retained_provider_reference_root=C['provider_authority']['original_root'],retained_provider_reference_roots=C['retained_provider_reference_roots'],"),
 ('full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4','full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,successful_proof_actions=4')
]:runner=edit(runner,a,b,re)
put(W/'controls/run_twelve_four_two.py',runner.encode())
gate=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode();assert gate(runner)==gate(oldrun)
oldcommon=(T/'controls/common.py').read_text()
assert common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):]
dump(W/'controls/control_delta.json',dict(schema='p196.1242.control-adaptation.v1',common_edits=ce,runner_edits=re,four_gate_body=dig(gate(runner)),four_gate_body_literal=True,shared_check_inputs_literal=True,original_template_root=str(T),original124_reference_root=str(O),accepted621_imported=True,whole_old_provider_rows_literal=124,accepted621_original_actions=4,selected_source=dig(source),selected_audit=dig(audit),source_peer=rec(W/'peers/independent/path_map.json'),native_actions=0,accepted_provider_replays=0))
for src,dst in [('preflight_1242_ram.py','preflight.py'),('seal_1242_ram.py','seal_controls.py')]:put(W/dst,(D/src).read_bytes())
put(W/'prepare_ram.py',Path(__file__).read_bytes())
for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_NO_NATIVE',root=str(W),ram=str(R),provider_count=125,graph_count=126,full_theorems=1,predicates=0,config=rec(W/'controls/config.json'),runner=rec(W/'controls/run_twelve_four_two.py')),indent=2))
