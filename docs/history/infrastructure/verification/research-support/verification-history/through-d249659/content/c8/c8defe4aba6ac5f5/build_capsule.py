#!/usr/bin/env python3
"""Reconstruct the uninvoked699 controls from retained literal templates; no native."""
from pathlib import Path
import hashlib,json,re,shutil
W=Path(__file__).resolve().parent
B=W.parent
T=B/'root95-two-one-nine-native-recovery-v1'
V=B/'root95-thirteen-nine-nine-native-recovery-v1'
E=Path('/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc')
def read(p):return Path(p).read_text()
def obj(p):return json.loads(Path(p).read_bytes())
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def put(p,b):
 p=Path(p);b=b.encode() if isinstance(b,str) else b;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def js(p,o):put(p,json.dumps(o,ensure_ascii=False,indent=2)+'\n')
def pin(p):return dig(Path(p).read_bytes())
for prefix in ('input/source_packet','peers/699'):
 m=obj(W/prefix/'path_map.json')
 for r in m['files']:
  p=W/prefix/r['path'];b=p.read_bytes()
  if dig(b)!=normal(r) and b.endswith(b'\n') and dig(b[:-1])==normal(r):p.write_bytes(b[:-1]);b=b[:-1]
  assert dig(b)==normal(r),str(p)
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists()
for name in ('input/base140.json','input/baseline120.json','input/original84.json','input/extra9_restoration_index.json','reference/common.original.template.py','reference/runner.original.py','reference/baseline_authority.original.py','controls/reference_gate_utility.py','controls/baseline120_authority.py','input/priority9_restoration_actual.json'):
 put(W/name,(T/name).read_bytes())
put(W/'input/additional7_restoration_actual.json',(E/'additional7_restoration_report.json').read_bytes())
base=obj(T/'input/base140.json');p120=obj(T/'input/baseline120.json');actual=obj(E/'additional7_restoration_report.json');evidence=actual['native_evidence']
native=['P196.Direct196Overflow.BFifteenThreeFivePlusReturn','P196.Direct196Overflow.BFifteenTwelveThirdGap','P196.Direct196Overflow.BThreeFourNineReturn']
tags=['F1','Gap','349'];outcomes={};registries={}
for n,tag in zip(native,tags):
 attempt='context/stage/attempt/' if tag=='349' else 'stage/attempts/'+n.rsplit('.',1)[1]+'/attempt01/'
 row=next(x for x in evidence if x['origin'].startswith(tag+':') and x['role']==attempt+'outcome.json');outcomes[n]=obj(row['path'])
 reg=next(x for x in evidence if x['origin'].startswith(tag+':') and x['role']==('context/stage/accepted.json' if tag=='349' else 'stage/accepted.json'));registries[n]=obj(reg['path'])
catalog=dict(base['providers'])
for n in native[:2]:catalog[n]=dict(registries[n][n],module=n,imports=outcomes[n]['imports'],acceptance_kind='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE')
source=read(W/'input/source_packet/source/BSixNineNineReturn.lean');roots=re.findall(r'^import (.+)$',source,re.M)
needed=set()
def visit(n):
 if n=='Std' or n in needed:return
 needed.add(n)
 for d in catalog[n]['imports']:visit(d)
for n in roots:visit(n)
assert len(needed)==131 and set(p120['providers'])<=needed
P=dict(base,providers={n:catalog[n] for n in base['providers'] if n in needed},schema='p196.six-nine-nine.accepted131-selection.v1',status='EXACT_ACCEPTED_DEPENDENCY_SELECTION_NO_NATIVE',provider_count=131,roots=roots)
for n in native[:2]:P['providers'][n]=catalog[n]
P['topological_order']=[n for n in base['topological_order'] if n in needed]+native[:2]
P['graph']={n:P['providers'][n]['imports'] for n in P['topological_order']}
seen={'Std'}
for n in P['topological_order']:assert set(P['providers'][n]['imports'])<=seen;seen.add(n)
js(W/'input/providers.json',P)
name='P196.Direct196Overflow.BSixNineNineReturn';graph=dict(P['graph']);graph[name]=roots
hist=dict(original84=84,active_original84=84,additional_historical=44,inherited_scoped_native_providers=3,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False)
js(W/'input/dependency_graph.json',graph)
js(W/'input/source_graph_plan.json',dict(schema='p196.699.fixed131-source-graph.v1',graph=graph,provider_order=P['topological_order'],target_order=[name],standard_runtime_roots=['Std'],historical_boundaries=hist,provider_count=131,target_count=1,graph_count=132,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,reproduction349='BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL'))
for n,p in P['providers'].items():
 if n in p120['providers']:continue
 e=p.get('evidence',p.get('accepted_origin',{}).get('evidence',{}))
 if 'gate' in e:
  g=e['gate'].get('git_blob',e['gate'].get('blob'));dst=W/'input/historical_gates'/(g+'.json')
  if not dst.exists():put(dst,(T/'input/historical_gates'/(g+'.json')).read_bytes())
  assert pin(dst)==normal(e['gate'])
retained={};actions=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
for n,tag in zip(native,tags):
 q=outcomes[n];short=n.rsplit('.',1)[1];pre='input/retained_native/'+short+'/'
 attempt='context/stage/attempt/' if tag=='349' else 'stage/attempts/'+short+'/attempt01/'
 def row(role):return next(x for x in evidence if x['origin'].startswith(tag+':') and x['role']==role)
 def entry(r,dest):return dict(relative_path=pre+dest,**r['pin'])
 of=row(attempt+'outcome.json');rf=row('context/stage/accepted.json' if tag=='349' else 'stage/accepted.json');af=next(x for x in evidence if x['pin']['git_blob']==q['audit']['git_blob'])
 files=[entry(of,'outcome.json'),entry(rf,'accepted.json'),entry(af,'selected_audit.lean')]
 slots=[]
 for a in actions:
  for ext in ('json','log'):files.append(entry(row(attempt+a+'.'+ext),a+'.'+ext))
  slots.append(dict(record_path=pre+a+'.json',log_path=pre+a+'.log'))
 retained[n]=dict(files=files,outcome_path=pre+'outcome.json',registry_path=pre+'accepted.json',audit=q['audit'],actions=slots,qualification='BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL' if tag=='349' else 'ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE')
 assert q['status']=='SCOPED_RESEARCH_ACCEPTANCE' and q['all_actions']==4 and len(q['actions'])==4
 assert normal(q['source'])==normal(P['providers'][n]['source']) and normal(q['object'])==normal(P['providers'][n]['object'])
js(W/'input/retained_native_manifest.json',dict(schema='p196.699.exact-retained-native-manifest.v1',providers=retained,provider_replays=0,new_proofs=0))
def transform(s,edits):
 for a,b in edits:
  assert s.count(a)==1,a;s=s.replace(a,b,1)
 return s
common_edits=[
 ('"""Fixed1399 authority: exact122 accepted providers, including accepted69; no provider execution."""','"""Fixed699 authority: exact131 accepted providers with original qualifications; no provider execution."""'),
 ("NAMES=('P196.Direct196Overflow.BThirteenNineNineReturn',)","NAMES=('P196.Direct196Overflow.BSixNineNineReturn',)"),
 ("RETAINED=('P196.Direct196Overflow.BSixNineThirdBound',)",'RETAINED='+repr(tuple(native))),
 ("if n not in RETAINED","if n in P0['providers']"),
 ("==122 and tuple","==131 and tuple"),("'fixed1/122 scope changed'","'fixed1/131 scope changed'"),
 ("+list(RETAINED)","+list(RETAINED[:2])"),
 ("additional_historical=37,inherited_scoped_native_providers=1","additional_historical=44,inherited_scoped_native_providers=3"),
 ("len(graph)==123,'minimal122/123 graph changed'","len(graph)==132,'minimal131/132 graph changed'")]
common=transform(read(V/'controls/common.template.py'),common_edits);put(W/'controls/common.template.py',common)
runner_edits=[('Root-only1399 continuation: full1/one predicate and four gates over exact122 providers.','Root-only699 continuation: full1/one predicate and four gates over exact131 providers.'),('additional_historical_provider_count=37,retained_native_provider_count=1,active_provider_count=122+index','additional_historical_provider_count=44,retained_native_provider_count=3,active_provider_count=131+index'),('p196.thirteen-nine-nine','p196.six-nine-nine')]
runner=transform(read(V/'controls/run_thirteen_nine_nine.py'),runner_edits);put(W/'controls/run_six_nine_nine.py',runner)
for old,new in [('preflight.py','preflight.py'),('seal_controls.py','seal_controls.py')]:
 s=read(V/old).replace('122','131').replace('123','132').replace('thirteen_nine','six_nine').replace('thirteen-nine','six-nine').replace('additional_historical=37,inherited_scoped_native_providers=1','additional_historical=44,inherited_scoped_native_providers=3');put(W/new,s)
d=obj(V/'input/control_derivation.json');d['schema']='p196.699.portable-control-derivation.v1';d['common_changes'] += [dict(before=a,after=b) for a,b in common_edits];d['runner_changes'] += [dict(before=a,after=b) for a,b in runner_edits];d.update(providers=131,graph=132,new_authority_adapter='Unchanged120 authority plus seven literal historical suppliers, Agent107, original F1core/Gap and labeled349 reproduction. No provider execution.');js(W/'input/control_derivation.json',d)
s=read(T/'controls/portable_authority.py')
s=s.replace('"""Verify exact129 provider custody with original historical and scoped qualifications."""','"""Verify exact131 provider custody and preserve the labeled349 reproduction."""')
extra=[n for n in P['topological_order'] if n not in p120['providers']]
beg=s.index('EXTRA=(');end=s.index('\nACTIONS=');s=s[:beg]+'EXTRA='+repr(tuple(extra))+'\nNATIVE='+repr(tuple(native))+s[end:]
s=s.replace('p196.16138.portable129-authority.v1','p196.699.portable131-authority.v1').replace('129','131').replace('exact nine additions differ','exact eleven additions differ').replace('two accepted scoped suppliers differ','three accepted scoped suppliers differ')
s=s.replace('P["providers"][EXTRA[0]]==OLD["providers"][EXTRA[0]]','P["providers"]["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]==OLD["providers"]["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]')
s=s.replace('if n in NATIVE or n==EXTRA[0]:continue','if n in NATIVE or n=="P196.Agent107FoldedTransducer.Agent107TransducerDefs":continue')
s=s.replace('p=P["providers"][n];e=p["evidence"]','p=P["providers"][n];e=p.get("evidence",p.get("accepted_origin",{}).get("evidence"))')
marker='        acts=[x.get("original_action",x) for x in e["actions"]]\n'
add='''        if "stages" in e:
            need(e["kind"]=="ORIGINAL_RESEARCH_THREE_GATES_1210S" and e["module"]==n,"historical PZero authority differs")
            need(normal(e["source"])==normal(p["source"]) and normal(e["object"])==normal(p["object"]),"historical PZero tuple differs")
            stages=e["stages"]
            need(len(stages)==3 and all(x["exit_code"]==0 and x["wall_seconds"]==1210 for x in stages),"original PZero three passes differ")
            need(stages[0]["original_status"] in ("passed","STRICT_PASS_ONLY") and all(x["original_status"]=="passed" for x in stages[1:]),"original PZero statuses differ")
            need(e["same_object"] is True and e["full_type_gate_imputed"] is False and e["canonical_adoption_imputed"] is False,"PZero authority upgraded")
            continue
'''
assert s.count(marker)==1;s=s.replace(marker,add+marker)
marker='    need(a["accepted_proof_rebuilds"]';ix=s.index(marker)
s=s[:ix]+'''    for n,e in C["retained_acceptances"].items():
        expected="BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL" if n.endswith(".BThreeFourNineReturn") else "ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE"
        need(e["qualification"]==expected,"retained reproduction/original qualification differs")
    need(a["349_original_raw_records"]=="LOST_NOT_RECONSTRUCTED" and a["349_new_mathematical_credit"]==0,"349 history upgraded")
'''+s[ix:]
marker='    need(set(P["providers"])-set(P120["providers"])==set(EXTRA)';ix=s.index(marker)
s=s[:ix]+'''    priority=json.loads((W/"input/priority9_restoration_actual.json").read_bytes())
    additional=json.loads((W/"input/additional7_restoration_actual.json").read_bytes())
    need(priority["status"]=="RESTORED_PRIORITY9_EXACT_BYTES" and priority["restored_provider_count"]==9 and priority["resulting_provider_count"]==129,"actual priority9 restoration differs")
    need(additional["status"]=="RESTORED_ADDITIONAL7_EXACT_BYTES" and additional["restored_provider_count"]==7 and additional["resulting_provider_count"]==136,"actual additional7 restoration differs")
    need(priority["new_compilations"]==priority["new_replays"]==additional["new_compilations"]==additional["new_replays"]==0 and additional["349_reproduction_promoted_to_new_original"] is False,"restoration qualification changed")
'''+s[ix:]
put(W/'controls/portable_authority.py',s)
s=read(V/'controls/source_peer.py').replace('1399','699').replace('0c3cff5bf9ae689e5d0d4bb90ae5329e864d847e','d0a3cbc6573de825f0d2cf5dc3f527908f0eba1c').replace('c97e8ffabe6bf60c7983a28f56470fcfa77cd42f','a783147d650d7a3ac2b2a5d4cda3628e39039a09').replace('123','158').replace('24','31')
put(W/'controls/source_peer.py',s)
s=read(T/'prepare_recovery.py');prep_edits=[]
def prep(a,b):
 global s
 c=s.count(a);assert c,a;prep_edits.append(dict(before=a,after=b,occurrences=c));s=s.replace(a,b)
for a,b in [('BTwoOneNineReturn','BSixNineNineReturn'),('219','699'),('two-one-nine','six-nine-nine'),('two_one_nine','six_nine_nine'),('129','131'),('130','132')]:prep(a,b)
prep('all(p==P0["providers"][n] for n,p in P["providers"].items())','all(p==P0["providers"][n] for n,p in P["providers"].items() if n in P0["providers"])')
prep('original_status="SCOPED_RESEARCH_ACCEPTANCE",accepted_dependency_replays=0','original_status="SCOPED_RESEARCH_ACCEPTANCE",qualification=e["qualification"],accepted_dependency_replays=0')
prep('full2.audit.lean','full1.audit.lean');prep('source/P196/Direct196Overflow/BSixNineNineReturn.lean','source/BSixNineNineReturn.lean')
prep('sm["payloads"]','sm["files"]');prep('peer["payloads"]','peer["files"]')
prep('c852a7c3ee6c56a6fddd0ef7e69ce74c8debdfbf','e64b240b992b2520850a26fb4e974705ee8b13db');prep('b4f46068c4a489c6037018eb354337effd2bae27','f234211135076ec9a5757a40b1f3d110cae7254d')
prep('len(theorems)==len(defs)==2','len(theorems)==len(defs)==1');prep('full2/two-predicate','full1/one-predicate')
prep('full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2','full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1');prep('axiom_endpoint_count=4','axiom_endpoint_count=2')
prep('source_author="/root/lean_environment"','source_author="/root/issue_frontier"');prep('source_peer_authors=["/root/issue_frontier"]','source_peer_authors=["/root/lean_environment/retained169_scope_check"]')
prep('e=P["providers"][n].get("evidence",{})','p=P["providers"][n];e=p.get("evidence",p.get("accepted_origin",{}).get("evidence",{}))')
prep('e["gate"]["git_blob"]','e["gate"].get("git_blob",e["gate"].get("blob"))')
prep('p196.16138.portable131-authority.v1','p196.699.portable131-authority.v1')
prep('historical_fourth_gate_imputed=False)\nready=','historical_fourth_gate_imputed=False,**{"349_original_raw_records":"LOST_NOT_RECONSTRUCTED","349_new_mathematical_credit":0})\nready=')
prep('full_theorems=2,predicates=2,endpoints=4','full_theorems=1,predicates=1,endpoints=2')
put(W/'prepare_recovery.py',s);js(W/'input/preparer_derivation.json',dict(reference=pin(T/'prepare_recovery.py'),edits=prep_edits,exact_forward=True,native_actions=0))
pm=obj(W/'peers/699/path_map.json')
js(W/'input/peer_selection.json',dict(source_packet_git='d0a3cbc6573de825f0d2cf5dc3f527908f0eba1c',peer_map_git='a783147d650d7a3ac2b2a5d4cda3628e39039a09',map=pin(W/'peers/699/path_map.json'),source=normal(pm['source']),audit=normal(pm['audit']),native_actions=0))
js(W/'input/prior_status.json',dict(status='NEW_TARGET_UNINVOKED',source_peer='SOURCE_ONLY_158_PASS_31_ASSESSMENTS',provider_native_actions=0,reproduction349_original_raw_records='LOST_NOT_RECONSTRUCTED',retained349_evidence='ACTUAL_ROOT89_BYTE_IDENTICAL_FOUR_GATE_REPRODUCTION',F1_and_Gap='ORIGINAL_COMPLETED_FOUR_GATE_EVIDENCE'))
put(W/'README.md','''# Exact699 portable preparation

One uninvoked new module, full1 plus one predicate signature/body and two axiom endpoints. The independent source/API peer passed158 checks and31 assessments. All selected source and audit bytes are unchanged.

The exact minimal graph is131 accepted providers/132 nodes, Std only. Original120, Agent107 and seven additional historical suppliers retain their exact authority. F1core and Gap retain original four-gate evidence.349 uses its actual labeled byte-identical reproduction; prior original raw records remain lost and no new mathematical credit is assigned.

Root alone launches native. Pure preparation:
    taskset -c 6 python prepare_recovery.py
    taskset -c 6 python preflight.py
    taskset -c 6 python seal_controls.py
Use only the exact Root CPU7 command emitted by the sealer after review. Four proof-action bodies and utility remain literal;1200seconds,8GiB,one thread. No accepted provider build or replay.

The cloud-store prototype was lost before upload. This local builder reconstructs only the uninvoked controls from the retained1399/219 templates and complete published source/peer bodies. No frozen context or prior result was modified.
''')
checks=[]
def ck(ok,label):checks.append(dict(check=label,passed=bool(ok)));assert ok,label
block=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')]
ck(block(runner)==block(read(V/'controls/run_thirteen_nine_nine.py')),'four literal proof-action bodies')
forward=read(W/'reference/common.original.template.py')
for e in d['common_changes']:ck(forward.count(e['before'])==1,'unique common edit');forward=forward.replace(e['before'],e['after'],1)
ck(forward==common,'whole common exact derivation')
forward=read(W/'reference/runner.original.py')
for e in d['runner_changes']:ck(forward.count(e['before'])==1,'unique runner edit');forward=forward.replace(e['before'],e['after'],1)
ck(forward==runner,'whole runner exact derivation')
pub=obj(W/'input/source_packet/public_types.json');audit=read(W/'input/source_packet/audit/BSixNineNineReturn.full1.audit.lean')
for n,h in pub['theorems'].items():
 ck(h+' := by' in source,'whole theorem header');ck(h.replace('theorem '+n,'example',1)+' :=\n  '+n+' t n d room can head' in audit,'whole typed audit')
for n,decl in pub['predicate_bodies'].items():
 ck(decl in source,'whole predicate declaration');body=decl.split(': Prop :=\n')[1].strip();compact=lambda x:' '.join(x.split());ck(compact('('+body+') := rfl') in compact(audit),'whole predicate body audit')
import ast
for p in list((W/'controls').glob('*.py'))+[W/'prepare_recovery.py',W/'preflight.py',W/'seal_controls.py']:ast.parse(read(p));ck(True,'Python syntax '+p.name)
js(W/'construction_checks.json',dict(status='PASS_READ_ONLY_CONTROL_CONSTRUCTION',passed=len(checks),failed=0,checks=checks,native_actions=0))
files=sorted(p for p in W.rglob('*') if p.is_file() and p.name!='capsule_inputs.json')
js(W/'capsule_inputs.json',dict(schema='p196.699.portable-capsule-inputs.v1',files=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for p in files]))
print(json.dumps(dict(status='CONSTRUCTED_UNINVOKED',files=len(files)+1,checks=len(checks),providers=131,graph=132,runner=pin(W/'controls/run_six_nine_nine.py'),native_actions=0)))
