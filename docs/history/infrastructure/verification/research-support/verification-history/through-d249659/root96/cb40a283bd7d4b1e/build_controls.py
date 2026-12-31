#!/usr/bin/env python3
"""Derive one1518 scope from the exact97 template; no Lean/checker invocation."""
from pathlib import Path
import ast,copy,difflib,hashlib,json,re

W=Path(__file__).resolve().parent
T=W.parent/'root95-six-fourteen-fourteen-native-recovery-v1'
NAME='P196.Direct196Overflow.BFifteenEightFamilyReturn'
OLDNAME='P196.Direct196Overflow.BSixFourteenFourteenReturn'
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
    if isinstance(b,str):b=b.encode()
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.is_file() and not p.is_symlink() and p.read_bytes()==b,'existing input differs: '+str(p))
    else:p.write_bytes(b)
def js(p,o):put(p,json.dumps(o,indent=2)+'\n')
def one(s,a,b):
    need(s.count(a)==1,'nonunique exact edit: '+a[:120])
    return s.replace(a,b,1)
def many(s,a,b,count):
    need(s.count(a)==count,'unexpected edit count for '+a+': '+str(s.count(a)))
    return s.replace(a,b)
def derive(s,edits):
    for e in edits:s=one(s,e['before'],e['after'])
    return s
def delta(a,b):return dict(before=a,after=b)
need(not (W/'stage').exists() and not (W/'controls/manifest.json').exists(),'new context already prepared or sealed')
sm=json.loads((W/'input/source_packet/path_map.json').read_bytes())
pm=json.loads((W/'peers/1518/path_map.json').read_bytes())
report=json.loads((W/'peers/1518/review.json').read_bytes())
need(dig((W/'input/source_packet/path_map.json').read_bytes())['git_blob']=='ffcb10177a9cd2335b4631a767b4359ad70f7a26','author map changed')
need(dig((W/'peers/1518/path_map.json').read_bytes())['git_blob']=='585c34ac4a7bb2a9f1b5271e347e8b1568b6a2ed','peer map changed')
need(report['checks']==dict(passed=399,failed=0) and len(report['mathematical_assessments'])==30 and report['unresolved_findings']==[],'existing peer completion differs')
for e in sm['payloads']:need(dig((W/'input/source_packet'/e['path']).read_bytes())==norm(e),'author payload differs')
for e in pm['payloads']:need(dig((W/'peers/1518'/e['name']).read_bytes())==norm(e),'peer payload differs')
need(len(sm['payloads'])==38 and len(pm['payloads'])==9,'packet count changed')

copies=['input/providers.json','input/base140.json','input/portable136.json','input/original84.json',
 'input/provider_restoration_result.json','input/priority9_restoration_actual.json',
 'input/runtime_recovery_report.json','input/runtime_manifest.json',
 'reference/common.original.template.py','reference/runner.original.py','reference/baseline_authority.original.py',
 'controls/reference_gate_utility.py','controls/subset_authority.py']
for n in copies:put(W/n,(T/n).read_bytes())
P=json.loads((W/'input/providers.json').read_bytes());authorplan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
need(authorplan['providers']==P['providers'] and len(P['providers'])==97,'exact97 author/provider tuple difference')
need(set(authorplan['topological_order'])==set(P['topological_order']),'provider ordering sets differ')
need(authorplan['provider_count']==97 and authorplan['graph_count']==98 and authorplan['external_roots']==['Std'],'author graph accounting differs')
source=(W/'input/source_packet'/sm['source']['path']).read_text()
imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',source,re.M)
need(imports==authorplan['roots']==['P196.Actual196FourteenSourceNineReturnSlice03','P196.Agent107FoldedTransducer.Agent107TransducerDefs'],'exact direct imports differ')
graph={n:p['imports'] for n,p in P['providers'].items()};graph[NAME]=imports
seen=set()
def visit(n):
    if n=='Std' or n in seen:return
    need(n in graph,'unresolved source import '+n);seen.add(n)
    for d in graph[n]:visit(d)
visit(NAME);need(seen==set(graph) and len(graph)==98,'nonminimal source graph')
js(W/'input/dependency_graph.json',graph)
gp=json.loads((T/'input/source_graph_plan.json').read_bytes())
gp.update(schema='p196.fifteen-eight-family.exact97-graph.v1',target_order=[NAME],graph=graph,
 source_peer='/root/lean_environment/retained169_scope_check',
 source_packet_map=dig((W/'input/source_packet/path_map.json').read_bytes()),
 source_peer_report=dig((W/'peers/1518/review.json').read_bytes()),
 original_dependency_plan=dig((W/'input/source_packet/dependency_plan.json').read_bytes()))
js(W/'input/source_graph_plan.json',gp)
selection=dict(schema='p196.1518.existing-peer-binding.v1',status='BINDING_COMPLETED_EXISTING_INDEPENDENT_PEER',
 author='/root/issue_frontier',reviewer='/root/lean_environment/retained169_scope_check',binding_author='/root/lean_environment',
 author_map=rec(W/'input/source_packet/path_map.json'),map=rec(W/'peers/1518/path_map.json'),
 report=rec(W/'peers/1518/review.json'),checker=rec(W/'peers/1518/review.mjs'),
 source=norm(sm['source']),audit=norm(sm['audit']),completed_checks=dict(passed=399,failed=0),mathematical_assessments=30,
 mathematical_review_rerun=False,native_actions=0,qualification='Original author-packet pending remarks remain literal. This binding adds the completed independent child review; native acceptance is not inferred.')
js(W/'input/peer_selection.json',selection)

common0=(T/'controls/common.template.py').read_text()
common_edits=[
 delta('"""Fixed61414 authority: exact97 accepted providers; no accepted proof execution."""','"""Fixed1518 authority: exact97 accepted providers; no accepted proof execution."""'),
 delta("NAMES=('"+OLDNAME+"',)","NAMES=('"+NAME+"',)"),
 delta("(2,2,2,4),'full2/two-predicate accounting changed'","(4,2,2,6),'full4/two-predicate accounting changed'"),
 delta("C['control_author']=='/root/lean_environment/retained169_scope_check' and C['source_author']=='/root/issue_frontier' and C['source_peer_authors']==['/root']","C['control_author']=='/root/lean_environment' and C['source_author']=='/root/issue_frontier' and C['source_peer_authors']==['/root/lean_environment/retained169_scope_check']"),
 delta('full,nd=((2,2),)[index]','full,nd=((4,2),)[index]'),
 delta("'full2/two-predicate audit form changed'","'full4/two-predicate audit form changed'")]
common=derive(common0,common_edits);put(W/'controls/common.template.py',common)
runner0=(T/'controls/run_six_fourteen_fourteen.py').read_text()
runner_edits=[
 delta('"""Root-only61414 continuation: unchanged full2/two predicates and four gates over exact97 providers."""','"""Root-only1518 continuation: unchanged full4/two predicates and four gates over exact97 providers."""'),
 delta("schema='p196.six-fourteen-fourteen-portable-native.v1'","schema='p196.fifteen-eight-family-portable-native.v1'"),
 delta('targets=completed,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,successful_proof_actions=4','targets=completed,full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,successful_proof_actions=4')]
runner=derive(runner0,runner_edits);put(W/'controls/run_fifteen_eight_family.py',runner)
block=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(block(runner)==block(runner0) and dig(block(runner))['sha256']=='3508e51453611ea336e8895c48b7e5e51f28bb26488411caf0eb9e4f8296b07d','four-gate block changed')
d=json.loads((T/'input/control_derivation.json').read_bytes())
d['common_changes']+=common_edits;d['runner_changes']+=runner_edits
d.update(schema='p196.1518.explicit-controller-derivation.v1',status='SOURCE_DERIVATION_LOCAL_PREFLIGHT_PENDING',
 parent61414_manifest=dig((T/'controls/manifest.json').read_bytes()),parent61414_common=dig((T/'controls/common.template.py').read_bytes()),parent61414_runner=dig((T/'controls/run_six_fourteen_fourteen.py').read_bytes()),
 new_helper_author='/root/lean_environment',source_peer='/root/lean_environment/retained169_scope_check',
 historical_scope_change='Same exact97 selection as61414; original84 plus10 canonical and3 historical three-gate records. No additional provider or proof execution.',
 newly_authored_helpers=['build_controls.py','controls/source_peer.py'],
 adapted_preparation_helpers=['prepare_recovery.py','preflight.py','seal_controls.py'],
 inherited_authority_helper='controls/subset_authority.py retained literally; its61414 schema identifies the unchanged exact97 provider authority.',python_execution_claim=False)
js(W/'input/control_derivation.json',d)

prep=(T/'prepare_recovery.py').read_text()
prep=one(prep,'Prepare the reviewed61414 singleton','Prepare the reviewed1518 singleton')
prep=one(prep,str(T),str(W))
prep=prep.replace('BSixFourteenFourteenReturn','BFifteenEightFamilyReturn')
prep=prep.replace('run_six_fourteen_fourteen.py','run_fifteen_eight_family.py')
prep=prep.replace('BFifteenEightFamilyReturn.full2.audit.lean','BFifteenEightFamilyReturn.full4.audit.lean')
prep=one(prep,'40a45f606e99cf74f786ae38a35282220289af4e','250b3e57bc7818ee9cf608e6399bf05398754574')
prep=one(prep,'831c324434d0dda929f3caf970a159de1a57e782','fbf1bfabb0a7d2e0379c68adf437ac180017c51a')
prep=one(prep,'p196.61414.scope-copy.v1','p196.1518.scope-copy.v1')
prep=one(prep,'p196.six-fourteen-fourteen-portable-contract.v1','p196.fifteen-eight-family-portable-contract.v1')
prep=one(prep,'len(theorems)==len(defs)==2','len(theorems)==4 and len(defs)==2')
prep=one(prep,'reviewed full2/two-predicate inventory differs','reviewed full4/two-predicate inventory differs')
prep=many(prep,'full_theorem_assertions=2','full_theorem_assertions=4',2)
prep=one(prep,'axiom_endpoint_count=4','axiom_endpoint_count=6')
prep=one(prep,'control_author="/root/lean_environment/retained169_scope_check",source_author="/root/issue_frontier",source_peer_authors=["/root"]','control_author="/root/lean_environment",source_author="/root/issue_frontier",source_peer_authors=["/root/lean_environment/retained169_scope_check"]')
prep=one(prep,'source_peers=[rec(W/"peers/61414/review.json")],','source_peers=[rec(W/"peers/1518/path_map.json")],')
prep=one(prep,'source_peer_payloads=[rec(W/"peers/61414/review.py")],','source_peer_payloads=[rec(W/"peers/1518"/e["name"]) for e in json.loads((W/"peers/1518/path_map.json").read_bytes())["payloads"]],')
prep=one(prep,'independent_peer=rec(W/"peers/61414/review.json")','independent_peer=rec(W/"peers/1518/path_map.json")')
prep=one(prep,'new_158_family="DISTINCT_NOT_SELECTED"','copied_61414_helper="LITERAL_ZERO_CREDIT_SOURCE_DONOR_NOT_A_RUNTIME_IMPORT"')
prep=one(prep,'full_theorems=2,predicates=2,endpoints=4','full_theorems=4,predicates=2,endpoints=6')
need(prep.count('p196.61414.exact97-restored-authority.v1')==1,'inherited97 authority schema changed')
put(W/'prepare_recovery.py',prep)

pre=(T/'preflight.py').read_text().replace('six_fourteen_preflight_common','fifteen_eight_preflight_common').replace('run_six_fourteen_fourteen.py','run_fifteen_eight_family.py').replace('p196.six-fourteen-fourteen-preflight.v1','p196.fifteen-eight-family-preflight.v1')
pre=one(pre,'full_theorems=2,definition_signatures=2','full_theorems=4,definition_signatures=2')
pre=one(pre,'axiom_endpoints=4,new_planned_actions=4','axiom_endpoints=6,new_planned_actions=4')
old='    t=order["ordered_targets"][0]\n    check(len(order["ordered_targets"])==1 and t["module"]==c.NAMES[0] and t["axiom_endpoints"]==c.C["targets"][0]["endpoints"],"original singleton native-order endpoints exact")'
new='''    t=c.C["targets"][0];ns="Direct196Overflow.BFifteenEightFamilyReturn."
    check(order["target_order"]==list(c.NAMES) and order["native_owner"]=="Root","original singleton native order exact")
    check([ns+n for n in order["public_theorems"]]==t["theorem_endpoints"] and [ns+n for n in order["predicate_definitions"]]==t["definition_endpoints"],"author theorem/predicate classifications exact")
    check((order["full_statement_assertions"],order["definition_signatures"],order["definition_body_equalities"],order["axiom_print_endpoints"])==(4,2,2,6),"author full4/two-body/six-print accounting exact")'''
pre=one(pre,old,new)
pre=one(pre,'and "P196.Direct196Overflow.BSixteenThirteenTripleReturn" not in c.P["providers"]','and all(n not in c.P["providers"] for n in ("P196.Direct196Overflow.BSixteenThirteenTripleReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn"))')
put(W/'preflight.py',pre)
seal=(T/'seal_controls.py').read_text().replace('six-fourteen-fourteen','fifteen-eight-family').replace('run_six_fourteen_fourteen.py','run_fifteen_eight_family.py')
seal=one(seal,'full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4','full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6')
put(W/'seal_controls.py',seal)

diff=''.join(difflib.unified_diff(common0.splitlines(True),common.splitlines(True),fromfile='accepted61414/common.template.py',tofile='1518/common.template.py'))
diff+=''.join(difflib.unified_diff(runner0.splitlines(True),runner.splitlines(True),fromfile='accepted61414/runner.py',tofile='1518/runner.py'))
put(W/'input/controller_adaptation.diff',diff)
js(W/'input/scope_selection.json',dict(schema='p196.1518.scope-selection.v1',status='SOURCE_REVIEW_COMPLETE_NATIVE_PENDING',
 author_map=rec(W/'input/source_packet/path_map.json'),source=norm(sm['source']),audit=norm(sm['audit']),
 existing_peer=rec(W/'peers/1518/path_map.json'),full_theorems=4,predicate_signatures=2,predicate_body_equalities=2,axiom_endpoints=6,
 providers=97,nodes=98,extra_provider_count=0,parent_provider_selection=dig((T/'input/providers.json').read_bytes()),
 source_and_audit_changed=False,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,new_mathematical_review=False,native_actions=0))
put(W/'README.md','''# BFifteenEightFamilyReturn exact97 native preparation

One new module, four complete theorem assertions, two predicate signatures and complete body equalities, six axiom endpoints. Source `250b3e57bc7818ee9cf608e6399bf05398754574` and audit `fbf1bfabb0a7d2e0379c68adf437ac180017c51a` remain literal. The completed independent review `585c34ac4a7bb2a9f1b5271e347e8b1568b6a2ed` records399 passed checks, zero failures and30 mathematical assessments. The original38 author payloads and all9 peer payloads are retained unchanged; original author pending remarks remain historical provenance.

The minimal source graph contains97 accepted providers and98 P196 nodes, plus Std. Its exact provider selection is identical to the61414 control context:84 baseline,10 historical canonical and3 historical research three-gate records. Their original wall/CPU, gate counts and mathematical qualifications remain intact. No fourth historical gate or canonical adoption is inferred. The copied1613 and61414 utilities earn zero new mathematical credit and neither donor module is a runtime import.

Pure preparation copies the already restored97 source/object pairs from the owned120 and extra-provider stores, verifies complete byte count/SHA256/Git identities before and after copying, and binds the existing official runtime restoration. It performs no supplier compilation, checker replay or runtime rebuild. The selected source and audit are not edited.

The controller derives directly from61414. The complete four-action/acceptance block, gate utility and exact97 authority helper remain literal; explicit metadata edits and complete forward/inverse records are saved. The inherited helper's61414 schema describes the same provider authority, not a1518 target acceptance. New source-peer binding checks the existing completed review without rerunning its mathematical assessments.

The fixed native policy remains1200 seconds per action,8GiB address space,one thread,one private LEAN_PATH,strict warnings,standard axioms and the shared native lock. Only Root launches the four new gates onCPU7. Pure preparation/preflight/sealing run sequentially onCPU6. No native action is performed by these preparation scripts. The sealer prints the exact Root-only command after local readiness passes. P196 remains UNDECIDED.
''')
for p in list((W/'controls').glob('*.py'))+[W/n for n in ('build_controls.py','prepare_recovery.py','preflight.py','seal_controls.py')]:ast.parse(p.read_text())
need((W/'controls/subset_authority.py').read_bytes()==(T/'controls/subset_authority.py').read_bytes(),'inherited authority helper changed')
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p!=W/'capsule_inputs.json')
js(W/'capsule_inputs.json',dict(schema='p196.1518.preparation-inputs.v1',status='COMPLETE_PREPARATION_INPUTS_NO_NATIVE',files=[rec(p) for p in files],native_actions=0,accepted_rebuilds=0,accepted_replays=0))
print(json.dumps(dict(status='PREPARATION_INPUTS_READY',files=len(files),source=norm(sm['source']),audit=norm(sm['audit']),providers=97,nodes=98,full_theorems=4,predicates=2,axiom_endpoints=6),indent=2))
