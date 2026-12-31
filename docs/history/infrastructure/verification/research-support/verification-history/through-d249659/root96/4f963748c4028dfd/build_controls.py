#!/usr/bin/env python3
"""Prepare only the interrupted thin349 target from exact accepted124 objects."""
from pathlib import Path
import ast,hashlib,json,re
W=Path(__file__).resolve().parent;B=W.parent;T=B/'root95-six-nine-nine-native-recovery-v1'
E=Path('/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc')
NAME='P196.Direct196Overflow.BThreeFourNineTwoOlder'
NATIVE=('P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn')
def obj(p):return json.loads(Path(p).read_bytes())
def read(p):return Path(p).read_text()
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def pin(p):return dig(Path(p).read_bytes())
def put(p,b):
 p=Path(p);b=b.encode() if isinstance(b,str) else b;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def js(p,d):put(p,json.dumps(d,indent=2)+'\n')
def transform(s,edits):
 for a,b in edits:
  assert s.count(a)==1,a;s=s.replace(a,b,1)
 return s
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists()
for prefix,key,field in [('input/source_packets/original','files','path'),('input/source_packets/namespace_v2','files','path'),('peers/source','payloads','name')]:
 m=obj(W/prefix/'path_map.json')
 for e in m[key]:assert pin(W/prefix/e[field])==normal(e)
for n in ('input/base140.json','input/baseline120.json','input/original84.json','input/extra9_restoration_index.json','input/priority9_restoration_actual.json','input/additional7_restoration_actual.json','reference/common.original.template.py','reference/runner.original.py','reference/baseline_authority.original.py','controls/reference_gate_utility.py','controls/baseline120_authority.py'):
 put(W/n,(T/n).read_bytes())
P=obj(W/'input/providers.json');P0=obj(W/'input/base140.json');P120=obj(W/'input/baseline120.json');OLD=obj(W/'input/original84.json')
assert len(P['providers'])==124 and set(P120['providers'])-set(P['providers'])=={'P196.Actual196TwoFourteenOuterBoundary'}
assert all(P['providers'][n]==p for n,p in P0['providers'].items() if n in P['providers'])
assert all(P['providers'][n]==p for n,p in OLD['providers'].items())
assert P['topological_order']==[n for n in P0['topological_order'] if n in P['providers']]+list(NATIVE[1:])
src=read(W/'sources/P196/Direct196Overflow/BThreeFourNineTwoOlder.lean');imports=re.findall(r'^import (.+)$',src,re.M)
graph={n:P['providers'][n]['imports'] for n in P['topological_order']};graph[NAME]=imports;needed=set()
def visit(n):
 if n=='Std' or n in needed:return
 needed.add(n)
 for d in graph[n]:visit(d)
visit(NAME);assert needed==set(graph) and len(graph)==125
hist=dict(original84=84,active_original84=84,additional_historical=38,inherited_scoped_native_providers=2,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False)
js(W/'input/dependency_graph.json',graph)
js(W/'input/source_graph_plan.json',dict(schema='p196.349thin.fixed124-source-graph.v1',graph=graph,provider_order=P['topological_order'],target_order=[NAME],standard_runtime_roots=['Std'],historical_boundaries=hist,provider_count=124,target_count=1,graph_count=125,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,omitted_baseline_provider='P196.Actual196TwoFourteenOuterBoundary'))
for n,p in P['providers'].items():
 if n in P120['providers']:continue
 e=p.get('evidence',p.get('accepted_origin',{}).get('evidence',{}))
 if 'gate' in e:
  g=e['gate'].get('git_blob',e['gate'].get('blob'));put(W/'input/historical_gates'/(g+'.json'),(T/'input/historical_gates'/(g+'.json')).read_bytes());assert pin(W/'input/historical_gates'/(g+'.json'))==normal(e['gate'])
actual=obj(E/'additional7_restoration_report.json');evidence=actual['native_evidence'];retained={}
for n,tag in zip(NATIVE,('349','1018')):
 short=n.rsplit('.',1)[1];attempt='context/stage/attempt/' if tag=='349' else 'stage/attempts/'+short+'/attempt01/';pre='input/retained_native/'+short+'/'
 def row(role):return next(x for x in evidence if x['origin'].startswith(tag+':') and x['role']==role)
 def entry(r,dest):return dict(relative_path=pre+dest,**r['pin'])
 of=row(attempt+'outcome.json');rf=row('context/stage/accepted.json' if tag=='349' else 'stage/accepted.json');q=obj(of['path']);af=next(x for x in evidence if x['pin']['git_blob']==q['audit']['git_blob'])
 files=[entry(of,'outcome.json'),entry(rf,'accepted.json'),entry(af,'selected_audit.lean')];slots=[]
 for a in ('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'):
  for ext in ('json','log'):files.append(entry(row(attempt+a+'.'+ext),a+'.'+ext))
  slots.append(dict(record_path=pre+a+'.json',log_path=pre+a+'.log'))
 assert q['status']=='SCOPED_RESEARCH_ACCEPTANCE' and q['all_actions']==4 and normal(q['source'])==normal(P['providers'][n]['source']) and normal(q['object'])==normal(P['providers'][n]['object'])
 retained[n]=dict(files=files,outcome_path=pre+'outcome.json',registry_path=pre+'accepted.json',audit=q['audit'],actions=slots,qualification='BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL' if tag=='349' else 'ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE')
js(W/'input/retained_native_manifest.json',dict(schema='p196.349thin.exact-retained-native-manifest.v1',providers=retained,provider_replays=0,new_proofs=0))
common_edits=[
 ('"""Fixed699 authority: exact131 accepted providers with original qualifications; no provider execution."""','"""Fixed thin349 authority: exact124 accepted providers; original authority retained."""'),
 ("NAMES=('P196.Direct196Overflow.BSixNineNineReturn',)",'NAMES='+repr((NAME,))),
 ("RETAINED=('P196.Direct196Overflow.BFifteenThreeFivePlusReturn', 'P196.Direct196Overflow.BFifteenTwelveThirdGap', 'P196.Direct196Overflow.BThreeFourNineReturn')",'RETAINED='+repr(NATIVE)),
 ("==131 and tuple","==124 and tuple"),("'fixed1/131 scope changed'","'fixed1/124 scope changed'"),
 ("==(1,1,1,2),'full1/one-predicate accounting changed'","==(2,1,1,3),'full2/one-predicate accounting changed'"),
 ('+list(RETAINED[:2])','+list(RETAINED[1:])'),
 ('additional_historical=44,inherited_scoped_native_providers=3','additional_historical=38,inherited_scoped_native_providers=2'),
 ("need(inline==eps==theorem+defs==t['endpoints']==t['source_endpoints'],'complete endpoint order changed')","need(inline==theorem+defs==t['source_endpoints'] and eps==defs+theorem==t['endpoints'],'literal separate source/audit endpoint order changed')"),
 ('full,nd=((1,1),)[index]','full,nd=((2,1),)[index]'),
 ("'full1/one-predicate audit form changed'","'full2/one-predicate audit form changed'"),
 ("len(graph)==132,'minimal131/132 graph changed'","len(graph)==125,'minimal124/125 graph changed'")]
common=transform(read(T/'controls/common.template.py'),common_edits);put(W/'controls/common.template.py',common)
runner_edits=[
 ('Root-only699 continuation: full1/one predicate and four gates over exact131 providers.','Root-only thin349 continuation: full2/one predicate and four gates over exact124 providers.'),
 ('additional_historical_provider_count=44,retained_native_provider_count=3,active_provider_count=131+index','additional_historical_provider_count=38,retained_native_provider_count=2,active_provider_count=124+index'),
 ('p196.six-nine-nine','p196.three-four-nine-two-older'),
 ('full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2,successful_proof_actions=4','full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4')]
runner=transform(read(T/'controls/run_six_nine_nine.py'),runner_edits);put(W/'controls/run_three_four_nine_two_older.py',runner)
d=obj(T/'input/control_derivation.json');d['schema']='p196.349thin.portable-control-derivation.v1';d['common_changes'] += [dict(before=a,after=b) for a,b in common_edits];d['runner_changes'] += [dict(before=a,after=b) for a,b in runner_edits];d.update(providers=124,graph=125,new_authority_adapter='Exact119 subset of restored120 plus Agent107, two historical PZero suppliers, labeled349 reproduction and accepted1018 core. No accepted native action.');js(W/'input/control_derivation.json',d)
for n in ('preflight.py','seal_controls.py'):
 s=read(T/n).replace('six_nine_nine','three_four_nine_two_older').replace('six-nine-nine','three-four-nine-two-older').replace('exact131','exact124')
 s=re.sub(r'\b131\b','124',s);s=re.sub(r'\b132\b','125',s)
 s=s.replace('additional_historical=44,inherited_scoped_native_providers=3','additional_historical=38,inherited_scoped_native_providers=2')
 s=s.replace('full_theorems=1,definition_signatures=1','full_theorems=2,definition_signatures=1').replace('full_theorem_assertions=1,definition_signatures=1','full_theorem_assertions=2,definition_signatures=1').replace('axiom_endpoints=2','axiom_endpoints=3').replace('axiom_endpoint_count=2','axiom_endpoint_count=3')
 put(W/n,s)
s=read(T/'controls/portable_authority.py');authority_edits=[]
def ae(a,b):
 global s
 assert s.count(a)==1,a;authority_edits.append(dict(before=a,after=b));s=s.replace(a,b,1)
extra=tuple(n for n in P['topological_order'] if n not in P120['providers'])
ae(s[s.index('EXTRA='):s.index('\nACTIONS=')],'EXTRA='+repr(extra)+'\nNATIVE='+repr(NATIVE))
ae('"""Verify exact131 provider custody and preserve the labeled349 reproduction."""','"""Verify exact124 source/object custody; preserve original and reproduction qualifications."""')
ae('p196.699.portable131-authority.v1','p196.349thin.portable124-authority.v1')
ae('"portable131 schema differs"','"portable124 schema differs"')
ae('len(P["providers"])==131,"exact eleven additions differ"','len(P["providers"])==124,"exact five additions differ"')
ae('need(all(P["providers"][n]==p for n,p in P120["providers"].items()),"baseline120 tuples changed")','need(set(P120["providers"])-set(P["providers"])=={"P196.Actual196TwoFourteenOuterBoundary"},"exact119 baseline subset differs")\n    need(all(P["providers"][n]==p for n,p in P120["providers"].items() if n in P["providers"]),"selected baseline tuples changed")')
ae('copy["provider_count"]==131','copy["provider_count"]==124');ae('len(rows)==131','len(rows)==124');ae('"three accepted scoped suppliers differ"','"two accepted scoped suppliers differ"')
put(W/'controls/portable_authority.py',s)
js(W/'input/authority_derivation.json',dict(reference=pin(T/'controls/portable_authority.py'),edits=authority_edits,baseline_authority_unchanged=True,unused_boundary_imported=False,accepted_replays=0))
s=read(T/'prepare_recovery.py');ed=[]
def pe(a,b):
 global s
 c=s.count(a);assert c,a;ed.append(dict(before=a,after=b,occurrences=c));s=s.replace(a,b)
for a,b in [('BSixNineNineReturn','BThreeFourNineTwoOlder'),('six_nine_nine','three_four_nine_two_older'),('six-nine-nine','three-four-nine-two-older'),('fixed699','fixed349thin'),('p196.699','p196.349thin'),('peers/699','peers/source'),('portable131','portable124')]:pe(a,b)
pe('==131','==124');pe('provider_count=131','provider_count=124');pe('providers=131','providers=124');pe('graph_count=132','graph_count=125');pe('graph=132','graph=125');pe('fixed131','fixed124')
pe('full1.audit.lean','full2.audit.lean')
pe('input/source_packet/','input/source_packets/original/');pe('W/"input/source_packet"','W/"input/source_packets/original"')
pe('e64b240b992b2520850a26fb4e974705ee8b13db','1093f50d644a9f346c70211f46e28926fd174cb5');pe('f234211135076ec9a5757a40b1f3d110cae7254d','e08e4adff81519eeb421f46174a33ea74a4a32b2')
pe('endpoints==inline==theorems+defs and len(theorems)==len(defs)==1','inline==theorems+defs and endpoints==defs+theorems and len(theorems)==2 and len(defs)==1');pe('full1/one-predicate','full2/one-predicate')
pe('full_theorem_assertions=1,definition_signatures=1','full_theorem_assertions=2,definition_signatures=1');pe('axiom_endpoint_count=2','axiom_endpoint_count=3')
pe('source_packet_maps=[rec(W/"input/source_packets/original/path_map.json")],','source_packet_maps=[rec(W/"input/source_packets/original/path_map.json"),rec(W/"input/source_packets/namespace_v2/path_map.json")],')
pe('source_packet_payloads=[rec(W/"input/source_packets/original"/e["path"]) for e in sm["files"]],','source_packet_payloads=[rec(W/"input/source_packets/original"/e["path"]) for e in sm["files"]]+[rec(W/"input/source_packets/namespace_v2"/e["path"]) for e in json.loads((W/"input/source_packets/namespace_v2/path_map.json").read_bytes())["files"]],')
pe('source_peer_payloads=[rec(W/"peers/source"/e["path"]) for e in peer["files"]]','source_peer_payloads=[rec(W/"peers/source"/e["name"]) for e in peer["payloads"]]')
pe('full_theorems=1,predicates=1,endpoints=2','full_theorems=2,predicates=1,endpoints=3')
put(W/'prepare_recovery.py',s);js(W/'input/preparer_derivation.json',dict(reference=pin(T/'prepare_recovery.py'),edits=ed,exact_forward=True,native_actions=0))
js(W/'input/peer_selection.json',dict(source_packet_git='514ffb7e7f1c0781a7fbe49494e24cfb785bc154',namespace_packet_git='42fd65aa3a402a1d0333b49e0ec27ea3d66ace01',peer_map_git='3ce55e04f3fab81101aae7ddcd9456cc446a757e',map=pin(W/'peers/source/path_map.json'),native_actions=0))
js(W/'input/prior_status.json',dict(status='NEW_EQUIVALENT_SCOPE_UNINVOKED_PRIOR_TERMINAL_UNKNOWN',original_context='root92-ten-eighteen-zero-nine-native-v1',original_source='1093f50d644a9f346c70211f46e28926fd174cb5',original_audit='e08e4adff81519eeb421f46174a33ea74a4a32b2',old_observed_strict_exit=0,old_observed_replay_exit=0,old_terminal_audits='UNRECOVERED_UNKNOWN',old_module_acceptance=False,retained_core='ORIGINAL_COMPLETED_FOUR_GATE_ACCEPTANCE',retained349='LABELED_BYTE_IDENTICAL_FOUR_GATE_REPRODUCTION',new_actions_planned=4,accepted_dependency_actions=0))
put(W/'README.md','''# Portable thin349 continuation

One unchanged target, full2 plus one complete predicate signature/body and three axiom endpoints. The existing independent134/0+24 whole review is retained, including its resolved core namespace finding. The selected accepted core is exact2ef975fe; thin source1093f50d and audite08e4adf remain literal.

The minimal source graph contains124 accepted providers and125 total nodes. It selects119 of the restored120 baseline providers, excluding only unused OuterBoundary, then Agent107, two historical PZero providers, the labeled349 reproduction and original accepted1018 core. Original historical three-gate/1210s qualifications remain unchanged. No accepted source is compiled or replayed.

The old thin execution had observed compile/replay successes but no recovered final audit or terminal outcome. No old thin acceptance is inferred; this fresh context plans four original actions for the unchanged target. Root is the sole launcher. Source axiom-print order and audit order are separately pinned because the original audit prints its predicate first.

Pure preparation uses CPU6: prepare_recovery.py, preflight.py, then seal_controls.py. Root reviews the exact frozen manifest and launches its emitted CPU7 command. Limits and all four action bodies remain literal.
''')
block=lambda z:z[z.index('    try:\n     text=action'):z.index('    except BaseException')]
assert block(runner)==block(read(T/'controls/run_six_nine_nine.py'))
forward=read(W/'reference/common.original.template.py')
for e in d['common_changes']:assert forward.count(e['before'])==1;forward=forward.replace(e['before'],e['after'],1)
assert forward==common
forward=read(W/'reference/runner.original.py')
for e in d['runner_changes']:assert forward.count(e['before'])==1;forward=forward.replace(e['before'],e['after'],1)
assert forward==runner
for p in list((W/'controls').glob('*.py'))+[W/'prepare_recovery.py',W/'preflight.py',W/'seal_controls.py']:ast.parse(read(p))
files=sorted(p for p in W.rglob('*') if p.is_file() and p.name!='capsule_inputs.json' and '__pycache__' not in p.parts)
js(W/'capsule_inputs.json',dict(schema='p196.349thin.portable-capsule-inputs.v1',files=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for p in files]))
print(json.dumps(dict(status='CONSTRUCTED_UNINVOKED',files=len(files)+1,providers=124,graph=125,runner=pin(W/'controls/run_three_four_nine_two_older.py'),four_actions_literal=True,native_actions=0)))
