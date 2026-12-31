#!/usr/bin/env python3
"""Root host relay: copy exact existing inputs into one fresh stage. No native or network actions."""
from pathlib import Path
import ast,json,re,sys
sys.dont_write_bytecode=True
from portable_common import capsule,copy_exact,dig,exact,gate_body,graph,imports,norm,pin,put_json
W=Path(__file__).resolve().parent;R=W/'stage'
assert len(sys.argv)==2,'Usage: prepare.py REVIEWED_CAPSULE_SHA256'
M,C=capsule(W,sys.argv[1])
assert not (W/'manifest.json').exists() and not (R/'attempts').exists() and not (R/'accepted.json').exists()
plan_path=W/'input/dependency_plan.json';exact(plan_path,C['source_plan'])
plan=json.loads(plan_path.read_bytes())
exact(W/'input/BSixNineEdgeReturn.lean',C['source'])
exact(W/'input/BSixNineEdgeReturn.full3.audit.lean',C['audit'])
assert norm(plan['source'])==norm(C['source']) and norm(plan['audit'])==norm(C['audit'])
graph(plan,imports(W/'input/BSixNineEdgeReturn.lean'))
old=json.loads((W/'input/original_dependency_plan.json').read_bytes())
assert old['providers']==plan['providers'] and old['topological_order']==plan['topological_order']
assert old['imports']==plan['imports'] and old['qualification']==plan['qualification']
assert plan['selection']['removed_helper_proof_copies']==9 and plan['selection']['new_helpers_proved']==0
candidate_locations=json.loads((W/'input/provider_location_candidates.json').read_bytes())
assert set(candidate_locations)==set(plan['providers'])
override_path=W/'host_locations.json'
overrides={}
if override_path.exists():
 assert not override_path.is_symlink()
 overrides=json.loads(override_path.read_bytes())
 assert set(overrides)<=set(plan['providers'])
 for n,row in overrides.items():
  assert isinstance(row,dict) and set(row)<={'source','object'}
  assert all(isinstance(v,str) and Path(v).is_absolute() for v in row.values())
chosen=[];missing=[];mismatches=[]
for n in plan['topological_order']:
 row=plan['providers'][n]
 for kind in ('source','object'):
  paths=([overrides[n][kind]] if n in overrides and kind in overrides[n] else [])+candidate_locations[n][kind]
  found=None
  for name in dict.fromkeys(paths):
   p=Path(name)
   if not p.is_file() or p.is_symlink():continue
   observed=pin(p)
   if norm(observed)==norm(row[kind]):found=observed;break
   mismatches.append(dict(module=n,kind=kind,path=name,observed=observed,expected=norm(row[kind])))
  if found is None:missing.append(dict(module=n,kind=kind,expected=norm(row[kind]),catalogued_paths=paths))
  else:chosen.append(dict(module=n,kind=kind,original_provider=row,selected=found))
if missing:
 failure=dict(status='BLOCKED_MISSING_EXACT_EXISTING_INPUTS',missing=missing,mismatches=mismatches,
  no_provider_restoration=True,native_actions=0,accepted_rebuilds=0,accepted_replays=0)
 put_json(W/'preparation.blocked.json',failure)
 raise SystemExit('Missing exact existing source/object inputs; preserved preparation.blocked.json. No restoration or native was attempted.')
for key in ('compiler','checker'):exact(C[key]['path'],C[key])
exact(W/'input/runtime_report.json',C['runtime_report'])
exact(W/'input/runtime_manifest.json',C['runtime_manifest'])
runtime=json.loads((W/'input/runtime_report.json').read_bytes())
assert runtime['status']=='PASS' and len(runtime['checks'])==4617 and all(x['passed'] for x in runtime['checks']) and not runtime['failed']
assert runtime['compiler_sha256']==C['compiler']['sha256'] and runtime['checker_sha256']==C['checker']['sha256']
exact(W/'reference_gate_utility.py',C['utility'])
assert C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
assert gate_body((W/'run.py').read_text())==gate_body((W/'reference/accepted_run.py').read_text())
for path in (W/'prepare.py',W/'seal.py',W/'run.py',W/'portable_common.py'):ast.parse(path.read_text())
# Preserve historical authority without re-running it. Bind saved accepted receipts only.
tight=json.loads((W/'input/accepted_tightening_outcome.json').read_bytes())
assert tight['module']=='P196.Direct196Overflow.BSevenElevenTightening' and tight['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert tight['all_actions']==4 and len(tight['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in tight['actions'])
for kind in ('source','object'):assert norm(tight[kind])==norm(plan['providers'][tight['module']][kind])
base=json.loads((W/'input/base140.json').read_bytes())
for name in ('P196.Agent107FoldedTransducer.Agent107TransducerDefs','P196.Direct196Overflow.BFifteenTwelveNineReturn'):
 for kind in ('source','object'):assert norm(base['providers'][name][kind])==norm(plan['providers'][name][kind])
gap=json.loads((W/'input/gap_acceptance_index.json').read_bytes())
assert gap['status']=='ACCEPTED_PREFIX_AND_ORIGINAL_FAILURE_PRESERVED'
gap_rows=[x for x in gap['accepted'] if x['module']=='P196.Direct196Overflow.BFifteenTwelveThirdGap']
assert len(gap_rows)==1
g=gap_rows[0];assert len(g['actions'])==4 and all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in g['actions'])
for kind in ('source','object'):assert norm(g['record'][kind])==norm(plan['providers'][g['module']][kind])
location={(x['module'],x['kind']):x['selected'] for x in chosen}
records=[]
for name in plan['topological_order']:
 original=plan['providers'][name]
 row=dict(module=name,imports=original['imports'],original_provider=original)
 for kind in ('source','object'):
  destination=R/('sources' if kind=='source' else 'lib')/(name.replace('.','/')+('.lean' if kind=='source' else '.olean'))
  copy_exact(location[name,kind]['path'],destination,original[kind]);row[kind]=pin(destination)
 assert imports(row['source']['path'])==original['imports']
 records.append(row)
name=C['module'];source=R/'sources'/(name.replace('.','/')+'.lean');audit=W/'audit.lean'
copy_exact(W/'input/BSixNineEdgeReturn.lean',source,C['source'])
copy_exact(W/'input/BSixNineEdgeReturn.full3.audit.lean',audit,C['audit'])
for path in (source,audit):
 assert re.findall(r'^#print axioms (.+)$',path.read_text(),re.M)==C['endpoints']
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==[e.rsplit('.',1)[1] for e in C['endpoints'][:3]]
assert re.findall(r'^def (\w+)',source.read_text(),re.M)==[e.rsplit('.',1)[1] for e in C['endpoints'][3:]]
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source.read_text())
assert set((R/'lib').rglob('*.olean'))=={Path(p['object']['path']) for p in records}
assert set((R/'sources').rglob('*.lean'))=={Path(p['source']['path']) for p in records}|{source}
config=dict(schema='p196.six-nine-edge.exact-native-contract.v1',status='PREPARED_UNEXECUTED',module=name,
 source=pin(source),audit=pin(audit),endpoints=C['endpoints'],provider_count=132,providers=records,
 source_plan=pin(plan_path),runtime_report=pin(W/'input/runtime_report.json'),runtime_manifest=pin(W/'input/runtime_manifest.json'),
 compiler=C['compiler'],checker=C['checker'],toolchain=C['toolchain'],standard_runtime_roots=C['standard_runtime_roots'],
 utility=pin(W/'reference_gate_utility.py'),full_theorems=3,predicates=3,predicate_body_audits=3,axiom_endpoints=6,
 allowed_axioms=C['allowed_axioms'],seconds_per_action=1200,address_space_bytes=8589934592,threads=1,
 execution_owner='/root',source_author='/root/issue_frontier',controls_author='/root/issue_frontier',
 independent_source_peer=C['independent_source_peer'],accepted_dependency_compilation=False,accepted_dependency_replay=False,
 p196_status='UNDECIDED')
put_json(W/'config.json',config)
put_json(W/'selected_provider_locations.json',dict(status='EXACT_EXISTING_BYTES_COPIED_NO_PROOF_ACTION',rows=chosen,mismatches=mismatches,
 override=pin(override_path) if override_path.exists() else None,original_qualifications_preserved=True,native_actions=0))
put_json(W/'preparation.json',dict(status='PASS_PREPARED_NO_NATIVE',capsule_manifest=pin(W/'capsule_manifest.json'),
 provider_count=132,p196_nodes=133,full_theorems=3,predicates=3,source=pin(source),audit=pin(audit),
 config=pin(W/'config.json'),selected_locations=pin(W/'selected_provider_locations.json'),
 literal_gate_body=True,literal_utility=True,python_ast_parsed=True,host_preflight_executed=True,
 original_supplier_qualifications_preserved=True,new_native_actions=0,accepted_rebuilds=0,accepted_replays=0,provider_restorations=0))
print(json.dumps(dict(status='PASS_PREPARED_NO_NATIVE',providers=132,config=pin(W/'config.json'))))
