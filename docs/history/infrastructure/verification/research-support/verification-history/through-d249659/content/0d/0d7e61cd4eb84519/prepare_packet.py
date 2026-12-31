from pathlib import Path
import hashlib,json,re
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BTwelveFourTwoObstruction';namespace='Direct196Overflow.'+N;module='P196.'+namespace
S=P/(N+'.lean');A=P/(N+'.full1.audit.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
basepath=L/'p196-root107-one-ten-eleven-one-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
registry=P/'references/621_registry.original.json';reg=json.loads(registry.read_text());key='P196.Direct196Overflow.BSixTwoOneObstruction';raw=reg[key]
assert pin(registry)['git_blob']=='637f9ed2e82b57136a92c069d7628352a7bea3ca'
providers=dict(base['providers'])
providers[key]={'module':key,'source':raw['source'],'object':raw['object'],'imports':['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'],'authority':{'kind':'original_scoped_four_gate_acceptance','registry':pin(registry),'outcome_blob':'59439ea5a706648d56ce957bfc3158e6fd7e8e51','completion_blob':'ce46ef86bb816f77ebe2f5d93b0a274403f73d5e','evidence_map':'90244f2327ff187b8a9b657c18820572d800dc44','publication_receipt':'60779063c65add81b63c949ff550c17b47d4be90'},'persistent_object_path':'/workspace/library-files/p196-621-accepted-evidence-5c8c105226cc/raw/P196/Direct196Overflow/BSixTwoOneObstruction.olean','original_acceptance_record':raw,'location_origin':'actual621_normalized_ram_v3_original_acceptance'}
graph={k:v for k,v in base['graph'].items() if k!=base['target']['module']};order=[x for x in base['topological_order'] if x!=base['target']['module']]
graph[key]=providers[key]['imports'];order.append(key)
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(providers)==125 and len(graph)==126 and len(set(order))==126
assert all(providers[k]==v for k,v in base['providers'].items())
pos={k:i for i,k in enumerate(order)};assert all(not d.startswith('P196.') or pos[d]<pos[k] for k,deps in graph.items() for d in deps)
plan={'schema':'p196.1242-source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED_PARENTS_ACCEPTED','providers':providers,'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':1,'definition_signatures':0,'definition_body_assertions':0,'axiom_endpoints':[namespace+'.actual_twelve_four_two_impossible']},'graph':graph,'topological_order':order,'accepted_provider_count':125,'pending_provider_count':0,'node_count':126,'standard_runtime_roots':['Lean','Std'],'old124_plan':pin(basepath),'qualification':'All old124 rows remain literal. Newly accepted621 is added from its actual original four-gate registry/outcome/completion; its original source/object pins and full registry record are retained. No new supplier proof is rebuilt or replayed.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
header=s.split('theorem actual_twelve_four_two_impossible',1)[1].split(' := by',1)[0]
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_type':header,'public_extra_width_premises':0,'public_extra_time_premises':0,'meaning':'Every actual canonical row with prefix[12,4,2] is impossible, by same nongrowing actual621 source and the existing accepted exclusion.'},indent=2,ensure_ascii=False)+'\n')
(P/'README.md').write_text('''# The live FwdW3 successor1242

SOURCE_ONLY_UNCOMPILED_PARENTS_ACCEPTED. P196 remains undecided.

The exact4194-key FwdW3 computation places1242 in the newly propagated deletion after the accepted621/1243 seeds. This source proves its exclusion directly at every actual time: the same nongrowing source of actual[12,4,2] is actual[6,2,1], which is already excluded by BSixTwoOneObstruction.actual_six_two_one_impossible. The complete public type adds no width, clock or fourth-coefficient premise; the ownwidth-five guard is derived by the accepted actual-room helper.

This is a new consumer of the accepted621 result, not a replay of its proof or the existing FwdW3 certificate. The exact old124 accepted provider rows and newly accepted621 source/object/full native authority are bound in the125-provider plan. The graph calculation and direct all-time theorem have separate verification statuses until this new module passes its own native gates.

Accepted621 source8f6a0ea611aa8f4640d0ba7a6fb641520bc100db; original outcome59439ea5a706648d56ce957bfc3158e6fd7e8e51, registry637f9ed2e82b57136a92c069d7628352a7bea3ca, completionce46ef86bb816f77ebe2f5d93b0a274403f73d5e. The19-path actual evidence map is90244f2327ff187b8a9b657c18820572d800dc44. No new native action has yet been run for1242.
''')
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
rows=[]
for p in sorted(P.rglob('*')):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:rows.append(pin(p)|{'relative_path':str(p.relative_to(P))})
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payloads':len(rows)}))
