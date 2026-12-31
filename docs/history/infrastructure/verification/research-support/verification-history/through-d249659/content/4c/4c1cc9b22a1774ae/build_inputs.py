#!/usr/bin/env python3
"""Prepare exact reviewed inputs and additive authority; no Lean invocation."""
from pathlib import Path
import copy,hashlib,json,re
B=Path(__file__).resolve().parent
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
O=BASE/'root121-independent-three-native-v2';W=BASE/'root124-next687-four-native-v1'
R=Path('/dev/shm/p196-root124-next687-four-5c8c105226cc-v1')
E=Path('/workspace/library-files/p196-root121-independent-three-evidence-5c8c105226cc')
def pin(b):
 if isinstance(b,Path):b=b.read_bytes()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):assert pin(b)==norm(p),(pin(b),p)
def put(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,('existing unsealed body differs',rel)
 else:p.write_bytes(b)
 return dict(relative_path=rel,**pin(b))
def dump(rel,x):return put(rel,(json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode())
def blob(p):
 sh=p.get('git_blob',p.get('blob'));b=(B/'blobs'/sh).read_bytes();exact(b,p);return b
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists() and not R.exists()
intake=json.loads((B/'intake.json').read_bytes());inventory=json.loads((B/'blobs'/intake['inventory']).read_bytes())
byshort={x['short']:x for x in intake['candidates']};order=['generic15915','selected','high','saturated']
put('input/dependency_intake/inventory.json',(B/'blobs'/intake['inventory']).read_bytes())
put('input/dependency_intake/path_map.json',(B/'blobs'/intake['inventory_map']).read_bytes())
oldC=json.loads((O/'controls/config.json').read_bytes());oldP=json.loads((O/'input/providers.json').read_bytes())
C=copy.deepcopy(oldC);P=copy.deepcopy(oldP);targets=[];peermaps=[]
for short in order:
 x=byshort[short];src=blob(x['source']);aud=blob(x['audit']);planbytes=blob(x['source_plan']);a=json.loads(planbytes)['target'];module=x['module'];leaf=module.rsplit('.',1)[1];ns='Direct196Overflow.'+leaf
 th=[ns+'.'+v for v in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+v for v in re.findall(r'^def (\w+)',src.decode(),re.M)]
 qualify=lambda v:v if v.startswith('Direct196Overflow.') else ns+'.'+v
 eps=[qualify(v) for v in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
 target=dict(short=short,module=module,source=norm(x['source']),audit=norm(x['audit']),plan=norm(x['source_plan']),source_path='sources/'+module.replace('.','/')+'.lean',audit_path='audits/'+leaf+'.full1_pred1.audit.lean',source_plan_path='input/source_plans/'+short+'.json',imports=a['imports'],full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,endpoints=eps,source_endpoints=eps,theorem_endpoints=th,definition_endpoints=defs,audit_form='EXACT_REVIEWED_FULL_TYPE_AND_PREDICATE_SIGNATURE_BODY',credit_classification='NEW_SOURCE_COMPOSITION_UNACCEPTED_UNTIL_ALL_FOUR_GATES')
 assert len(th)==len(defs)==1 and set(th+defs)==set(eps) and len(eps)==2
 targets.append(target);put(target['source_path'],src);put(target['audit_path'],aud);put(target['source_plan_path'],planbytes)
 mbytes=blob(x['peer']);m=json.loads(mbytes);peermaps.append(put('peers/'+short+'/path_map.json',mbytes))
 for row in m.get('files',m.get('payloads',[])):
  rel=row.get('relative_path',row.get('name'));assert rel and not rel.startswith('/') and '..' not in rel.split('/')
  put('peers/'+short+'/'+rel,blob(row))
 if short=='generic15915':put('input/public_contracts/generic15915.json',(W/'peers/generic15915/input/public_contracts.json').read_bytes())
basefiles={}
for name,rel in dict(config='controls/config.json',providers='input/providers.json',manifest='controls/manifest.json',helper='controls/provider_authority.py',runner='controls/run_pair.py',runtime_readiness='input/runtime_readiness.json').items():basefiles[name]=dict(relative_path=rel,**pin(O/rel))
for name,rel in dict(runner='controls/run_pair.py',common='controls/common.py',provider128='controls/provider_authority.py',scope='controls/scope_authority.py',source_peer='controls/source_peer.py').items():put('reference/'+name+'.original.py',(O/rel).read_bytes())
indexbytes=(E/'acceptance_index.json').read_bytes();idx=json.loads(indexbytes)
assert pin(indexbytes)['git_blob']=='3c61443286fc532c358d1fe09f0b5af44af490bf'
idxpin=put('input/accepted_new3/acceptance_index.json',indexbytes)
regpin=put('input/accepted_new3/accepted.json',(O/'stage/accepted.json').read_bytes())
donepin=put('input/accepted_new3/completion.json',(O/'stage/completion.json').read_bytes())
raw_locations={};source_locations={};parent_descriptors={}
for t,x in zip(oldC['targets'],idx['targets']):
 n=t['module'];leaf=n.rsplit('.',1)[1];attempt=O/'stage/attempts'/leaf/'attempt01';outbytes=(attempt/'outcome.json').read_bytes();exact(outbytes,x['outcome']);out=json.loads(outbytes);short=t['short'];prefix='input/accepted_new3/'+short
 for f in attempt.iterdir():
  if f.is_file() and f.suffix in ('.json','.log'):put(prefix+'/'+f.name,f.read_bytes())
 put(prefix+'/source.lean.txt',(O/t['source_path']).read_bytes());put(prefix+'/audit.lean.txt',(O/t['audit_path']).read_bytes());put(prefix+'/ImportedAudit.lean.txt',(attempt/'ImportedAudit.lean').read_bytes())
 raw=E/short/'raw'/(leaf+'.olean');exact(raw.read_bytes(),out['object']);raw_locations[n]=str(raw);source_locations[n]=str(O/t['source_path'])
 P['providers'][n]=dict(module=n,imports=t['imports'],source=copy.deepcopy(out['source']),audit=copy.deepcopy(out['audit']),object=copy.deepcopy(out['object']),verification_status='SCOPED_RESEARCH_ACCEPTANCE',authority=dict(kind='ORIGINAL_FOUR_GATE_RESEARCH_ACCEPTANCE',original_session=24775,outcome=norm(x['outcome']),registry=norm(regpin),completion=norm(donepin),manifest=norm(basefiles['manifest']),historical_qualifications_unchanged=True,accepted_provider_compilations=0,accepted_provider_replays=0))
 parent_descriptors[n]=dict(module=n,original_session=24775,status='SCOPED_RESEARCH_ACCEPTANCE',recorded_actions=4,source=norm(out['source']),audit=norm(out['audit']),object=norm(out['object']),outcome=norm(x['outcome']),registry=norm(regpin),completion=norm(donepin),full_theorem_assertions=t['full_theorem_assertions'],definition_signatures=t['definition_signatures'],original_source_plan=norm(t['plan']),old_provider_qualifications_retained=True)
P['topological_order']=oldP['topological_order']+[t['module'] for t in oldC['targets']]
P.update(schema='p196.next687.existing131.original-acceptance-union.v1',status='EXACT_EXISTING131_NO_PENDING_PROVIDER',native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
graph={n:p['imports'] for n,p in P['providers'].items()};graph.update({t['module']:t['imports'] for t in targets})
assert graph==inventory['canonical_import_graph']
closure=dict(existing_accepted_providers=131,targets=4,nodes=len(graph),project_provider_edges=sum(x.startswith('P196.') for n in P['providers'] for x in graph[n]),project_total_edges=sum(x.startswith('P196.') for ds in graph.values() for x in ds))
assert closure==dict(existing_accepted_providers=131,targets=4,nodes=135,project_provider_edges=203,project_total_edges=210)
dump('input/providers.json',P);dump('input/dependency_graph.json',graph)
graphpin=dump('input/source_graph_plan.json',dict(schema='p196.next687.actual-graph.v1',graph=graph,provider_order=P['topological_order'],target_order=[t['module'] for t in targets],closure=closure,original_source_plans_unchanged=True,standard_runtime_roots=['Lean','Std'],native_actions=0))
joins=[];earlier=[];seen=set(P['providers']);byname={t['module']:t for t in targets}
for t in targets:
 plan=json.loads((W/t['source_plan_path']).read_bytes())
 for n,row in plan['providers'].items():
  if n in oldP['providers']:assert row==oldP['providers'][n]
  elif n in parent_descriptors:
   assert row['object'] is None
   for k in ('source','audit'):assert norm(row[k])==norm(P['providers'][n][k])
   assert row['imports']==P['providers'][n]['imports']
   joins.append(dict(consumer=t['short'],module=n,frozen_provider_record=row,selected_provider_record=P['providers'][n]))
  else:
   assert n in seen and n in byname and row['object'] is None
   for k in ('source','audit'):assert norm(row[k])==norm(byname[n][k])
   earlier.append(dict(consumer=t['short'],module=n,frozen_provider_record=row,selected_target=byname[n]['short'],activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES'))
 seen.add(t['module'])
assert len(joins)==7 and len(earlier)==3
dump('input/pending_parent_acceptance_joins.json',dict(schema='p196.next687.pending-at-freeze.additive-joins.v1',frozen_plans_modified=False,actual_parent_joins=joins,earlier_target_joins=earlier,native_actions=0,accepted_provider_replays=0))
for rel in ['input/runtime_readiness.json','input/hosted_cpu.json','controls/reference_gate_utility.py']:put(rel,(O/rel).read_bytes())
C.update(schema='p196.next687.serial-four.native-contract.v1',status='SOURCE_ONLY_EXACT131_FOUR_TARGETS_READY_AFTER_PREFLIGHT',execution_owner='/root/lean_environment',control_author='/root/lean_environment',native_invocation_owner='/root/lean_environment',targets=targets,fixed_order=[t['module'] for t in targets],fixed_graph_count=135,full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,closure=closure,source_graph_plan=graphpin,source_packet_maps=[],source_packet_payloads=[],source_peers=peermaps,source_peer_payloads=[],source_plan_status_policy='PRESERVE_ORIGINAL_PENDING_LABELS_WITH_ADDITIVE_ACTUAL_JOINS',terminal_exclusion_claimed=False,ram_stage=str(R),persistent_evidence_root=str(W/'stage'),preparation_cpu=6,repair_authorities={},original_whole_review={},source_authors={t['module']:'/root' for t in targets},source_peer_authors={t['module']:'/root/lean_environment/retained169_scope_check' for t in targets})
C['retained_acceptances'].update(parent_descriptors)
C['retained_provider_reference_roots'].update({n:str(W/'input/accepted_new3') for n in parent_descriptors})
C['provider_authority']=dict(original_root=oldC['provider_authority']['original_root'],base128_root=str(O),base128_files=basefiles,actual_index=norm(idxpin),actual_registry=norm(regpin),actual_completion=norm(donepin),source_plan_joins='input/pending_parent_acceptance_joins.json',accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
C['local_recovery']=dict(provider_root=oldC['local_recovery']['provider_root'],accepted_extra_source_paths=source_locations,accepted_extra_object_paths=raw_locations,base128_report=oldC['local_recovery']['actual_report'],runtime_root=oldC['local_recovery']['runtime_root'],byte_copy_only=True)
C['authority_inputs']=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for root in [W/'input',W/'peers'] for p in sorted(root.rglob('*')) if p.is_file()]
dump('controls/config.json',C)
print(json.dumps(dict(status='EXACT_INPUTS_AND_ADDITIVE_AUTHORITY_NO_NATIVE',workspace=str(W),config=pin(W/'controls/config.json'),targets=order)))
