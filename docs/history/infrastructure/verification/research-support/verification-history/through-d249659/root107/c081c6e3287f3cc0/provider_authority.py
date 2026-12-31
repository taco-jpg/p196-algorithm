"""Pure original124 authority plus one exact actual621 acceptance; no proof actions."""
from pathlib import Path,PurePosixPath
import json,re,sys,types
PARENT='P196.Direct196Overflow.BSixTwoOneObstruction'
TARGET='P196.Direct196Overflow.BThreeThreeFiveObstruction'
ORIGINAL_ROOT='/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-six-two-one-native-v1'
ORIGINAL_MANIFEST_SHA='9baf3c8cfc1dc70a9b8de822ecf351da6c3d0064bd5e8ff84055eefeb3c9fbf4'
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 W,R=Path(W),Path(R);a=C['provider_authority'];D=Path(ORIGINAL_ROOT)
 def check(v,m):
  need(bool(v),'335 provider authority: '+m)
  if not v:raise RuntimeError(m)
 def owned(root,rel):
  check(isinstance(rel,str) and bool(rel),'metadata relative path')
  q=PurePosixPath(rel)
  check(not q.is_absolute() and '..' not in q.parts and '\\' not in rel,'metadata path escape')
  p=Path(root);check(not p.is_symlink(),'metadata root symlink')
  for x in q.parts:p=p/x;check(not p.is_symlink(),'metadata symlink')
  return p
 check(a['original_root']==ORIGINAL_ROOT and D.is_dir(),'fixed original621 root')
 anchor_files={'original_config':'controls/config.json','original_manifest':'controls/manifest.json',
               'original_providers':'input/providers.json','original_helper':'controls/provider_authority.py'}
 original={}
 for key,rel in anchor_files.items():
  p=owned(D,rel);check(a[key]['path']==str(p),'exact anchor path '+key)
  b=p.read_bytes();exact(b,a[key]);original[rel]=b
 check(a['original_manifest']['sha256']==ORIGINAL_MANIFEST_SHA,'fixed complete original manifest')
 oldC=json.loads(original['controls/config.json']);oldP=json.loads(original['input/providers.json']);oldM=json.loads(original['controls/manifest.json'])
 check((oldM['provider_count'],oldM['target_count'],oldM['graph_count'])==(124,1,125),'original621 manifest scope')
 mf={x['relative_path']:x for x in oldM['files']}
 check(len(mf)==len(oldM['files'])==183 and 'controls/manifest.json' not in mf,'literal183 original frozen rows')
 refpin=a['original_reference_inventory'];check(refpin['relative_path']=='input/original621_reference.json','original-reference inventory location')
 refbytes=owned(W,refpin['relative_path']).read_bytes();exact(refbytes,refpin);ref=json.loads(refbytes)
 check(ref['original_root']==ORIGINAL_ROOT,'original-reference root')
 expected={n:normal(x) for n,x in mf.items()};expected['controls/manifest.json']=normal(a['original_manifest'])
 check({x['relative_path']:normal(x) for x in ref['files']}==expected and len(ref['files'])==184,'literal original manifest plus itself')
 for rel,wanted in expected.items():
  check(not rel.startswith('stage/lib/') and not rel.endswith('.olean'),'original object excluded from metadata authority')
  exact(owned(D,rel).read_bytes(),wanted)
 # Execute only the unchanged metadata helper definitions. The old common,
 # runner, compiler and checker are never imported or invoked.
 helper=types.ModuleType('p196_335_original621_metadata_authority')
 helper.__file__=str(D/'controls/provider_authority.py')
 previous_bytecode=sys.dont_write_bytecode;sys.dont_write_bytecode=True
 try:
  exec(compile(original['controls/provider_authority.py'],helper.__file__,'exec'),helper.__dict__)
  inherited=helper.verify_provider_authority(oldC,oldP,D,R,L,K,exact,need,sha,pin)
 finally:sys.dont_write_bytecode=previous_bytecode
 check(inherited['provider_count']==124 and inherited['native_actions']==inherited['accepted_dependency_rebuilds']==inherited['accepted_dependency_replays']==0,'unchanged old124 authority result')
 frozen=json.loads((W/'input/source_plan.selected.json').read_bytes())
 check(frozen['accepted_providers']==oldP['providers'] and len(oldP['providers'])==124,'whole old124 frozen/current rows literal')
 check(frozen['pending_providers']=={PARENT:json.loads((D/'input/source_plan.selected.json').read_bytes())['target']},'exact frozen pending621 source/audit record')
 check(len(P['providers'])==125 and set(P['providers'])==set(oldP['providers'])|{PARENT},'exact125 provider set')
 for n,row in oldP['providers'].items():check(P['providers'][n]==row,'whole qualified old provider row '+n)
 for key in ('runtime','allowed_axioms','limits','historical_boundaries'):
  check(C[key]==oldC[key],'literal inherited '+key)
 check(C['inherited_retained_acceptances']==oldC['retained_acceptances'],'complete inherited current-scoped records')
 check(C['inherited_retained_reference_root']==oldC['provider_authority']['original_root'],'original349/1018 record location')
 check(C['additional_scoped_parent_count']==1 and C['accepted_proof_replays']==0,'only one additive scoped parent')
 check(str(L)==oldC['runtime_paths']['compiler'] and str(K)==oldC['runtime_paths']['checker'],'unchanged runtime paths')
 check(set(C['retained_acceptances'])=={PARENT},'only direct621 acceptance descriptor')
 e=C['retained_acceptances'][PARENT]
 check(e['qualification']=='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE_AFTER_SOURCE_FREEZE' and e['original_root']==ORIGINAL_ROOT,'new parent exact qualification')
 check(e['relative_root']=='input/accepted621','owned exact parent metadata location')
 for f in e['files']:exact(owned(W,f['relative_path']).read_bytes(),f)
 E=owned(W,e['relative_root'])
 ec=json.loads((E/'config.json').read_bytes());em=json.loads((E/'manifest.json').read_bytes());ep=json.loads((E/'providers.json').read_bytes())
 check(ec==oldC and em==oldM and ep==oldP,'actual parent original config/manifest/provider metadata literal')
 outcome=json.loads((E/'outcome.json').read_bytes());registry=json.loads((E/'accepted.json').read_bytes());completion=json.loads((E/'completion.json').read_bytes())
 check(set(registry)=={PARENT},'actual singleton parent registry')
 record=registry[PARENT];target=oldC['targets'][0]
 check(outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['module']==PARENT and outcome['all_actions']==4,'actual parent terminal acceptance')
 check(target['module']==PARENT and target['full_theorem_assertions']==outcome['full_theorem_assertions']==4 and target['definition_signatures']==outcome['definition_signatures']==0,'actual full4/no-predicate parent')
 check(outcome['axiom_endpoint_count']==4 and outcome['endpoints']==target['endpoints']==target['source_endpoints'],'actual complete four endpoints')
 check(normal(outcome['contract'])==normal(a['original_config']) and normal(outcome['control_manifest'])==normal(a['original_manifest']) and normal(outcome['input_closure'])==normal(a['original_providers']),'original parent control/input joins')
 check(outcome['historical_qualifications']==oldC['historical_boundaries'] and outcome['accepted_dependency_compilation'] is False and outcome['accepted_dependency_replay'] is False,'actual parent history/no replay')
 for k in ('source','audit','object'):
  check(outcome[k]==record[k],'actual registry/outcome '+k)
 for k in ('source','audit'):
  check(normal(outcome[k])==normal(target[k])==normal(frozen['pending_providers'][PARENT][k]),'frozen/actual source-audit identity '+k)
  exact((E/(k+'.lean')).read_bytes(),outcome[k])
 check(record['outcome']==str(D/'stage/attempts/BSixTwoOneObstruction/attempt01/outcome.json') and record['axioms']==outcome['axioms'],'exact original attempt/axioms')
 check(completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and completion['targets']==[PARENT] and completion['successful_proof_actions']==4,'actual fresh singleton completion')
 check((completion['full_theorem_assertions'],completion['definition_signatures'],completion['definition_body_assertions'],completion['axiom_endpoint_count'])==(4,0,0,4),'actual completion full4 scope')
 exact((E/'accepted.json').read_bytes(),completion['accepted_registry'])
 check(normal(completion['control_manifest'])==normal(a['original_manifest']) and completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0,'completion manifest/no replay')
 attempt=D/'stage/attempts/BSixTwoOneObstruction/attempt01'
 source=D/'stage/sources/P196/Direct196Overflow/BSixTwoOneObstruction.lean'
 obj=D/'stage/lib/P196/Direct196Overflow/BSixTwoOneObstruction.olean'
 check(outcome['object']['path']==str(obj),'exact same original parent object path')
 commands=[
  [str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(source)],
  [str(K),PARENT],
  [str(L),'-j1','-DwarningAsError=true',str(attempt/'ImportedAudit.lean')],
  [str(L),'-j1','-DwarningAsError=true',str(attempt/'selected_audit.lean')]]
 check(tuple(x['name'] for x in outcome['actions'])==ACTIONS,'all four original parent actions')
 for action,command in zip(outcome['actions'],commands):
  name=action['name'];check(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'original action passed '+name)
  check(action['command']==command and action['cwd']==str(D/'stage/sources'),'exact original action command '+name)
  check(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','original resource limits '+name)
  check(action['LEAN_PATH']==str(D/'stage/lib') and action['cpu_affinity']==[7],'original isolated context/CPU7 '+name)
  check(action['log']==str(attempt/(name+'.log')),'exact original action log location '+name)
  check(json.loads((E/'actions'/(name+'.json')).read_bytes())==action,'complete original action record '+name)
  check(sha(E/'actions'/(name+'.log'))==action['log_sha256'],'actual original log digest '+name)
 imported='import '+PARENT+'\n'+''.join('#print axioms '+x+'\n' for x in target['endpoints'])
 check((E/'ImportedAudit.lean').read_text()==imported,'complete original imported audit source')
 utility=W/'controls/reference_gate_utility.py';check(sha(utility)==oldC['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','literal axiom parser utility')
 parser=types.ModuleType('p196_335_readonly_axiom_parser');parser.__file__=str(utility)
 exec(compile(utility.read_bytes(),str(utility),'exec'),parser.__dict__)
 check(parser.ALLOWED_AXIOMS==set(C['allowed_axioms']),'fixed allowed axioms')
 for i in (0,2,3):
  result=parser.audit_axioms((E/'actions'/(ACTIONS[i]+'.log')).read_text(),target['endpoints'])
  check(result==outcome['axioms'],'complete original actual axiom output '+ACTIONS[i])
 joinpin=a['pending_parent_join'];check(joinpin['relative_path']=='input/pending_parent_acceptance_join.json','additive pending join location')
 jb=(W/joinpin['relative_path']).read_bytes();exact(jb,joinpin);join=json.loads(jb)
 check(set(join['records'])=={PARENT} and join['source_plan_unchanged'] is True,'one additive pending-parent join')
 j=join['records'][PARENT]
 selected=dict(frozen['pending_providers'][PARENT],
  status='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE',object=outcome['object'],original_accepted_record=record,
  evidence=dict(outcome=pin(E/'outcome.json'),registry=pin(E/'accepted.json'),completion=pin(E/'completion.json'),original_actions=outcome['actions']))
 check(j['original_row']==e['original_row']==frozen['pending_providers'][PARENT],'entire historical pending row retained')
 check(j['selected_row']==e['selected_row']==P['providers'][PARENT]==selected,'exact additive actual parent row')
 check(join['native_actions']==join['accepted_provider_rebuilds']==join['accepted_provider_replays']==0,'metadata join performs no proof action')
 check(P['topological_order']==frozen['topological_order'][:-1] and P['topological_order'][-1]==PARENT,'exact125 source provider order')
 graph={n:row['imports'] for n,row in P['providers'].items()};graph[TARGET]=frozen['target']['imports']
 check(graph==frozen['graph'] and len(graph)==126,'literal complete126 source graph')
 for rel,b in original.items():check(owned(D,rel).read_bytes()==b,'immutable original621 anchor '+rel)
 return dict(status='EXACT125_QUALIFIED_PROVIDERS_WITH_ADDITIVE_ACTUAL621',provider_count=125,graph_count=126,
  literal_old124_rows=124,additive_actual_parent_count=1,inherited_authority=inherited,
  original_parent_gate_count=4,old_historical_gate_count=3,old_historical_wall_seconds=1210,
  original349_lost_records_qualification_preserved=True,old1018_partial_batch_qualification_preserved=True,
  original_pending_parent_row_retained=True,accepted_provider_rebuilds=0,accepted_provider_replays=0,native_actions=0)
