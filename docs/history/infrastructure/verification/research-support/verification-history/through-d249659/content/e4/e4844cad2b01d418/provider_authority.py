"""Qualify129 providers by exact original metadata only; no proof execution.

The defining M203 target retains its original three stages/full6 and300-second
original limits. Four imported-provider qualifications remain as recorded.
Current new-target actions retain the separate1200-second four-gate contract.
"""
from pathlib import Path
from contextlib import contextmanager
import importlib,importlib.util,json,re,sys

TARGET='P196.Direct196Overflow.BThreeFourTenSaturated'
M203='P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming'
FOUNDATION='P196.Foundations.LychrelDigitSums'
SELECTED_PLAN='eb23508c8fe7476b186c954bba25dacaf346214d'
EXTRAS=["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond","P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming","P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn"]
REQUIRED_BLOBS={
  "qualified143": "c7f0381bd527bf741d0243564d6c2e83c9750413",
  "qualification_map": "3bb3262031d1ae872b89be6ac332344ad1f7dbb0",
  "qualification_report": "7e9a8fe7db1274a4714134c312ff73a8b64b285d",
  "original_acceptance": "f6ec19ae281fb52bc68ef368e700d94c2a4fd112",
  "original_input": "654b3a858301abea8545d2c201a99e1ce4693f7f",
  "original_restoration": "571f22a6635b5d51eb078062f6062f0ef6717738",
  "actual_restoration": "9c13dcd2fc49ea42d5e180432c21b1375770368e",
  "original_result": "e8c386ac2e30c0b562c58de86b0370fdb30b9da5",
  "original_source": "2f118738e1a27ec3454ba6c5045d2fac310e36fd",
  "original_audit": "b999ffcbc75805b6c357c66bb079520867e42f3a",
  "compile_record": "1ae4f2ef7869400cac4cd86c230bd60ff1b6c488",
  "replay_record": "3d18b41ba43d482d2db1e3f7714a1e609f42e962",
  "audit_record": "ef7e2150bffa96a0d77a5d99059f0ee066136e3f",
  "compile_stdout": "255cd7613a7467c539c0e5f33232d9c2e8ed0372",
  "replay_stdout": "6c291554fea5159b1f1aa514f28d29c6c30907ef",
  "audit_stdout": "35462f43a99dd1659d71f5df2c6d0dec08c009a3",
  "empty_stderr": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
}

def norm(p):
 return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

@contextmanager
def historical_modules(O):
 names=('provider_authority','source_peer','source_alpha','source_repair','scope_authority')
 saved={n:sys.modules.get(n) for n in names};oldpath=list(sys.path)
 try:
  for n in names:sys.modules.pop(n,None)
  sys.path.insert(0,str(O/'controls'))
  yield
 finally:
  sys.path[:]=oldpath
  for n in names:
   sys.modules.pop(n,None)
   if saved[n] is not None:sys.modules[n]=saved[n]

def inherited_context(C,W,exact,need):
 a=C['inherited132'];O=Path(a['root'])
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3','immutable original18673 context')
 need(a['files']['manifest']['git_blob']=='391ca76c96bc087e24ea4255797714056156f903','original v3 manifest identity')
 data={}
 for k,p in a['files'].items():
  b=(O/p['relative_path']).read_bytes();exact(b,p);data[k]=b
 M=json.loads(data['manifest'])
 for p in M['files']:exact((O/p['relative_path']).read_bytes(),p)
 return O,json.loads(data['config']),json.loads(data['providers'])

def owned(root,p,exact,need):
 rel=Path(p['relative_path'])
 need(not rel.is_absolute() and '..' not in rel.parts and rel.suffix!='.olean','owned text metadata path')
 path=root/rel
 need(path.is_file() and not path.is_symlink(),'owned exact metadata file')
 b=path.read_bytes();exact(b,p)
 return b

def verify_m203(C,P,W,oldC,exact,need):
 a=C['m203_authority']
 need(a['root']=='input/m203_original','fixed owned M203 authority root')
 need(set(a['files'])==set(REQUIRED_BLOBS),'all original M203 authority and log bodies present')
 A=W/a['root'];data={}
 for key,blob in REQUIRED_BLOBS.items():
  p=a['files'][key];need(p['git_blob']==blob,'original M203 metadata identity '+key)
  data[key]=owned(A,p,exact,need)
 J=lambda key:json.loads(data[key])
 union=J('qualified143');qm=J('qualification_map');qr=J('qualification_report')
 acc=J('original_acceptance');inp=J('original_input');received=J('original_restoration')
 result=J('original_result');restored=J('actual_restoration')
 need(union['accepted_provider_count']==union['node_count']==len(union['providers'])==143 and union['pending_provider_count']==0,'whole qualified143 authority')
 need(qm['status']==qr['status']=='EXISTING_ORIGINAL_RECEIPTS_QUALIFIED','Root original M203 qualification')
 need(qm['checks']==qr['passed']==len(qr['checks'])==34 and qm['failures']==qr['failed']==0 and all(x['ok'] for x in qr['checks']),'all34 actual Root qualification checks')
 need(qm['original_stages']==qr['original_stage_count']==3 and qm['original_full_public_types']==qr['original_full_public_types']==6,'original three stages and six full types only')
 need(qm['acceptance']==REQUIRED_BLOBS['original_acceptance'] and qm['union143']==REQUIRED_BLOBS['qualified143'],'qualification references exact originals')
 need(qm['new_native_actions']==qm['accepted_rebuilds']==qm['accepted_replays']==0 and qr['new_proof_actions']==0,'qualification performed no new provider proof action')
 for key in ('qualified143','qualification_report'):
  matching=[p for p in qm['files'] if p['git_blob']==REQUIRED_BLOBS[key]]
  need(len(matching)==1 and norm(matching[0])==norm(a['files'][key]),'whole qualification payload '+key)
 need(all(row==union['providers'].get(n) for n,row in P['providers'].items()),'all129 whole rows literal qualified143 members')
 need(acc['status']==result['status']=='COMPILE_REPLAY_AUDIT_PASS' and result['accepted'] is True and acc['module']==result['module']==inp['module']==M203,'original defining M203 actual acceptance')
 need(acc['full_imported_types_literal'] is True and len(acc['endpoints'])==6 and acc['source_axiom_receipts']==acc['imported_axiom_receipts']==6,'full original6 contract')
 need(acc['allowed_axioms']==oldC['allowed_axioms'],'original permitted axiom policy')
 need(inp['limits']==dict(address_space_bytes=8589934592,cpu_seconds=300,wall_seconds_per_stage=300) and inp['cpu']==0,'original M203300-second/CPU0 qualification retained')
 need(inp['compiler']['sha256']==C['runtime']['compiler_sha256'] and inp['checker']['sha256']==C['runtime']['checker_sha256'],'original compiler/checker identity')
 need(inp['original_runtime_manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9','original historical runtime manifest retained')
 need(inp['accepted_proof_rebuilds']==inp['accepted_proof_replays']==acc['accepted_provider_rebuilds']==acc['accepted_provider_replays']==result['accepted_proof_rebuilds']==result['accepted_proof_replays']==0,'original defining action did not rebuild or replay its suppliers')
 p=P['providers'][M203]
 for key in ('source','object'):
  need(norm(p[key])==norm(acc[key])==norm(result[key]),'original defining M203 '+key)
 for key in ('source','audit'):
  exact(data['original_'+key],acc[key])
  need(norm(inp['inputs'][key])==norm(acc[key])==norm(result[key]),'original complete '+key+' input')
 need(re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',data['original_source'].decode(),re.M)==p['imports']==['P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn'],'original exact M202 import')
 need(p['authority']['kind']=='EXISTING_ORIGINAL_THREE_STAGE_FULL6_ACCEPTANCE' and p['authority']['original_stages']==['compile','replay','audit'] and p['authority']['full_public_types']==6,'selected original3/full6 authority kind')
 need(p['authority']['acceptance_git_blob']==REQUIRED_BLOBS['original_acceptance'] and p['authority']['result_git_blob']==REQUIRED_BLOBS['original_result'] and p['authority']['no_new_proof_actions'] is True,'whole original defining authority references')
 names=['compile','replay','audit']
 need([s['kind'] for s in acc['stages']]==names and result['stages']==acc['stages'],'all and only three original stages')
 utility=W/'controls/reference_gate_utility.py';exact(utility.read_bytes(),C['utility'])
 spec=importlib.util.spec_from_file_location('m203_original_axiom_log_parser',utility)
 parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
 for index,kind in enumerate(names):
  stage=J(kind+'_record')
  need(stage==acc['stages'][index] and stage==result['stages'][index],'whole original stage record '+kind)
  need(stage['module']==M203 and stage['status']=='PASS' and stage['returncode']==0 and stage['timed_out'] is False and stage['providers_unchanged'] is True,'original successful unchanged-input stage '+kind)
  need(stage['source_before']==stage['source_after'],'original source/audit unchanged '+kind)
  for key in ('source','audit'):need(norm(stage['source_before'][key])==norm(acc[key]),'original stage frozen '+key+' '+kind)
  need(norm(stage['object_after'])==norm(p['object']),'same original object after '+kind)
  need(stage['object_before'] is None if kind=='compile' else stage['object_before']==stage['object_after'],'original object before '+kind)
  exact(data[kind+'_stdout'],stage['stdout']);exact(data['empty_stderr'],stage['stderr'])
  need(data['empty_stderr']==b'' and stage['single_cpu']==0 and stage['address_space_limit_bytes']==8589934592,'original stage CPU/memory and empty stderr '+kind)
  env=stage['environment']
  need(env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']==env['KERNEL_REPLAY_BATCH_SIZE']=='1','original one-worker execution '+kind)
  need(env['LEAN_PATH']==stage['cwd']=='/tmp/p196-m203-659/run3/context','original exact accepted context '+kind)
  need(stage['only_permitted_axioms'] is True,'original allowed-axiom result '+kind)
  cmd=stage['command']
  if kind=='replay':
   need(cmd[-2:]==['-v',M203] and 'lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f' in cmd[0],'original same-object checker invocation')
   need(stage['observed_axioms']=={},'replay original empty axiom inventory')
  else:
   need(all(flag in cmd for flag in ['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']),'original strict compiler flags '+kind)
   if kind=='compile':
    suffix=M203.replace('.','/')
    need(cmd[-3:]==['-o',suffix+'.olean',suffix+'.lean'],'original compile target only')
   else:need(cmd[-1]=='AuditThreeFourUniformIncoming.lean','original full-type audit target')
   observed=parser.audit_axioms(data[kind+'_stdout'].decode('utf-8'),acc['endpoints'])
   need(observed==stage['observed_axioms']==result['observed_axioms'][kind] and set(observed)==set(acc['endpoints']),'six whole original axiom receipts '+kind)
 need(inp['providers']==received and received['accepted_proof_rebuilds']==received['accepted_proof_replays']==0,'whole original five-import restoration record')
 original={row['module']:row for row in received['providers']}
 need(set(original)==set(EXTRAS)-{M203}|{FOUNDATION} and len(original)==5,'four added original imports plus shared foundation')
 for n,row in original.items():
  selected=P['providers'][n]
  need(row['imports']==selected['imports'] and norm(row['source'])==norm(selected['source']),'original import source and imports '+n)
  for kind,extension in [('source','.lean'),('object','.olean')]:
   suffix='/'+n.replace('.','/')+extension
   hits=[r for r in received['received'] if r['path'].endswith(suffix)]
   need(len(hits)==1 and norm(hits[0])==norm(selected[kind]),'original received exact '+kind+' '+n)
  if n==FOUNDATION:
   need(row['object']['git_blob'] is None and row['object']['bytes']==selected['object']['bytes'] and row['object']['sha256']==selected['object']['sha256'],'historical foundation null Git pin retained and resolved by received record')
  else:
   need(row==selected['original_row'] and norm(row['object'])==norm(selected['object']) and row['acceptance_kind']==selected['acceptance_kind'],'whole original historical import authority '+n)
   authority=selected['authority']
   need(authority['kind']=='ORIGINAL_ACCEPTED_PROVIDER_IN_M203_EXECUTION' and authority['input_git_blob']==REQUIRED_BLOBS['original_input'] and authority['restoration_git_blob']==REQUIRED_BLOBS['original_restoration'] and authority['original_acceptance_kind']==row['acceptance_kind'],'unchanged original import qualification '+n)
 need(restored['status']=='RESTORED_EXACT_FIVE_ORIGINAL_ACCEPTED_PAIRS' and restored['sources']==restored['objects']==len(restored['rows'])==5,'actual exact five-pair restoration')
 need(restored['native_actions']==restored['accepted_provider_builds']==restored['accepted_provider_replays']==0 and restored['original_qualifications_preserved'] is True and restored['routes_are_aliases_not_new_acceptances'] is True,'actual restoration is custody only')
 by={r['module']:r for r in restored['rows']};need(set(by)==set(EXTRAS),'exact five restored providers')
 for n in EXTRAS:
  row=P['providers'][n];r=by[n]
  need(r['original_row']=={k:row[k] for k in ('module','source','object','authority')},'actual restoration retained authority row '+n)
  for kind in ('source','object'):need(norm(r[kind])==norm(row[kind]),'actual restoration exact '+kind+' '+n)
 for key in ('original_acceptance','original_input','original_restoration'):
  need(norm(restored['authority'][key])==norm(a['files'][key]),'actual restoration binds original '+key)
 expected_historical=dict(oldC['historical_boundaries'])
 expected_historical.update(additional_historical=43,non_m203_additional_historical=38,m203_extension_count=5,m203_target_original_stage_count=3,m203_target_original_full_types=6,m203_target_original_limits=inp['limits'],historical_wall_seconds_scope='38_NON_M203_INHERITED_HISTORICAL_ONLY')
 need(C['historical_boundaries']==expected_historical,'84baseline38old5M2032scoped with distinct original M203 limits')
 return dict(added_providers=5,defining_original_stages=3,defining_original_full_types=6,original_limits=inp['limits'],imported_authorities='FOUR_ORIGINAL_RECORDS_UNCHANGED',object_reads=0,native_actions=0)

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 O,oldC,oldP=inherited_context(C,W,exact,need)
 expected={'config':'2a19cd872bed7effc210d532f8cfe37d2441b815','providers':'6f1a8e3d4307e38c341fab9e8df0ffe37e4bcb9b','helper':'70835f39f45f6b051e095d631bf4fe79fc910f9f'}
 for key,blob in expected.items():need(C['inherited132']['files'][key]['git_blob']==blob,'literal original132 '+key)
 need(norm(C['utility'])==norm(oldC['utility']),'original gate utility remains literal')
 for key in ('runtime','limits','allowed_axioms'):
  need(C[key]==P[key]==oldC[key],'unchanged current runtime/resource policy '+key)
 need(C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'new target four-gate resource limits')
 desc=C['selected129_plan']
 need(desc['relative_path']=='input/source_plan.selected.json' and desc['git_blob']==SELECTED_PLAN,'exact frozen129 source plan')
 plan=json.loads(owned(W,desc,exact,need))
 need(plan['status']=='SOURCE_ONLY_UNCOMPILED' and plan['accepted_provider_count']==129 and plan['pending_provider_count']==0 and plan['node_count']==130,'original target source-only and129 accepted suppliers')
 need(P['providers']==plan['providers'] and len(P['providers'])==129 and len(oldP['providers'])==132,'all129 selected rows literal frozen plan')
 shared=set(P['providers'])&set(oldP['providers'])
 need(len(shared)==124 and set(P['providers'])-shared==set(EXTRAS),'exact inherited124 plus five M203 providers')
 for n in sorted(shared):need(P['providers'][n]==oldP['providers'][n],'whole original132 inherited row '+n)
 expected_retained={n:p for n,p in oldC['retained_acceptances'].items() if n in shared}
 need(set(expected_retained)=={'P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn'},'only349 and Ten retained scoped suppliers')
 need(C['retained_acceptances']==expected_retained,'two complete original scoped acceptance descriptors literal')
 need(C['retained_provider_reference_roots']=={n:str(O) for n in expected_retained},'retained records resolve only at original root')
 need(C['provider_authority']['original_root']==str(O) and C['provider_authority']['accepted_dependency_rebuilds']==C['provider_authority']['accepted_dependency_replays']==0,'original read-only authority and zero replay policy')
 with historical_modules(O):
  old=importlib.import_module('provider_authority')
  old.verify_provider_authority(oldC,oldP,O,Path(oldC['ram_stage']),L,K,exact,need,sha,pin)
 extra=verify_m203(C,P,W,oldC,exact,need)
 target=plan['target'];need(target['module']==TARGET and target['full_theorem_count']==5 and target['definition_count']==0,'only new full5 target')
 need(C['fixed_order']==[TARGET] and len(C['targets'])==1 and TARGET not in P['providers'],'only new singleton can execute')
 t=C['targets'][0];need(t['module']==TARGET,'exact current target module')
 for key in ('source','audit'):need(norm(t[key])==norm(target[key]),'unchanged reviewed target '+key)
 need(t['imports']==target['imports'] and norm(t['plan'])==norm(desc),'exact target imports and plan')
 need(t['theorem_endpoints']==t['endpoints']==[x['name'] for x in target['theorem_endpoints']] and t['definition_endpoints']==[],'complete five theorem endpoints and no predicates')
 need(t['full_theorem_assertions']==5 and t['definition_signatures']==t['definition_body_assertions']==0,'full5 audit contract')
 graph={n:p['imports'] for n,p in P['providers'].items()};graph[TARGET]=t['imports']
 need(graph==plan['graph'] and set(graph)==set(P['providers'])|{TARGET},'exact130-node metadata graph')
 order=plan['topological_order']
 need(len(order)==len(set(order))==130 and set(order)==set(graph) and P['topological_order']+[TARGET]==order,'complete original topological order')
 pos={n:i for i,n in enumerate(order)};reached=set();roots=set()
 def visit(n):
  if n in reached:return
  reached.add(n)
  for d in graph[n]:
   if d.startswith('P196.'):
    need(d in graph and pos[d]<pos[n],'closed earlier project import '+n+' -> '+d)
    visit(d)
   else:roots.add(d)
 visit(TARGET)
 need(reached==set(graph) and roots==set(plan['standard_runtime_roots'])=={'Lean','Std'},'all129 providers reachable and only standard runtime roots')
 actual=dict(existing_accepted_providers=129,targets=1,nodes=130,project_provider_edges=sum(d.startswith('P196.') for n in P['providers'] for d in graph[n]),project_total_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds))
 need(actual==C['closure']==dict(existing_accepted_providers=129,targets=1,nodes=130,project_provider_edges=197,project_total_edges=200),'exact129/130/197/200 scope counts')
 need(C['accepted_proof_replays']==0 and P['accepted_dependency_rebuilds']==P['accepted_dependency_replays']==P['native_actions']==0,'no supplier proof action authorized')
 return dict(status='EXACT129_METADATA_AUTHORITY_QUALIFIED',providers=129,nodes=130,literal_original132_rows=124,extra=extra,native_actions=0,object_reads=0)
