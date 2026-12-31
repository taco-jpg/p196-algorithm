"""Qualify literal125 metadata without opening objects or invoking native tools.

The original132 verifier is called on its own immutable context. The one
additional historical provider retains its original three-stage gate; later
closure and recovery records provide custody only.
"""
from pathlib import Path
from contextlib import contextmanager
import importlib,importlib.util,json,sys

EXTRA='P196.Actual196FourteenSourceEighteenOneGrowing'
TARGET='P196.Direct196Overflow.BSevenElevenTenFourthBound'
SELECTED_PLAN='ea5116bce05e8de55a2bd9a911824434ce6aa79c'
ORIGINAL_CONFIG='2a19cd872bed7effc210d532f8cfe37d2441b815'
ORIGINAL_PROVIDERS='6f1a8e3d4307e38c341fab9e8df0ffe37e4bcb9b'
ORIGINAL_HELPER='70835f39f45f6b051e095d631bf4fe79fc910f9f'
EXTRA_BLOBS={
 'base140':'fc84d0afd73ebcc4eeb968f53b0d395433916e0f',
 'original_gate':'8ebb79a6d47724bd373bb0f50b8fc71d92fc3898',
 'strict_log':'c99ce8c5aa3efe230d1807ca24780d3df47b9777',
 'audit_log':'c99ce8c5aa3efe230d1807ca24780d3df47b9777',
 'replay_log':'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
 'later_gate':'8e9932db23c627c92583ea031ca47d7fcc76dff1',
 'later_closure':'23762b8481b8c6f18e441aaa370b92721a16ea32',
 'restoration':'da67311dbcf8a784814f0cd9a614c8a075797db4'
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

def owned_bytes(root,descriptor,exact,need):
 rel=Path(descriptor['relative_path'])
 need(not rel.is_absolute() and '..' not in rel.parts,'owned relative metadata path')
 path=root/rel
 need(path.suffix!='.olean','authority helper reads no binary objects')
 body=path.read_bytes();exact(body,descriptor)
 return body

def verify_extra(C,P,W,oldC,exact,need):
 a=C['eighteen_authority']
 need(a['module']==EXTRA and a['root']=='input/eighteen_original','exact owned historical authority layout')
 A=W/a['root'];files=a['files']
 need(set(files)==set(EXTRA_BLOBS),'complete original and later custody metadata inventory')
 data={}
 for key,blob in EXTRA_BLOBS.items():
  need(files[key]['git_blob']==blob,'exact historical metadata identity '+key)
  data[key]=owned_bytes(A,files[key],exact,need)
 base=json.loads(data['base140']);g=json.loads(data['original_gate'])
 later=json.loads(data['later_gate']);closure=json.loads(data['later_closure'])
 restored=json.loads(data['restoration']);p=P['providers'][EXTRA]
 b=base['providers'][EXTRA];e=b['evidence'];state=e['original_state']
 need(len(base['providers'])==140 and base['provider_count']==140,'complete literal140 source table')
 need(b['original_authority']=='checkpoint152-original-research-three-gates','original historical research qualification')
 for key in ('source','object'):
  need(norm(p[key])==norm(b[key])==norm(e[key])==norm(state[key])==norm(g[key]),'original exact historical '+key)
 need(norm(p['source'])==dict(bytes=28529,sha256='fa759e3d18f4b6d173cede2d8998c54ffdff72e85deb5ce46f92b4f23baeb674',git_blob='649185b0625d07ba282f6d14d43538ba9ce94b79'),'selected original Growing source')
 need(norm(p['object'])==dict(bytes=2721048,sha256='3e4857c4ddc5c81402edca3d43483a5b82ca5f580801c35ae81bbf7db9003da4',git_blob='1d7a7d3d4afe5f101849743ae5323ec6f24c7581'),'selected original Growing object metadata')
 need(p['imports']==b['imports']==['P196.Actual196FourteenSourceEighteenRestriction','P196.Actual196FourteenSourceNineReturnSlice02'],'literal original Growing imports')
 need(norm(e['gate'])==norm(state['native_gate'])==norm(files['original_gate']),'original gate referenced by the whole base140 row')
 need(state['native_status']==g['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT','original three stages accepted')
 need(g['module']==state['module']==EXTRA and len(g['stages'])==3,'exact historical target and stage count')
 need(g['endpoints']==state['public_theorems'] and len(g['endpoints'])==state['public_endpoints']==14,'fourteen original public endpoints')
 need(g['accepted_rebuilds']==0 and g['actual196_resolved'] is False,'original qualification does not claim a global result')
 need(g['inputs_unchanged'] is True and g['same_object_unchanged'] is True and e['same_object'] is True,'original source/object preservation')
 need(e['original_gate_count']==3 and e['historical_wall_seconds']==1210,'original three-stage resource qualification')
 need(e['fourth_gate_imputed'] is False and e['canonical_adoption_imputed'] is False and state['canonical_adoption']=='NOT_PERFORMED_IN_CHECKPOINT152','no fourth gate or canonical adoption imputed')
 names=['strict','official-replay','imported-axioms'];logs=['strict_log','replay_log','audit_log']
 need([s['name'] for s in g['stages']]==names and len(e['actions'])==3,'all three original action records retained')
 for i,(stage,key) in enumerate(zip(g['stages'],logs)):
  need(e['actions'][i]['original_action']==stage,'whole original historical action '+names[i])
  need(norm(e['actions'][i]['recovered_log'])==norm(stage['log_pin'])==norm(files[key]),'whole original historical log '+names[i])
  exact(data[key],stage['log_pin'])
  need(stage['status']=='PASS' and stage['exit_code']==0 and stage['wall_timeout'] is False,'original historical gate passed '+names[i])
  need(stage['limits']==dict(cpu_seconds=1200,wall_seconds=1210,address_space_bytes=8589934592,threads=1),'original historical gate limits '+names[i])
 need(g['stages'][0]['command'][-1].endswith('/'+EXTRA.replace('.','/')+'.lean'),'original strict source path')
 need(g['stages'][1]['command'][-1]==EXTRA and data['replay_log']==b'','original exact same-object replay and empty log')
 need(g['stages'][2]['command'][-1].endswith('/ImportedAudit.lean'),'original imported audit')
 need(g['strict_axioms']==g['imported_axioms'] and set(g['strict_axioms'])==set(g['endpoints']),'complete original axiom inventories agree')
 allowed=set(oldC['allowed_axioms'])
 need(all(set(v)<=allowed for v in g['strict_axioms'].values()),'only original permitted axioms')
 utility=W/'controls/reference_gate_utility.py'
 exact(utility.read_bytes(),C['utility'])
 spec=importlib.util.spec_from_file_location('eighteen_original_axiom_parser',utility)
 parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
 for key in ('strict_log','audit_log'):
  need(parser.audit_axioms(data[key].decode('utf-8'),g['endpoints'])==g['strict_axioms'],'whole original printed axiom log '+key)
 # The later gate is a different target; its inherited entries establish custody.
 need(later['module']=='P196.Actual196TwoFourteenPZeroAOneFiveNineEleven' and later['module']!=EXTRA,'later gate is custody, not the Growing original gate')
 suffix=EXTRA.replace('.','/')
 source_hits=[v for k,v in later['sources'].items() if k.endswith('/'+suffix+'.lean')]
 object_hits=[v for k,v in later['parent_objects'].items() if k.endswith('/'+suffix+'.olean')]
 need(len(source_hits)==len(object_hits)==1,'one exact Growing source/object in later custody')
 need(norm(source_hits[0])==norm(p['source']) and norm(object_hits[0])==norm(p['object']),'later inherited exact pair')
 closure_hits=[r for r in closure['rows'] if r['module']==EXTRA]
 need(len(closure_hits)==1,'one exact Growing row in later closure')
 cr=closure_hits[0]
 need(norm(cr['source'])==norm(p['source']) and norm(cr['object'])==norm(p['object']) and cr['imports']==p['imports'],'later closure exact source/object/import triple')
 need(cr['authority']=='closed_compact_defining_source','later custody label retained')
 authority=p['acceptance']['authority']
 need(p['acceptance']['status']=='EXISTING_ACCEPTED_IMPORT_ONLY' and p['acceptance']['native_invocations_this_recovery']==p['acceptance']['provider_replays_this_recovery']==0,'literal import-only provider status')
 need(authority['current_native_gate']==EXTRA_BLOBS['later_gate'] and authority['complete_closure']==EXTRA_BLOBS['later_closure'],'literal later authority pointers')
 need(p['custody_origin']['authority']['kind']=='literal_base140' and p['custody_origin']['authority']['key']==EXTRA and norm(p['custody_origin']['authority']['pin'])==norm(files['base140']),'literal base140 custody origin')
 need(restored['status']=='RESTORED_EXACT_SELECTED_PAIRS' and restored['pair_count']==8 and len(restored['rows'])==8,'complete actual bounded restoration report')
 need(restored['native_actions']==restored['accepted_provider_rebuilds']==restored['accepted_provider_replays']==0,'restoration performed no provider proof action')
 rr=[r for r in restored['rows'] if r['module']==EXTRA]
 need(len(rr)==1 and rr[0]['original_row']==p,'restoration preserves the whole frozen Growing row')
 for key in ('source','object'):
  need(norm(rr[0][key]['pin'])==norm(p[key]) and rr[0][key]['written'] is True,'actual restored exact '+key+' metadata')
 return dict(module=EXTRA,original_gate=files['original_gate'],original_stages=3,original_endpoints=14,later_gate_is_custody_only=True,object_reads=0)

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 O,oldC,oldP=inherited_context(C,W,exact,need)
 for key,blob in [('config',ORIGINAL_CONFIG),('providers',ORIGINAL_PROVIDERS),('helper',ORIGINAL_HELPER)]:
  need(C['inherited132']['files'][key]['git_blob']==blob,'literal original132 '+key)
 need(norm(C['utility'])==norm(oldC['utility']),'unchanged original gate utility')
 desc=C['selected125_plan']
 need(desc['relative_path']=='input/source_plan.selected.json' and desc['git_blob']==SELECTED_PLAN,'exact frozen125 source plan')
 plan=json.loads(owned_bytes(W,desc,exact,need))
 need(plan['accepted_provider_count']==125 and plan['pending_provider_count']==0 and plan['node_count']==126,'125 accepted providers, no pending parent, target126')
 need(P['providers']==plan['providers'] and len(P['providers'])==125 and len(oldP['providers'])==132,'all125 provider rows literal to frozen plan')
 common=set(P['providers'])&set(oldP['providers'])
 need(len(common)==124 and set(P['providers'])-set(oldP['providers'])=={EXTRA},'only one historical supplier added to literal124 subset')
 for n in sorted(common):need(P['providers'][n]==oldP['providers'][n],'whole original132 shared provider row '+n)
 for key in ('runtime','limits','allowed_axioms'):
  need(C[key]==oldC[key],'unchanged original runtime/resource policy '+key)
 expected={n:p for n,p in oldC['retained_acceptances'].items() if n in common}
 need(set(expected)=={'P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn'},'exact two scoped accepted suppliers')
 need(C['retained_acceptances']==expected,'two whole scoped acceptance descriptors retained; their paths resolve at inherited132.root')
 historical=dict(oldC['historical_boundaries']);historical['additional_historical']=39
 need(C['historical_boundaries']==historical,'84 plus39 historical and2 scoped providers; original three-stage/1210s qualification unchanged')
 # Read-only invocation on original C/P/W. The230 frozen metadata files contain
 # no object binaries. No omitted provider is staged or opened by this helper.
 with historical_modules(O):
  old=importlib.import_module('provider_authority')
  old.verify_provider_authority(oldC,oldP,O,Path(oldC['ram_stage']),L,K,exact,need,sha,pin)
 extra=verify_extra(C,P,W,oldC,exact,need)
 target=plan['target']
 need(target['module']==TARGET and target['status']=='SOURCE_ONLY_UNCOMPILED' and target['full_theorem_count']==3 and target['definition_count']==0,'frozen full3 uncompiled target')
 need(C['fixed_order']==[TARGET] and len(C['targets'])==1 and C['targets'][0]['module']==TARGET,'only the new full3 target can execute')
 current=C['targets'][0]
 for key in ('source','audit'):need(norm(current[key])==norm(target[key]),'unchanged target '+key)
 need(current['imports']==target['imports'] and norm(current['plan'])==norm(desc),'unchanged target imports and plan')
 graph={n:p['imports'] for n,p in P['providers'].items()};graph[TARGET]=target['imports']
 need(graph==plan['graph'] and set(graph)==set(P['providers'])|{TARGET},'exact metadata import graph')
 order=plan['topological_order'];need(len(order)==126 and set(order)==set(graph),'exact126-node topological inventory')
 index={n:i for i,n in enumerate(order)};standards=set();reachable=set()
 def visit(n):
  if n in reachable:return
  reachable.add(n)
  for dep in graph[n]:
   if dep.startswith('P196.'):
    need(dep in graph and index[dep]<index[n],'closed acyclic provider edge '+n+' -> '+dep)
    visit(dep)
   else:standards.add(dep)
 visit(TARGET)
 need(reachable==set(graph) and standards==set(plan['standard_runtime_roots'])=={'Lean','Std'},'minimal126-node graph with Lean/Std only')
 need(C['accepted_proof_replays']==0 and TARGET not in P['providers'],'no accepted supplier replay or target promoted')
 return dict(status='EXACT125_METADATA_AUTHORITY_QUALIFIED',providers=125,nodes=126,literal_original132_rows=124,historical_extra=extra,native_actions=0,object_reads=0)
