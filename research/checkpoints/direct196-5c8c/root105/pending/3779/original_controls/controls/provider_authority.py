"""Read-only98 subset of the unchanged original99 authority; no proof execution."""
from pathlib import Path,PurePosixPath
import json

ANCHORS={
 'config':dict(bytes=79827,sha256='4034e397ca3f48047ee0576518696f50016cc2e698ccf432afdf0a435b34df01',git_blob='d2a264f0180995ceaae521d530c86b557bfec657'),
 'manifest':dict(bytes=71800,sha256='cf11eb24c1850592484939177f5b414487f3f2cfae6f25a1e42f3d272c490914',git_blob='745dd1912ab95799044f53f1538ed9f3298fbbfc'),
 'providers':dict(bytes=334437,sha256='08a79ae9e7b7da94c7d854ca9ffa406af50b4e72bc16cc1357da5a0f3cc45330',git_blob='171f6deb7c5063d97c006cdaaf5024c5ce49afcd'),
 'helper':dict(bytes=10938,sha256='092636f7874417f76a454e1c52671e139d3471f2309b8f02e800cc06018dca02',git_blob='3fa9701971946a74ec0e2c930ab2b6565538d94f'),
 'plan':dict(bytes=344166,sha256='9caea45810bb50518cfc8f8ba8828e8b7cc510d61e4e7e38488ec75a7839f705',git_blob='7b433575a50f31b8365a4e8f7702644db4baeb3a')}
TARGET='P196.Direct196Overflow.BThreeSevenSevenNineReturn'
UNUSED='P196.Direct196Overflow.BFifteenEightFamilyReturn'
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 def require(ok,message):
  need(bool(ok),message)
  if not ok:raise ValueError(message)
 def owned(root,relative):
  rel=PurePosixPath(relative)
  require(not rel.is_absolute() and '..' not in rel.parts and '\\' not in relative,'metadata relative path is unsafe')
  p=Path(root)
  for part in rel.parts:
   p=p/part;require(not p.is_symlink(),'metadata path contains a symlink')
  require(p.is_file() and p.resolve().is_relative_to(Path(root).resolve()),'metadata is absent or escapes its immutable root')
  require(p.suffix!='.olean','this helper never reads a provider object')
  return p
 authority=C['provider_authority'];old=Path(authority['original_root']);W=Path(W)
 require(old.is_absolute() and old.is_dir() and not old.is_symlink(),'original99 immutable root missing')
 require(authority['accepted_dependency_rebuilds']==authority['accepted_dependency_replays']==0,'provider proof action claimed')
 layout=dict(config='controls/config.json',manifest='controls/manifest.json',providers='input/providers.json',helper='controls/provider_authority.py')
 raw={}
 for key,relative in layout.items():
  require(normal(authority['original_'+key])==ANCHORS[key],'original99 anchor changed: '+key)
  raw[key]=owned(old,relative).read_bytes();exact(raw[key],ANCHORS[key])
 oldC=json.loads(raw['config']);oldP=json.loads(raw['providers']);manifest=json.loads(raw['manifest'])
 # Only explicit immutable authority references are read; no old stage/object is needed.
 frozen={r['relative_path']:r for r in manifest['files']}
 require(len(frozen)==len(manifest['files'])==270,'original99 frozen input set changed')
 ref=authority['original_reference_inventory'];refraw=owned(W,ref['relative_path']).read_bytes();exact(refraw,ref);references=json.loads(refraw)
 require(references['original_root']==str(old),'original reference root changed')
 expected_refs={r['relative_path']:normal(r) for r in oldC['authority_inputs']}
 for key in ('config','manifest','helper'):expected_refs[layout[key]]=ANCHORS[key]
 actual_refs={r['relative_path']:normal(r) for r in references['files']}
 require(len(actual_refs)==len(references['files']) and actual_refs==expected_refs,'complete original metadata reference inventory changed')
 for relative,row in actual_refs.items():
  if relative!='controls/manifest.json':require(relative in frozen and normal(frozen[relative])==row,'reference is not bound by the original manifest')
  exact(owned(old,relative).read_bytes(),row)
 for key in ('config','providers','helper'):
  require(normal(frozen[layout[key]])==ANCHORS[key],'original99 manifest anchor differs')
 planref=authority['selected_plan'];require(normal(planref)==ANCHORS['plan'],'selected98 source plan changed')
 planraw=owned(W,planref['relative_path']).read_bytes();exact(planraw,ANCHORS['plan']);plan=json.loads(planraw)
 require(len(oldP['providers'])==99 and len(P['providers'])==98,'99-to98 exact subset count changed')
 subset={n:r for n,r in oldP['providers'].items() if n!=UNUSED}
 require(P['providers']==subset==plan['providers'],'whole98 records are not the literal99 subset')
 require(set(oldP['providers'])-set(P['providers'])=={UNUSED},'unused provider removal changed')
 require(plan['provider_count']==98 and plan['graph_count']==99 and plan['target']['module']==TARGET,'selected source scope changed')
 for key in ('runtime','limits','allowed_axioms'):
  require(C[key]==P[key]==oldC[key]==oldP[key]==plan[key],'runtime or original qualification changed: '+key)
 require(C['original_runtime_manifest']==oldC['original_runtime_manifest'] and C['runtime_paths']==oldC['runtime_paths'],'original runtime provenance changed')
 require(C['runtime_manifest']==oldC['runtime_manifest'] and C['runtime_report']==oldC['runtime_report'],'original runtime report/manifest record changed')
 expected_history=dict(oldC['historical_boundaries'],additional_scoped_parents=1)
 require(C['historical_boundaries']==expected_history,'98 historical qualification changed')
 require(C['retained_acceptances']=={'P196.Direct196Overflow.BSixFourteenFourteenReturn':oldC['retained_acceptances']['P196.Direct196Overflow.BSixFourteenFourteenReturn']},'retained61414 descriptor differs from immutable original99 record')
 namespace={'__name__':'p196_literal_original99_for_3779','__file__':str(old/layout['helper'])}
 exec(compile(raw['helper'],namespace['__file__'],'exec'),namespace)
 old_result=namespace['verify_provider_authority'](oldC,oldP,old,R,L,K,exact,need,sha,pin)
 require(old_result['status']=='EXACT_ORIGINAL_97_PLUS_TWO_ACCEPTANCES_VERIFIED_READ_ONLY' and old_result['providers']==99,'literal original99 authority did not complete')
 require(old_result['native_actions']==old_result['provider_object_reads']==old_result['accepted_rebuilds']==old_result['accepted_replays']==0,'original helper proof/object boundary changed')
 require(len(C['targets'])==1 and C['targets'][0]['module']==TARGET,'target order changed')
 target=C['targets'][0]
 for key in ('source','audit'):require(normal(target[key])==normal(plan['target'][key]),'target '+key+' differs from frozen source plan')
 require(target['imports']==plan['target']['imports'],'target imports changed')
 graph={n:r['imports'] for n,r in P['providers'].items()};graph[TARGET]=target['imports']
 require(graph==plan['graph'],'exact source graph changed')
 reached=set();roots=set()
 def visit(n):
  if n in ('Lean','Std'):roots.add(n);return
  if n in reached:return
  require(n in graph,'missing dependency '+n);reached.add(n)
  for dep in graph[n]:visit(dep)
 visit(TARGET)
 require(reached==set(graph) and len(reached)==99 and UNUSED not in reached,'98-provider closure is not minimal')
 require(roots=={'Std'},'unexpected external source root')
 order=plan['topological_order'];seen=set()
 for n in order:
  require(n not in seen and all(d in seen or d in ('Std','Lean') for d in graph[n]),'topological source order changed');seen.add(n)
 require(order==P['topological_order']+[TARGET] and seen==reached,'complete provider order changed')
 return dict(status='EXACT_LITERAL98_SUBSET_OF_ORIGINAL99_VERIFIED_READ_ONLY',providers=98,graph_count=99,unused_provider=UNUSED,original_reference_file_count=len(actual_refs),original99_authority=old_result,native_actions=0,provider_object_reads=0,accepted_rebuilds=0,accepted_replays=0)
