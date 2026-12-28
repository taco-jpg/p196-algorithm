"""Read-only hash inspection; never invokes an executable or accesses a provider."""
import hashlib,json,pathlib,stat
B=pathlib.Path(__file__).parent
G=pathlib.Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001/packet')
E=pathlib.Path('/workspace/scratch/root64-six-r98-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native')
POOL=pathlib.Path('/home/agent/uniform_six_native_prep_0001/accepted63_objects')
RT=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
def fp(p):
 h=hashlib.sha256();size=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b);size+=len(b)
 return {'bytes':size,'sha256':h.hexdigest(),'mode':stat.S_IMODE(p.stat().st_mode),'symlink':p.is_symlink()}
manifest=json.loads((G/'accepted_imports.json').read_text());runtime=json.loads((G/'runtime_manifest.json').read_text());run=json.loads((E/'evidence/run.json').read_text())
records=[]
for r in manifest['imports']:
 rel=r['module'].replace('.','/')+'.olean';p=POOL/rel;o=r['object'];v=fp(p) if p.exists() else None
 records.append({'module':r['module'],'path':str(p),'expected':{'bytes':o['bytes'],'sha256':o['sha256']},'actual':v,'match':v is not None and v['bytes']==o['bytes'] and v['sha256']==o['sha256'] and not v['symlink']})
std=[]
for r in runtime['files']:
 if r['type']=='file' and r['path'].startswith('runtime/toolchain/') and r['path'].endswith('.olean'):
  p=RT/'lean4'/r['path'][len('runtime/toolchain/'):];v=fp(p) if p.exists() else None
  std.append({'declared_path':r['path'],'local_path':str(p),'expected':{'bytes':r['bytes'],'sha256':r['sha256']},'actual':v,'match':v is not None and v['bytes']==r['bytes'] and v['sha256']==r['sha256']})
names=['runtime/toolchain/bin/lean','runtime/toolchain/lib/lean/libleanshared.so','runtime/toolchain/lib/lean/libleanshared_1.so','runtime/toolchain/lib/lean/libInit_shared.so','runtime/checker/.lake/build/bin/lean4checker']
tools=[]
for name in names:
 r=next(x for x in runtime['files'] if x['path']==name);p=RT/('lean4/'+name[len('runtime/toolchain/'):] if name.startswith('runtime/toolchain/') else name[len('runtime/'):]);v=fp(p) if p.exists() else None
 tools.append({'declared_path':name,'local_path':str(p),'expected':{'bytes':r['bytes'],'sha256':r['sha256']},'actual':v,'match':v is not None and v['bytes']==r['bytes'] and v['sha256']==r['sha256']})
log=E/'evidence/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.compile.log'
source=E/'lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean'
report={'schema':1,'status':'READ_ONLY_LOCAL_IMPORT_CACHE_ASSESSMENT','failed_native':{'head':run['source_commit'],'custody_commit':'879947394237d44ce884b52fbab95eaa5b18892e','run':52205806824,'job':161437915835,'stage':run['stages'][0],'log':{'file':str(log),**fp(log),'text':log.read_text()},'source':{'file':str(source),**fp(source)},'native_processes_started':run['native_processes_started'],'targets':run['targets'],'declared_hotspot':None},'accepted_objects':records,'standard_olean_files':std,'runtime_executables_and_Lean_libraries':tools,'summary':{'accepted_matches':sum(r['match'] for r in records),'accepted_total':len(records),'standard_olean_matches':sum(r['match'] for r in std),'standard_olean_total':len(std),'runtime_component_matches':sum(r['match'] for r in tools),'runtime_components':len(tools)},'full_runtime_restored':False,'qualification':'This checks exact imported project objects and all declared toolchain .olean files plus compiler/checker/Lean shared libraries. It does not assert restoration of the entire5145-entry runtime, host-library equality, import success, a declaration hotspot or endpoint acceptance. Previously retained runtime gaps remain unresolved.','execution':{'lean':0,'checker':0,'provider':0,'native':0,'downloads':0,'archive_extractions':0,'gate_mutations':0}}
(B/'EXISTING_IMPORT_CACHE_ASSESSMENT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report['summary']))
print(json.dumps({'standard_missing_or_changed':[r['declared_path'] for r in std if not r['match']],'accepted_missing_or_changed':[r['module'] for r in records if not r['match']],'runtime_missing_or_changed':[r['declared_path'] for r in tools if not r['match']]}))
