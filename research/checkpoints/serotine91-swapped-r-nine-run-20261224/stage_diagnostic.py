from pathlib import Path
import hashlib,json,re,shutil,difflib
BASE=Path('/workspace/scratch/ab208c869d0b/research_cache/swapped_r_nine_run')
DIAG=BASE/'diagnostics'/'v0'
WORK=Path('/tmp/serotine-direct-swapped-r-diagnostic-v0/work')
ROOT_STAGE=BASE.parent/'frozen17_repair_diagnostic'/'work'
PREFIX_STAGE=BASE.parent/'local_native_recovery'/'prefix_r1_diagnostic'
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun'
DIRECT=['P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport','P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix']
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
DIAG.mkdir(parents=True,exist_ok=True);WORK.mkdir(parents=True,exist_ok=True)
old={};visiting=set()
def visit(mod):
 if mod in old:return
 assert mod not in visiting,mod
 visiting.add(mod);rel=Path(mod.replace('.','/'))
 choices=[ROOT_STAGE/rel.with_suffix('.lean'),PREFIX_STAGE/rel.with_suffix('.lean')]
 src=next((p for p in choices if p.exists()),None)
 assert src is not None,mod
 obj=src.with_suffix('.olean');assert obj.exists(),mod
 deps=[m for line in re.findall(r'^import\s+([^\n]+)',src.read_text(),re.M) for m in line.split() if m.startswith('P196.')]
 for dep in deps:visit(dep)
 row={'source_origin':str(src),'object_origin':str(obj),'imports':deps,'files':{}}
 for ext in ['.lean','.olean','.trace']:
  p=src.with_suffix(ext)
  if not p.exists():continue
  target=WORK/rel.with_suffix(ext);target.parent.mkdir(parents=True,exist_ok=True);wanted=pin(p)
  if target.exists():assert pin(target)==wanted,str(target)
  else:shutil.copyfile(p,target)
  assert pin(target)==wanted
  row['files'][ext]={'path':str(target),**wanted}
 old[mod]=row;visiting.remove(mod)
for mod in DIRECT:visit(mod)
assert old[DIRECT[0]]['files']['.lean']['sha256']=='550e532c608a97090444f0daf74e333a5f0d03680ebf220103a386f8a2251637'
assert old[DIRECT[0]]['files']['.olean']['sha256']=='2e84c58a6507d8f4166f3ea6b079b11b5cab68610533cf5d6e0b7dd8235ef8ff'
assert old[DIRECT[1]]['files']['.lean']['sha256']=='701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b'
assert old[DIRECT[1]]['files']['.olean']['sha256']=='e2a9fbaf04fc181db56b7e3803b1f54d35b94cb1bf91c35f1b1e2f631ba82e64'
historical=(BASE/'context/OrdinaryNinePrefix.lean.txt').read_text()
actual=(WORK/Path(DIRECT[1].replace('.','/')).with_suffix('.lean')).read_text()
def header(s):return s.split('theorem ordinary_nine_prefix_boundary\n',1)[1].split(' := by\n',1)[0]
assert header(historical)==header(actual)
(DIAG/'PREFIX_IMPLEMENTATION_DELTA.diff').write_text(''.join(difflib.unified_diff(historical.splitlines(True),actual.splitlines(True),fromfile='historical3812',tofile='accepted3782')))
src=BASE/'ElevenSixFourteenSwappedRNineRun.lean.txt'
assert pin(src)['sha256']=='f659d2b52821fd1d92f56bef97468db11e84217f2b25ca13ea01cb5944921f09'
target=WORK/Path(MODULE.replace('.','/')).with_suffix('.lean');target.parent.mkdir(parents=True,exist_ok=True)
if target.exists():assert pin(target)==pin(src)
else:shutil.copyfile(src,target)
audit=WORK/'ImportedAudit.lean'
if audit.exists():assert pin(audit)==pin(BASE/'ImportedAudit.lean.txt')
else:shutil.copyfile(BASE/'ImportedAudit.lean.txt',audit)
report={'status':'STAGED_ONLY_NO_COMPILER_EXECUTION','module':MODULE,'work':str(WORK),'source':{'path':str(target),**pin(target)},'audit':{'path':str(audit),**pin(audit)},'imports':old,'direct_imports':DIRECT,'prefix_public_header_exact':True,'runtime_full_manifest_verified':False,'old_compilations':0,'old_replays':0,'shared_runtime_modified':False}
(DIAG/'PREPARATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'imports':len(old),'copied_bytes':sum(x['bytes'] for r in old.values() for x in r['files'].values()),'source':pin(target),'audit':pin(audit),'prefix':old[DIRECT[1]]['files']}))
