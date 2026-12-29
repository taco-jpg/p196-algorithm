"""Source-pinned serial shard verification. Never reuse changed or failed object.
Previously successful isolated compile benchmarks are explicitly listed only after observed exit 0.
All source hashes from immutable source-only checkpoint; fresh per-shard import audit.
"""
from pathlib import Path
import os,sys,subprocess,hashlib,re,json
name,*mods=sys.argv[1:]
assert name and mods
manifest=json.loads(Path('hc-phase-arc-source-manifest.json').read_text())
assert len(set(mods))==len(mods) and set(mods)<=set(manifest['modules'])
wd=os.environ['VERIFYWD']; lock=wd+'/.p196-lean-queue.lock'; lean=wd+'/lean-4.19.0-linux/bin/lean'; checker=wd+'/decimal-relative/.work/lean4checker/.lake/build/bin/lean4checker'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
globalPath=Path('hc-phase-arc-progress.json')
prev=json.loads(globalPath.read_text()) if globalPath.exists() else {}
benchPath=Path('hc-phase-arc-benchmark-pins.json')
bench=json.loads(benchPath.read_text()) if benchPath.exists() else {}
for receiptName in ('hc-phase-bench-receipt.json','hc-parity-core-receipt.json','hc-residue-gap-receipt.json','combined-hc-rank-progress.json','combined-cross-receipt.json','center2-provider-receipt.json','center2-rank-receipt.json','full-hybrid-receipt.json'):
 for m,r in json.loads(Path(receiptName).read_text()).items():
  assert sha(m+'.lean')==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256'] and r['sameObjectReplayExit']==0 and r['freshImportAuditExit']==0
for receiptName in ('Center2RawAlias.receipt.json','Center2GroupRank.receipt.json','OutputTerminalProfile.receipt.json'):
 receipt=json.loads(Path(receiptName).read_text())
 if 'pins' in receipt:
  for n,h in receipt['pins'].items():assert sha(n)==h
 else:
  assert sha('OutputTerminalProfile.lean')==receipt['sourceSHA256'] and sha('OutputTerminalProfile.olean')==receipt['objectSHA256']
for m,r in prev.items():
 assert sha(m+'.lean')==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256']
# Verify source and all generator data pins; no stale source custody.
for m in mods:assert sha(m+'.lean')==manifest['records'][m]['sourceSHA256'],m
for n,h in manifest['extraHashes'].items(): assert sha(n)==h,n
audit=''.join('import '+m+'\n' for m in mods)
records={}
def run(args,log):
 print('COMMAND',' '.join(args).replace(wd,'$VERIFYWD'),flush=True)
 cmd=['flock','-w240',lock,'timeout','90s','nice','-n5']+args
 q=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 Path(log).write_text(q.stdout)
 print('EXIT',q.returncode,flush=True)
 if q.returncode:
  print(q.stdout[-10000:],flush=True)
  raise SystemExit(q.returncode)
 assert not any(x in q.stdout for x in ('error:','warning:','sorryAx','Lean.ofReduceBool'))
 return q.stdout
def runpair(m):
 # One fair slot for exactly one module, never a lock across a shard.
 shell = """set -eu
 lean="$1"; checker="$2"; m="$3"
 timeout 90s nice -n5 "$lean" --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.compile.log" 2>&1
 before=$(sha256sum "$m.olean")
 echo SOURCE_OBJECT_PIN "$before"
 echo SOURCE_COMPILE_EXIT_0
 timeout 90s nice -n5 "$checker" -v "$m" > "$m.replay.log" 2>&1
 after=$(sha256sum "$m.olean")
 test "$before" = "$after"
 echo REPLAY_OBJECT_PIN "$after"
 echo SAME_OBJECT_REPLAY_EXIT_0"""
 print('PAIRED ONE-MODULE SLOT',m,flush=True)
 q=subprocess.run(['flock','-w240',lock,'timeout','180s','bash','-c',shell,'--',lean,checker,m],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(q.stdout,'EXIT',q.returncode,flush=True)
 assert 'SOURCE_COMPILE_EXIT_0' in q.stdout or q.returncode!=0
 if q.returncode:
  for f in (m+'.compile.log',m+'.replay.log'):
   if Path(f).exists():print(f,Path(f).read_text()[-10000:],flush=True)
  raise SystemExit(q.returncode)
 assert 'SAME_OBJECT_REPLAY_EXIT_0' in q.stdout
 for f in (m+'.compile.log',m+'.replay.log'):
  assert not any(x in Path(f).read_text() for x in ('error:','warning:','sorryAx','Lean.ofReduceBool'))
for m in mods:
 ss=sha(m+'.lean'); src=Path(m+'.lean').read_text(); names=re.findall(r'^#print axioms (\S+)',src,re.M)
 assert len(names)==manifest['records'][m]['endpoints']
 ns=(re.search(r'^namespace (\S+)',src,re.M).group(1)+'.') if names else ''
 r=prev.get(m) or bench.get(m)
 if r:
  assert ss==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256'] and r['sourceCompileExit']==0
  assert not any(x in Path(m+'.compile.log').read_text() for x in ('error:','warning:','sorryAx','Lean.ofReduceBool'))
  print('RETAINED SOURCE COMPILE',m,flush=True)
 else:
  runpair(m)
 oo=sha(m+'.olean')
 r={'sourceSHA256':ss,'objectSHA256':oo,'sourceCompileExit':0,'endpoints':len(names),'sameObjectReplayExit':0 if not r else prev.get(m,{}).get('sameObjectReplayExit')}
 prev[m]=r;globalPath.write_text(json.dumps(prev,indent=2)+'\n')
 if r['sameObjectReplayExit']!=0:
  run([checker,'-v',m],m+'.replay.log')
  assert sha(m+'.olean')==oo
  r['sameObjectReplayExit']=0;globalPath.write_text(json.dumps(prev,indent=2)+'\n')
 else: print('RETAINED EXACT REPLAY',m,flush=True)
 for n in names:audit+='#check '+ns+n+'\n#print axioms '+ns+n+'\n'
 records[m]=r
auditFile='AuditHCPhaseArcShard'+name+'.lean';Path(auditFile).write_text(audit)
out=run([lean,'--trust=0','-j1','-DElab.async=false','-DwarningAsError=true',auditFile],'AuditHCPhaseArcShard'+name+'.log')
assert len(re.findall('depends on axioms:|does not depend on any axioms',out))==sum(r['endpoints'] for r in records.values())
for axs in re.findall(r'depends on axioms:\s*\[([^]]*)\]',out):assert {a.strip() for a in axs.split(',') if a.strip()}<={'propext','Classical.choice','Quot.sound'}
for m,r in records.items():
 assert sha(m+'.lean')==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256']
 r['freshImportAuditExit']=0
globalPath.write_text(json.dumps(prev,indent=2)+'\n')
Path('hc-phase-arc-shard-'+name+'-receipt.json').write_text(json.dumps(records,indent=2)+'\n')
print('SHARD VERIFIED',name,len(mods),'MODULES',sum(r['endpoints'] for r in records.values()),'ENDPOINTS',flush=True)
