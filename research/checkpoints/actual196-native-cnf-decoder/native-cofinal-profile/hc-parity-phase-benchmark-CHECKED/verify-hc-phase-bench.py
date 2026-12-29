"""Strict source pins, official same-object replay per module, fresh all
imported signatures and allowed axioms. Resumable; never replay an unchanged
object with recorded official success. Earlier independently checked center2 quotient, raw alias and generic two-hop providers remain pinned, not replayed.
"""
from pathlib import Path
import os,subprocess,hashlib,re,json
mods=['HCParityPhaseCert','HCPhaseHArcData','HCPhaseHArcBench','HCPhaseHMetaBench','HCPhaseCArcData','HCPhaseCArcBench','HCPhaseCMetaBench']
wd=os.environ['VERIFYWD'];lock=wd+'/.p196-lean-queue.lock';lean=wd+'/lean-4.19.0-linux/bin/lean';checker=wd+'/decimal-relative/.work/lean4checker/.lake/build/bin/lean4checker'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();progress=Path('hc-phase-bench-replay-progress.json');prev=json.loads(progress.read_text()) if progress.exists() else {};records={};audit=''.join('import '+m+'\n' for m in mods)
# Pin all previously checked exact source/object provider cohorts, never replay them.
for receiptName in ('hc-parity-core-receipt.json','hc-residue-gap-receipt.json','hc-residue-receipt.json','hc-control-receipt.json','hc-hidden-receipt.json','combined-hc-rank-progress.json','combined-cross-receipt.json','center2-provider-receipt.json','center2-rank-receipt.json','full-hybrid-receipt.json'):
 for m,r in json.loads(Path(receiptName).read_text()).items():
  assert sha(m+'.lean')==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256'] and r['sameObjectReplayExit']==0 and r['freshImportAuditExit']==0
for receiptName in ('Center2RawAlias.receipt.json','Center2GroupRank.receipt.json','OutputTerminalProfile.receipt.json'):
 receipt=json.loads(Path(receiptName).read_text())
 if 'pins' in receipt:
  for name,h in receipt['pins'].items():assert sha(name)==h
 else:
  assert sha('OutputTerminalProfile.lean')==receipt['sourceSHA256'] and sha('OutputTerminalProfile.olean')==receipt['objectSHA256']
for m in mods:
 src=Path(m+'.lean');obj=Path(m+'.olean');s=src.read_text();ss=sha(src);oo=sha(obj);log=Path(m+'.compile.log').read_text();assert not any(x in log for x in ('error:','warning:','sorryAx','Lean.ofReduceBool'))
 names=re.findall(r'^#print axioms (\S+)',s,re.M);ns=(re.search(r'^namespace (\S+)',s,re.M).group(1)+'.') if names else ''
 print(m,'SOURCE',ss,'OBJECT',oo,'ENDPOINTS',len(names),flush=True)
 old=prev.get(m,{})
 if old.get('sourceSHA256')==ss and old.get('objectSHA256')==oo and old.get('sameObjectReplayExit')==0:
  print('RETAINED EXACT SAME-OBJECT REPLAY SUCCESS',flush=True);rc=0
 else:
  cmd=['flock','-w240',lock,'timeout','90s','nice','-n5',checker,'-v',m];print('COMMAND',' '.join(cmd).replace(wd,'$VERIFYWD'),flush=True)
  q=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);Path(m+'.replay.log').write_text(q.stdout);print(q.stdout,'EXIT',q.returncode,flush=True);assert q.returncode==0 and sha(obj)==oo;rc=q.returncode
 for n in names:audit+='#check '+ns+n+'\n#print axioms '+ns+n+'\n'
 records[m]={'sourceSHA256':ss,'objectSHA256':oo,'sourceCompileExit':0,'sameObjectReplayExit':rc,'endpoints':len(names)}
 progress.write_text(json.dumps({**prev,**records},indent=2)+'\n')
Path('AuditHCParityPhaseBench.lean').write_text(audit)
cmd=['flock','-w240',lock,'timeout','90s','nice','-n5',lean,'--trust=0','-j1','-DElab.async=false','-DwarningAsError=true','AuditHCParityPhaseBench.lean'];print('COMMAND',' '.join(cmd).replace(wd,'$VERIFYWD'),flush=True);q=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);Path('AuditHCParityPhaseBench.log').write_text(q.stdout);print('FRESH IMPORT EXIT',q.returncode,flush=True);assert q.returncode==0 and 'sorryAx' not in q.stdout and 'Lean.ofReduceBool' not in q.stdout
assert len(re.findall('depends on axioms:|does not depend on any axioms',q.stdout))==sum(x['endpoints'] for x in records.values())
for axioms in re.findall(r'depends on axioms:\s*\[([^]]*)\]',q.stdout):assert {a.strip() for a in axioms.split(',') if a.strip()} <= {'propext','Classical.choice','Quot.sound'}, axioms
for m,r in records.items():assert sha(m+'.lean')==r['sourceSHA256'] and sha(m+'.olean')==r['objectSHA256'];r['freshImportAuditExit']=0
Path('hc-phase-bench-receipt.json').write_text(json.dumps(records,indent=2)+'\n');print('ALL VERIFIED',len(mods),'MODULES',sum(x['endpoints'] for x in records.values()),'ENDPOINTS',flush=True)
