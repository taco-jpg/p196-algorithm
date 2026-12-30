from pathlib import Path
import hashlib,json,subprocess,tarfile,time
BASE=Path('/workspace/scratch/494839441414')
ROOT=Path(__file__).resolve().parent
PLAN=json.loads((ROOT/'PLAN.json').read_text())
assert not (ROOT/'EXTRACTION.json').exists() and not (ROOT/'ENTERED.json').exists()
(ROOT/'ENTERED.json').write_text(json.dumps({'source_invocations':0,'old_native_replays':0,'status':'COPY_ONLY_ENTERED'},indent=2)+'\n')
start=time.monotonic();p=BASE/PLAN['inner']['path']
assert p.stat().st_size==PLAN['inner']['bytes']
assert hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==PLAN['inner']['sha256']
expected=PLAN['files'];found={}
proc=subprocess.Popen(['zstd','-q','-d','-c',str(p)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
with tarfile.open(fileobj=proc.stdout,mode='r|') as tar:
 for m in tar:
  key=m.name.removeprefix('./')
  if key not in expected:continue
  assert key not in found and m.isfile()
  e=expected[key];assert m.size==e['bytes']
  data=tar.extractfile(m).read();assert hashlib.sha256(data).hexdigest()==e['sha256']
  q=ROOT/'extracted'/key;q.parent.mkdir(parents=True,exist_ok=True)
  with q.open('xb') as f:f.write(data)
  found[key]={'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'local':str(q.relative_to(ROOT))}
proc.stdout.close();err=proc.stderr.read();code=proc.wait(timeout=15)
assert code==0,(code,err.decode());assert set(found)==set(expected)
ledger=json.loads((ROOT/'extracted'/PLAN['ledger']).read_text())
receipt={'schema':'P196_COPY_ONLY_OUTER53_EXTRACTION_V1','status':'EXACT_ORIGINAL_MEMBERS_EXTRACTED_NOT_REPLAYED','original_run':PLAN['original_run'],'cache_manifest':PLAN['cache_manifest'],'source_invocations':0,'old_native_replays':0,'files':found,'elapsed_seconds':time.monotonic()-start,'ledger_type':type(ledger).__name__,'ledger_keys':list(ledger)[:15]}
(ROOT/'EXTRACTION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='files'},indent=2))
for key,val in ledger.items():
 if 'OuterSecond53' in key or 'OuterThird51Finite' in key:print(json.dumps({'ledger_key':key,'entry':val})[:6000])
