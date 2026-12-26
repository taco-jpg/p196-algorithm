"""Preserve the failed080 original and fix only its singleton-length proof."""
from pathlib import Path
import hashlib, json, re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
W=B/'phase32_nine_080716_60'
D=B/'root60/phase32_length_repair'
D.mkdir(parents=True,exist_ok=True)
source=W/'P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyTwoNineSources.lean'
old=source.read_text()
H=lambda data:hashlib.sha256(data).hexdigest()
assert H(old.encode())=='080716d1e588ad46b552a4ae652f5c1652c681c135e9fd543c383ef2443716e2'
before='[exitCarry M.reverse 0] [] 1 0 (by decide)'
after='[exitCarry M.reverse 0] [] 1 0 (by rfl)'
assert old.count(before)==1
new=old.replace(before,after)
assert new.replace(after,before)==old
headers=lambda text:[text[m.start():text.index(':= by',m.end())+2] for m in re.finditer(r'^(?:private )?theorem \w+',text,re.M)]
assert headers(new)==headers(old)
assert re.findall(r'^#print axioms (.+)$',old,re.M)==re.findall(r'^#print axioms (.+)$',new,re.M)
rp=list(W.glob('verification/*/*/receipt.json'))
assert len(rp)==1
receipt=json.loads(rp[0].read_text())
assert receipt['passed'] is False and len(receipt['steps'])==1 and receipt['steps'][0]['exit_code']==1
log=Path(receipt['steps'][0]['log'])
assert 'expected type must not contain free variables' in log.read_text()
files={'RootEightPhaseThirtyTwoNineSources.lean':new.encode(),'failed_source.lean.txt':old.encode(),'failed_receipt.json':rp[0].read_bytes(),'failed_compile.log':log.read_bytes()}
repair={'schema':'p196-observed-elaboration-repair/v1','module':'P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoNineSources','old_sha256':H(old.encode()),'new_sha256':H(new.encode()),'new_bytes':len(new.encode()),'old_bytes':len(old.encode()),'before':before,'after':after,'occurrences':1,'inverse_exact':True,'all_headers_exact':True,'all_audits_exact':True,'mathematical_change':False,'diagnostic':'The singleton-length proof was closed by decide even though its expected type mentioned M. The same equality is definitionally reflexive after list-length reduction; rfl retains all pads and carry expressions.','receipt_sha256':H(rp[0].read_bytes()),'compile_log_sha256':H(log.read_bytes()),'original_work':str(W),'original_started_utc':receipt['started_utc'],'original_compile_seconds':receipt['steps'][0]['seconds'],'original_accepted':False,'corrected_native_status':'NEVER_RUN','prior_full_peer_sha256':'a4e31d19962b3ad6268eef52b142a95712ecbbe23f4c1f57623ff646bdeb5145','prior_full_peer_commit':'e3a4708bdff2e1cba3ffd64fde114cb264e40d01','current_accepted_count':600}
files['repair.json']=(json.dumps(repair,indent=2)+'\n').encode()
rows=[]
for name,data in files.items():
 p=D/name;assert not p.exists();p.write_bytes(data)
 rows.append({'path':name,'content':data.decode(),'bytes':len(data),'sha256':H(data),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()})
(D/'publication_rows.json').write_text(json.dumps(rows)+'\n')
print(json.dumps(repair))
