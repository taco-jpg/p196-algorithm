from pathlib import Path
import json,hashlib,re
P=Path('/tmp/p196-root95-unrun-four-inputs');B=Path('/tmp/p196-root95-173-queue-inputs/MANIFEST.json')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert pin(B.read_bytes())['git_blob']=='9bf20991f858ca264c5954f16fbb49806046636f'
M=json.loads(B.read_text());original=M['targets'];M['targets']=original[2:]
assert len(M['targets'])==4
known={x['module'] for x in M['providers']};E=json.loads(Path(M['local_extra_inputs']['path']).read_text());table={x['git_blob']:x['path'] for x in E['files']}
for t in M['targets']:
    assert t['module'] not in known
    for role in ['source','audit']:
        b=Path(table[t[role]['git_blob']]).read_bytes();assert pin(b)==t[role]
    s=Path(table[t['source']['git_blob']]).read_text()
    assert all(n in known or n in ['Lean','Init','Std'] for n in re.findall(r'^import (\S+)',s,re.M))
M['continuation']='Exact four NOT_RUN targets from frozen9f290e18 after acceptedM222 and failedM223. No changed source/audit/review/provider/map, no accepted proof selected. M223 failed at the two apply-finish goal-order sites and is repaired separately.'
M['prior_accepted_targets_selected_again']=0
p=P/'MANIFEST.json';p.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
r=dict(status='PASS',base_commit='9f290e1842d7e63e8a976db77426f79d9be7a367',base_manifest=pin(B.read_bytes()),manifest=pin(p.read_bytes()),targets=M['targets'],providers=173,original_targets_selected_without_modification=True,independent_of_failed_M223=True,accepted_replays=0,new_compiler_invocations=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status='PASS',manifest=r['manifest'],targets=[t['module'] for t in M['targets']],endpoints=sum(len(t['endpoints']) for t in M['targets']),callers=sum(len(e['callers']) for t in M['targets'] for e in t['endpoints']))))
