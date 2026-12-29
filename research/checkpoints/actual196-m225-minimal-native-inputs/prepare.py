from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-m225-minimal-inputs');R=Path('/tmp/p196-accepted173-reuse-618');d=json.loads((P/'REVIEW_FIELDS.json').read_text());m=json.loads((R/'BASE_MANIFEST170.json').read_text());ps=json.loads((R/'PROVIDERS173.json').read_text())['providers'];m['providers']=[p for p in ps if p['module'] in d['modules']];assert len(m['providers'])==4
E=json.loads((R/'LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
for role in ['source','audit']:
 p=P/(role+'.lean');b=p.read_bytes();assert pin(b)==d[role];E['files'].append(pin(b)|{'path':str(p)})
S=(P/'source.lean').read_text();A=(P/'audit.lean').read_text();eps=[]
for e in d['endpoints']:
 n=e if isinstance(e,str) else e['name'];raw=re.search(r'^theorem '+n.rsplit('.',1)[1]+r'([\s\S]*?)\s*:=',S,re.M).group(1).rstrip();args=d['argument_order'][n];assert raw==d['raw_public_types'][n] and 'example'+raw+' :=' in A and n+' '+' '.join(args) in A;eps.append(dict(name=n,raw_type=raw,callers=args))
m['targets']=[dict(module=d['module'],kind='FIRST_NATIVE_CONTINUATION_OR_MEASURED_PROOF_REPAIR',source=d['source'],audit=d['audit'],endpoints=eps,source_commit='7ffa3b8a58149baec16961baf748b2587b958d00',independent_source_review=d['full_review']['commit'],review_blob=d['full_review']['git_blob'])]
m['continuation']='M225 only, exact4-provider transitive closure from accepted173; no accepted proof rebuild/replay.'
p=P/'LOCAL_EXTRA_INPUTS.json';p.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');m['local_extra_inputs']=pin(p.read_bytes())|{'path':str(p)}
p=P/'MANIFEST.json';p.write_text(json.dumps(m,indent=2,ensure_ascii=False)+'\n');r=dict(status='PASS',providers=4,endpoints=2,callers=14,manifest=pin(p.read_bytes()),accepted_rows_literal=True,accepted_proof_repetitions=0,local_terminal_lf_observation='LOCAL_OBSERVATION.json');(P/'PREP_RECEIPT.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
