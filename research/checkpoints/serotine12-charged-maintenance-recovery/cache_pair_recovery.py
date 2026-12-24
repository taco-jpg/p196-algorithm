from pathlib import Path
import hashlib,json,os
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'serotine12-left20-literal/cache_pair_recovery'
out.mkdir(parents=True,exist_ok=True)
expected={'source': 'd8f55ef6f67a2104cd9cdf7c8f3286a7e28606f3e2711eb8bfc8ce59b360a488', 'object': '697551e977c51f9c8680b94ae0e86b6b8db2ad6c1be9637f2f9de58cb1e99545'}
paths={'source':root/'lean/P196/N76LiteralBridge/AlternatingTransport.lean','object':root/'lean/.lake/build/lib/lean/P196/N76LiteralBridge/AlternatingTransport.olean'}
record={'status':'NOT_RECOVERED','purpose':'Read-only exact pre-existing accepted pair recovery; no proof execution','native_invocations':0,'original_plan_sha256':'7a2cf0bd74646199f0dcc5698b8f8aedb7e1ef4dc3d5e905f1adbed162328c92','expected':expected,'observed':{}}
data={}
for kind,path in paths.items():
    if path.is_file() and not path.is_symlink():
        data[kind]=path.read_bytes()
        record['observed'][kind]={'sha256':hashlib.sha256(data[kind]).hexdigest(),'bytes':len(data[kind])}
record['matched']=all(record['observed'].get(k,{}).get('sha256')==v for k,v in expected.items())
if record['matched']:
    for kind,body in data.items():
        target=out/(kind+'.'+('lean' if kind=='source' else 'olean'))
        target.write_bytes(body)
        assert hashlib.sha256(target.read_bytes()).hexdigest()==expected[kind]
    record['status']='EXACT_ORIGINAL_PAIR_RECOVERED_NO_REPROOF'
(out/'receipt.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record))
