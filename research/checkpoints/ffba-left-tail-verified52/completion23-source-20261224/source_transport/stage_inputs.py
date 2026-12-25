"""Recover exact source/evidence bytes only; no external processes or proof calls."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
payload=json.loads((HERE/'recovered_inputs.json').read_bytes())
def put(rel,b):
 p=HERE/'inputs'/rel
 assert '..' not in Path(rel).parts and not Path(rel).is_absolute()
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 assert p.read_bytes()==b
for f in payload['files']:
 b=f['text'].encode();assert sha(b)==f['sha256'] and len(b)==f['bytes'],f['path'];put(f['path'],b)
for extra in ['relay_inputs.json','zero_relay_inputs.json']:
 for f in json.loads((HERE/extra).read_bytes())['files']:
  b=f['text'].encode();assert sha(b)==f['sha256'] and len(b)==f['bytes'];put(f['path'],b)
hist=json.loads((HERE/'fifth_four_static_history.json').read_bytes())
before=hist['original'];b=before['text'].encode();assert sha(b)==before['sha256'];put('fifth_four_static_history/source.201240f5.lean.txt',b)
for name in ['manifest','repair']:put('fifth_four_static_history/'+name+'.json',(json.dumps(hist[name],indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode())
put('context/completion22_gate.json',payload['gate22'].encode())
put('context/root94d_additions_manifest.json',payload['additions_manifest'].encode())
put('context/tail_ee08_publication_manifest.json',payload['tail_publication_manifest'].encode())
root=json.loads((HERE/'inputs/tail_ee08/root_three_repairs/complete_source_and_failure_evidence.json').read_bytes())
for name,items in root['original_artifact_records'].items():
 for fn,s in items.items():put('failures22/'+name+'/'+fn,s.encode())
for fn,s in root['successors'].items():put('root_repairs_full/'+fn,s.encode())
ten=json.loads((HERE/'inputs/tail_ee08/ten_ten_bounded/complete_source_and_failure_evidence.json').read_bytes())
for fn,s in ten.items():put('ten_ten_bounded/'+fn,s.encode())
for fn in ['source.lean','receipt.json','compile.log']:
 put('failures22/RootEightPhaseFiveTenTenArithmetic/'+fn,ten['history_1805b39f/'+fn].encode())
 put('failures22/RootEightClosingSixSeventeenSeventh/'+fn,(HERE/'inputs/tail_ee08/seventeen_seventh/history'/fn).read_bytes())
for name,pin in [('accepted337_core.json','bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77'),('completion22_original_bindings.json','6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866')]:
 b=(Path('/dev/shm/p196_accepted337_intake_preparation/recovered_increment')/name).read_bytes();assert sha(b)==pin;put('context/'+name,b)
gate=json.loads(payload['gate22'])
old=HERE.parent/'completion22_source_preparation/frozen'
oldrows={x['module']:x for x in json.loads((old/'manifest.json').read_bytes())['targets']}
for r in gate['targets']:
 if r['status']!='FAILED_NOT_ACCEPTED':continue
 name=r['module'].split('.')[-1];p=HERE/'inputs/failures22'/name
 rb=(p/'receipt.json').read_bytes();assert sha(rb)==r['builder_receipt_sha256'];receipt=json.loads(rb)
 sb=(p/'source.lean').read_bytes();assert sha(sb)==receipt['source_sha256']==oldrows[r['module']]['source_sha256']
 assert sb==(old/oldrows[r['module']]['source_path']).read_bytes() and receipt['passed'] is False
 step=next(s for s in receipt['steps'] if s['name']=='compile');assert sha((p/'compile.log').read_bytes())==step['log_sha256']
print(json.dumps({'status':'PASS_DATA_ONLY_RECOVERY','fetched_files':len(payload['files']),'original_failed_sources_receipts_logs':5,'compiler_calls':0,'checker_calls':0,'queries':0}))
