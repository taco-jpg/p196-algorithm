"""Adopt a completed independent review before selecting optional new sources."""
from pathlib import Path
import argparse,hashlib,json,re,importlib.util,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; PROV=HERE.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
a=argparse.ArgumentParser();a.add_argument('--review',required=True);a.add_argument('--sha256',required=True);args=a.parse_args()
review=Path(args.review);assert sha(review)==args.sha256
j=json.loads(review.read_bytes());assert any(str(j.get(k,'')).startswith('PASS') for k in ['status','verdict'])
for pin in ['6375ac8ce77538139e4dfaf3c1e533ceb4f954d1c08c111907518a84f96fa727','5ae3b10fdcfa3d19fd7bc4d1201ca326c560a64a166364294f83f74823306c65']:
    assert pin in review.read_text(),('Review does not bind exact optional source',pin)
folder=PROV/'j17_phase_eight_nine_prefix_candidate';m=json.loads((folder/'manifest.json').read_bytes())
rows=[]
for r in m['modules']:
    path=folder/r['path'];assert sha(path)==r['sha256'] and len(path.read_bytes())==r['bytes']
    rows.append({'module':r['module'],'source_path':str(path),'source_sha256':r['sha256'],'endpoints':r['endpoints'],
        'reviews':[{'path':str(review),'sha256':args.sha256}],
        'scope':'new_generic_and_same_Q_j17_phase8_phase10_full_prefix',
        'origin':{'commit':'07d6caf2b8819f0f7e63c21592c0edbc95996f81','local_packet':str(folder),
            'source_file':r['path'],'manifest_sha256':sha(folder/'manifest.json')}})
root=PROV/'completion24_root_preparation/j18_late_prefix';p=root/'RootEightClosingSixEighteenLatePrefix.lean'
rp=PROV/'j18_late_prefix_static_review_c937e83f/review.json'
assert sha(p)=='c937e83fda7fa071b9f09188b3099765f54de89e461bcf89bd757b25c8e30f07'
assert sha(rp)=='7b7c64ef01c4c16ba1ad214c81f5b713e8c750cd25548769094bb0b2c0f684d1'
r=json.loads(rp.read_bytes());assert r['verdict'].startswith('PASS')
rows.append({'module':'P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenLatePrefix',
    'source_path':str(p),'source_sha256':sha(p),'endpoints':r['endpoints'],
    'reviews':[{'path':str(rp),'sha256':sha(rp)}],
    'scope':'new_same_Q_j18_phase8_phase10_full_prefix',
    'origin':{'local_packet':str(root),'source_file':p.name,'manifest_sha256':sha(root/'manifest.json'),
        'original_reviewed_dependency_a32':'Preserved original BLOCKED source; reviewed faf5 proof-only successor selected separately with exact unchanged headers.'}})
lineage=[]
bindings=review.parent/'dependency_bindings.json'
assert sha(bindings)==j['dependency_bindings_sha256']
lineage.append({'path':str(bindings),'archive_path':'j17_phase8_phase10/dependency_bindings.json','sha256':sha(bindings)})
for path,rel in [(folder/'manifest.json','j17_phase8_phase10/manifest.json'),(folder/'registry.json','j17_phase8_phase10/registry.json'),(root/'manifest.json','j18_phase8_phase10/manifest.json')]:
    lineage.append({'path':str(path),'archive_path':rel,'sha256':sha(path)})
(HERE/'optional_reviewed_sources.json').write_bytes(enc({'schema':'p196-completion24-optional-reviewed-source-selection/v1','targets':rows,'lineage_files':lineage,'compiler_calls':0,'checker_calls':0,'queries':0}))
print(json.dumps({'optional_modules':len(rows),'endpoint_audits':sum(len(r['endpoints']) for r in rows),'proof_calls':0},indent=2))
