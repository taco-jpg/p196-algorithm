from pathlib import Path
import json,hashlib,re
ROOT=Path('/workspace/scratch/ffba608bf883')
OUT=ROOT/'provenance/phase14_second_pullback_static_review_8ef2_d804';OUT.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
corepath=Path('/tmp/p196_completion26_root_static_checkout/research/checkpoints/ffba-left-tail-verified52/accepted380-intake-controls-20261224/accepted380_core.json')
cb=corepath.read_bytes();assert sha(cb)=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
pairs={r['module']:r for r in json.loads(cb)['pairs']}
rows=[
('RootEightPhaseFourteenSecondPullback',Path('/tmp/p196_phase14_second_pullback_candidate/RootEightPhaseFourteenSecondPullback.lean'),'8ef2fedf9d271c941b628f5fb257738900e09c8332183995c239d570bcd6c709','NEW_SOURCE_ONLY'),
('RootEightPhaseFifteenFourteenSecondPhysical',Path('/tmp/p196_phase14_second_pullback_candidate/RootEightPhaseFifteenFourteenSecondPhysical.lean'),'d8041115483797617f0d8327b018636ba44fa763ba7d4c4d76c98f919b558168','NEW_SOURCE_ONLY'),
('RootEightPhaseFifteenNineteenHeadPhysical',Path('/tmp/p196_phase15_nineteen_head_coupling_candidate/RootEightPhaseFifteenNineteenHeadPhysical.lean'),'ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90','PENDING_REVIEWED'),
('RootEightPhaseFourteenPrefix',ROOT/'provenance/phase14_phase16_preventive_normalization_063d_f4e0/RootEightPhaseFourteenPrefix.lean','063d65b53644fe57fe41b0aa98fea59dca58783e482e2a7a20ded17f2c5472e4','ACCEPTED380'),
('RootEightPhaseFourteenEnds',Path('/tmp/p196_completion25_root_repairs/RootEightPhaseFourteenEnds.lean'),'10a5b3ff8d32a7f305353e9406da0ee63eda2910f41b2ce311c1263ebe8a0399','PENDING_REVIEWED_REPAIR'),
('RootEightPhaseSixteenPhysical',ROOT/'provenance/phase14_phase16_preventive_normalization_063d_f4e0/RootEightPhaseSixteenPhysical.lean','f4e079853cd3013b0646cc0761e96f8ae3e1a7e3ce9113e04b19f363d5948c8e','PENDING'),
('RootEightPhaseTwelvePhysical',ROOT/'provenance/phase12_thirteen_prefix_candidate/RootEightPhaseTwelvePhysical.lean','e287c10800a2315ee62343a1ea27f8fbf59322c25b89cc90149d52ad263477bb','ACCEPTED380')
]
bindings=[]
for name,path,pin,status in rows:
 b=path.read_bytes();assert sha(b)==pin,(name,sha(b));rel='sources/'+name+'.lean'
 (OUT/rel).parent.mkdir(exist_ok=True);(OUT/rel).write_bytes(b)
 module='P196.UniformCapLeftTailDynamics.'+name
 row={'module':module,'source_sha256':pin,'source_bytes':len(b),'imports':re.findall(r'^import (\S+)$',b.decode(),re.M),'status':status,'snapshot':rel}
 if status=='ACCEPTED380':assert pairs[module]['source_sha256']==pin;row['accepted_tuple']=pairs[module]
 bindings.append(row)
for name in ['NeutralRunInverse','Core']:
 relpath={'NeutralRunInverse':'P196/N152CarrySeparation/NeutralRunInverse.lean.txt','Core':'P196/UniformCapGluing/Core.lean.txt'}[name]
 p=ROOT/'provenance/phase27_thirty_raw_static_review_759a/accepted_api_sources'/relpath
 module=relpath[:-9].replace('/','.')
 b=p.read_bytes();assert pairs[module]['source_sha256']==sha(b)
 dst=OUT/'accepted_api'/p.name;dst.parent.mkdir(exist_ok=True);dst.write_bytes(b)
 bindings.append({'module':module,'source_sha256':sha(b),'source_bytes':len(b),'status':'ACCEPTED380','accepted_tuple':pairs[module],'snapshot':str(dst.relative_to(OUT))})
manifest=Path('/tmp/p196_phase14_second_pullback_candidate/manifest.json').read_bytes()
assert sha(manifest)=='e76b0dbf5e271cd5fe4d17fa9c9e3c9313eb88389c9c8ebecfc5988af11d7228'
(OUT/'author_manifest.json').write_bytes(manifest)
for r in json.loads(manifest)['modules']:
 s=(OUT/'sources'/r['source_path']).read_bytes();assert sha(s)==r['source_sha256'] and len(s)==r['source_bytes']
 assert re.findall(r'^import (\S+)$',s.decode(),re.M)==r['imports']
 expected=[e.split('.')[-1] for e in r['endpoints']]
 assert re.findall(r'^theorem (\w+)',s.decode(),re.M)==expected
 assert re.findall(r'^#print axioms (\w+)',s.decode(),re.M)==expected
 assert not re.search(r'\b(sorry|admit|unsafe|native_decide|conv_lhs|by_contra)\b',s.decode())
reviews=[
(ROOT/'provenance/phase15_nineteen_root_review_b079_ca677/review.json','c92aa30ea0e310e42abdbda46dd832d321ae819f65444992c93e0f7510737e08','adopted_coupling_review.json'),
(Path('/tmp/p196_phase15_tail_head_static_review_01e0_8d65/review.json'),'17176adbb2dd2c63d994a2e349ac09cf035cbebdf30e496b19d85fa0b7d0ff7c','adopted_tail_head_review.json')]
for p,pin,name in reviews:
 b=p.read_bytes();assert sha(b)==pin;(OUT/name).write_bytes(b)
record={'schema':'p196-phase14-second-pullback-independent-bindings/v1','accepted380_core_sha256':sha(cb),'sources':bindings,'adopted_reviews':[{'sha256':pin,'snapshot':name} for _,pin,name in reviews],'compiler_calls':0,'numeric_queries':0,'object_bytes_read':0}
b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();(OUT/'dependency_bindings.json').write_bytes(b)
report={'schema':'p196-phase14-second-pullback-data-validation/v1','status':'PASS_LOCAL_DATA_ONLY','new_modules':2,'new_endpoints':3,'source_hashes_imports_declarations_and_prints_match':True,'accepted_api_tuples_match':True,'pending_api_snapshots_match':True,'manifest_sha256':sha(manifest),'dependency_bindings_sha256':sha(b),'compiler_calls':0,'numeric_queries':0,'source_changes':0}
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();(OUT/'validation.json').write_bytes(b)
print(json.dumps({'directory':str(OUT),'validation_sha256':sha(b),'bindings_sha256':report['dependency_bindings_sha256']}))

