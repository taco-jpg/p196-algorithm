from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path('/workspace/scratch/ffba608bf883')
OUT=ROOT/'provenance/phase27_thirty_one_physical_static_review_7dbd'
OUT.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
sources=[
('P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical',ROOT/'provenance/phase27_thirty_one_source_candidate/RootEightPhaseTwentyEightPhysical.lean','7dbde40cd6cdebe24165dfa4591e68536d7774d1f9842844626850ea9ac80a0d','CURRENT_NEW_TARGET'),
('P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix',ROOT/'provenance/phase27_thirty_one_source_candidate/RootEightPhaseTwentyEightPrefix.lean','759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002','PENDING_REVIEWED_RAW'),
('P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical',ROOT/'provenance/phase23_twenty_seven_source_candidate/RootEightPhaseTwentyFourPhysical.lean','5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987','PENDING_REVIEWED_PREDECESSOR'),
('P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic',ROOT/'provenance/accepted289_source_recovery/accepted_sources/P196/UniformCapLeftTailDynamics/RootEightBackwardArithmetic.lean','c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56','ACCEPTED380')
]
corepath=Path('/tmp/p196_completion26_root_static_checkout/research/checkpoints/ffba-left-tail-verified52/accepted380-intake-controls-20261224/accepted380_core.json')
core=corepath.read_bytes()
assert sha(core)=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
pairs={r['module']:r for r in json.loads(core)['pairs']}
bindings=[]
for module,path,pin,status in sources:
 b=path.read_bytes();assert sha(b)==pin
 text=b.decode();rel='sources/'+path.name
 (OUT/rel).parent.mkdir(exist_ok=True);(OUT/rel).write_bytes(b)
 row={'module':module,'source_sha256':pin,'source_bytes':len(b),'imports':re.findall(r'^import (\S+)$',text,re.M),'status':status,'snapshot':rel,'object_bytes_read':False}
 if status=='ACCEPTED380':
  pair=pairs[module];assert pair['source_sha256']==pin;row['accepted_source_object_tuple']=pair
 bindings.append(row)
physical=(OUT/'sources/RootEightPhaseTwentyEightPhysical.lean').read_text()
expected=['returning_phase27_thirty_one_prefix','returning_phase12_two_thirty_one_trace']
assert re.findall(r'^theorem (\w+)',physical,re.M)==expected
assert re.findall(r'^#print axioms (\w+)',physical,re.M)==expected
assert bindings[0]['imports']==[x[0] for x in sources[1:]]+['Lean.PrivateName']
assert all(x in physical for x in ['open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge','Lean.mkPrivateNameCore','UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair'])
assert not re.search(r'\b(sorry|admit|native_decide|unsafe|by_contra|conv_lhs)\b',physical)
reviews=[
(ROOT/'provenance/phase27_thirty_raw_static_review_759a/review.json','94e17070b37b22eb9c171bc6b06d9f034c485b73e15258e48c3def154b555df6','adopted_raw_review.json'),
(Path('/tmp/p196_phase23_twenty_seven_static_review_3327_5edc/review.json'),'239031f5173917b4fafb3fb8dccd400909790d1a3188fee698b9f3f428073201','adopted_predecessor_review.json')]
for path,pin,name in reviews:
 b=path.read_bytes();assert sha(b)==pin;(OUT/name).write_bytes(b)
rawbindings=ROOT/'provenance/phase27_thirty_raw_static_review_759a/dependency_bindings.json'
raw=rawbindings.read_bytes();assert sha(raw)=='ea55acb896bb48b30a000b55a1c7c4b25408ae21b9396a3515e09eb249d3c5c1'
(OUT/'adopted_raw_dependency_bindings.json').write_bytes(raw)
(OUT/'author_manifest.json').write_bytes((ROOT/'provenance/phase27_thirty_one_source_candidate/manifest.json').read_bytes())
record={'schema':'p196-phase27-thirty-one-physical-source-bindings/v1','accepted380_core_sha256':sha(core),'sources':bindings,'public_endpoints':['UniformCapLeftTailDynamics.'+x for x in expected],'adopted_review_pins':[{'sha256':pin,'snapshot':name} for _,pin,name in reviews],'raw_accepted_frame_bindings_sha256':sha(raw),'compiler_calls':0,'numeric_queries':0,'object_bytes_read':0}
b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();(OUT/'dependency_bindings.json').write_bytes(b)
validation={'schema':'p196-phase27-thirty-one-physical-data-validation/v1','status':'PASS_DATA_ONLY','source_sha256':bindings[0]['source_sha256'],'public_theorems':expected,'print_axiom_endpoints':expected,'all_source_hashes_and_imports_match':True,'accepted_arithmetic_tuple_matched':True,'raw_and_predecessor_reviews_exact':True,'dependency_bindings_sha256':sha(b),'compiler_calls':0,'query_calls':0,'source_edits':0}
b=(json.dumps(validation,indent=2,sort_keys=True)+'\n').encode();(OUT/'validation.json').write_bytes(b)
print(json.dumps({'directory':str(OUT),'validation_sha256':sha(b),'bindings_sha256':validation['dependency_bindings_sha256'],'public_endpoints':expected}))

