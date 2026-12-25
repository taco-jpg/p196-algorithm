from pathlib import Path
import hashlib,json,re
SRC=Path('/workspace/scratch/ffba608bf883/provenance/phase29_nine_exclusion_candidate')
OUT=Path('/tmp/p196_phase29_nine_exclusion_static_review_632e_c504')
OLD=Path('/tmp/p196_phase31_head_pullback_static_review_0b41_b171')
RAW28=Path('/tmp/p196_completion27_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyEightPrefix.lean.txt')
CORE=Path('/tmp/p196_accepted394_intake_preparation/frozen/accepted394_core.json')
EXPECTED=json.loads("{\"RootEightPhaseTwentyNineNineEdges.lean\":[\"632e27805746574655c881d138b65e82051c3572f0879404157edbf691ca2f56\",7329],\"RootEightPhaseTwentyNineNineExclusion.lean\":[\"c504e25ea71b21f663d3a16faed17732e2c7a668c4f482eddd4bf7f8a10c66cc\",6288],\"dependency_bindings.json\":[\"ac9d04eec1d297e3bc57e9e7718c59455220e0f8d97872266b0fe2073a226ade\",1235],\"endpoint_registry.json\":[\"e9477a88c8acf391175b8c0f94eddbf485c07b3313f9b5c258fde366d8b50711\",875],\"manifest.json\":[\"f8ea5592f9aea3993f8706c4e786e5e8e80ac2b59c91e04a71c358c28c2f9f18\",3936]}")
def sha(b):return hashlib.sha256(b).hexdigest()
def save(rel,b):
 p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 return {'path':rel,'sha256':sha(b),'utf8_bytes':len(b)}
OUT.mkdir(parents=True,exist_ok=True);copied=[]
for rel,(h,n) in EXPECTED.items():
 b=(SRC/rel).read_bytes();assert sha(b)==h and len(b)==n,rel
 copied.append(save('source_packet/'+rel,b))
man=json.loads((SRC/'manifest.json').read_bytes());reg=json.loads((SRC/'endpoint_registry.json').read_bytes())
assert man['module_count']==2 and man['endpoint_count']==5 and reg['endpoint_count']==5
headers=[]
for row,rrow in zip(man['modules'],reg['modules'],strict=True):
 assert row['module']==rrow['module'] and row['source_sha256']==rrow['source_sha256'] and row['endpoints']==rrow['endpoints']
 text=(SRC/row['source_path']).read_text()
 assert sha(text.encode())==row['source_sha256'] and len(text.encode())==row['source_bytes']
 assert re.findall(r'^import (\S+)',text,re.M)==row['imports']
 assert re.findall(r'^#print axioms (\S+)',text,re.M)==[e.rsplit('.',1)[-1] for e in row['endpoints']]
 assert not re.search(r'\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num)\b',text)
 for option in ['autoImplicit false','Elab.async false','maxRecDepth 10000','maxHeartbeats 5000000']:
  assert 'set_option '+option in text
 assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in text
 for ep in row['endpoints']:
  short=ep.rsplit('.',1)[-1];start=text.index('theorem '+short+'\n');end=text.index(' := by',start);header=text[start:end]
  headers.append({'endpoint':ep,'module':row['module'],'source_sha256':row['source_sha256'],'header':header,'header_sha256':sha(header.encode()),'provenance':'DERIVED_FROM_EXACT_SOURCE_UNCOMPILED'})
expected_support={
 'sources/RootEightPhaseThirtyOneHeads.lean':'0b41fed91ce9818a466421f40cfcb80b4912f495ee266ae4b0abb8eb0f19e970',
 'sources/RootEightPhaseThirtyOneHeadPhysical.lean':'b1711c2700a1306922a8ab5be8539839205da611fe2266a7f44b7aaf23847c56',
 'dependencies/RootEightPhaseTwentyEightPhysical.lean':'7c40949737452a4718e94e67c2f76c654319d3929980855f63152c5144f414d9',
 'accepted_support/RootEightBackwardArithmetic.lean':'c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56',
 'accepted_support/NeutralRunInverse.lean':'bc1a20736048b5e2cc991c62b9ba2a30a13c9c59d114833312a07d62fe81640c',
 'review.json':'5501e88d53d08b9155b75821a55d522a5866ef7fb0ee276ce7dcc81615126608'}
for rel,h in expected_support.items():
 b=(OLD/rel).read_bytes();assert sha(b)==h,rel
 dest='adopted_review/phase31_review.json' if rel=='review.json' else 'support/'+rel
 copied.append(save(dest,b))
assert sha(RAW28.read_bytes())=='759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002'
copied.append(save('support/dependencies/RootEightPhaseTwentyEightPrefix.lean',RAW28.read_bytes()))
assert sha(CORE.read_bytes())=='fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
pairs={r['module']:r for r in json.loads(CORE.read_bytes())['pairs']}
inv=pairs['P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic']
assert inv['source_sha256']=='c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56'
copied.append(save('endpoint_statements.json',(json.dumps(headers,indent=2,ensure_ascii=False)+'\n').encode()))
result={'schema':'p196-phase29-nine-exclusion-independent-data-validation/v1','status':'PASS_DATA_ONLY_SOURCE_METADATA',
 'source_bindings':man['modules'],'new_modules':2,'new_endpoints':5,
 'adopted_review_sha256':expected_support['review.json'],'accepted394_core_sha256':sha(CORE.read_bytes()),'accepted_private_inverse_tuple':inv,
 'all_original_files_unchanged':all(sha((SRC/r).read_bytes())==h and len((SRC/r).read_bytes())==n for r,(h,n) in EXPECTED.items()),
 'copied_files':copied,'execution':{'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'cap_queries':0,'prepare_calls':0,'read_intake_calls':0,'accepted_object_reads':0,'source_changes':0,'network_calls':0}}
out=OUT/'validation.json';out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out.read_bytes()),'utf8_bytes':out.stat().st_size,'bound_files':len(copied),'accepted_inverse_object_sha256':inv['object_sha256']},indent=2))
