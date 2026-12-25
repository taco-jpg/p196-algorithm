from pathlib import Path
import hashlib,json,re,shutil
OUT=Path('/tmp/p196_phase14_penultimate_static_review_abc1385d_21677f4c')
OUT.mkdir(exist_ok=True)
SRC=Path('/workspace/scratch/ffba608bf883/provenance/phase14_penultimate_candidate')
BASE=Path('/tmp/p196_accepted364_recovery/library_increment/original_artifact/lean')
PENDING=Path('/workspace/scratch/ffba608bf883/provenance/phase14_phase16_preventive_normalization_063d_f4e0')
CORE=Path('/tmp/p196_accepted364_intake_preparation/frozen/accepted364_core.json')
REVIEW=Path('/tmp/p196_completion25_source_preparation/inputs/reviews/current_phase14_eighteen.json')
H=lambda b:hashlib.sha256(b).hexdigest()
G=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
expected={
 'RootEightPhaseFourteenPenultimate.lean':('abc1385d32a3899f566daeb0b37d1103507b0d9f9b6977be96dc5cf7af094a7c',12523,'497c3d983d37140e8576e8fca0a8148a1f564ac5'),
 'RootEightPhaseFourteenPenultimatePhysical.lean':('21677f4c79d972e6fd288e07d0585cedd18151a77fd873edad6095e4c2328732',2840,'1863c2a24d15deca53b3515c5125b7fc900a14fa'),
 'manifest.json':('aa06c6218e2caa2a8dd61d3b4229c17810f8c825eb30f0bc650436be4da2b872',4529,'a82136a850b6d9dd3f025f9d9a0060e2354618b7'),
 'registry.json':('04432c5e16e3cea0dddcb59e441890978ee9ce89ebf5969066beaf60feb17c08',992,'64c5426f88357b4f405e83a50e09a1a0a3956047')
}
rows=[]
for n,(h,size,g) in expected.items():
 b=(SRC/n).read_bytes();assert H(b)==h and len(b)==size and G(b)==g
 (OUT/'source').mkdir(exist_ok=True);(OUT/'source'/n).write_bytes(b)
 rows.append({'file':n,'sha256':h,'utf8_bytes':size,'git_blob_sha':g})
m=json.loads((SRC/'manifest.json').read_bytes());reg=json.loads((SRC/'registry.json').read_bytes())['PhaseFourteenPenultimate']
assert m['module_count']==2 and m['endpoint_count']==3
assert reg['modules']==[r['module'] for r in m['modules']]
assert reg['endpoints']==[ep for r in m['modules'] for ep in r['endpoints']]
for r in m['modules']:
 text=(SRC/r['source_path']).read_text()
 assert H(text.encode())==r['source_sha256']
 assert re.findall(r'^import (\S+)$',text,re.M)==r['imports']
 assert re.findall(r'^#print axioms (\S+)$',text,re.M)==[x.rsplit('.',1)[-1] for x in r['endpoints']]
 assert re.findall(r'^theorem (\S+)',text,re.M)==[x.rsplit('.',1)[-1] for x in r['endpoints']]
 assert not re.search(r'\b(sorry|admit|native_decide|by_contra|conv_lhs|implemented_by|extern)\b',text)
 assert not re.search(r'^(axiom|unsafe|partial)\s',text,re.M)
 assert 'set_option autoImplicit false' in text and 'set_option Elab.async false' in text
core=json.loads(CORE.read_bytes());assert H(CORE.read_bytes())=='e852d5452b1002cb92bcddd8e928f8e00d9bc433452635dc7cbbf6965d474937';pairs={r['module']:r for r in core['pairs']}
mods=['P196.UniformCapGluing.Core','P196.N152CarrySeparation.NeutralRunInverse','P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic','P196.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic','P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth','P196.UniformCapLeftTailDynamics.OpeningThirdLists']
supports=[]
for mod in mods:
 p=BASE/(mod.replace('.','/')+'.lean');b=p.read_bytes();r=pairs[mod];assert H(b)==r['source_sha256'];imports=re.findall(r'^import (\S+)$',b.decode(),re.M);assert imports==r['imports']
 supports.append({**r,'source_bytes':len(b),'source_path':str(p),'object_bytes_opened':False})
pending=[]
for n,h in [('RootEightPhaseFourteenPrefix.lean','063d65b53644fe57fe41b0aa98fea59dca58783e482e2a7a20ded17f2c5472e4'),('RootEightPhaseFourteenEnds.lean','fd633cd76b2a514a0b047aea7cfa7a1994fea5bd2de78a69626c6801004edf05'),('RootEightPhaseSixteenPrefix.lean','54f1111aec2ddc430505a594d2631e2c8ed847ac3c8f9f3d10995836161abed4'),('RootEightPhaseSixteenPhysical.lean','f4e079853cd3013b0646cc0761e96f8ae3e1a7e3ce9113e04b19f363d5948c8e')]:
 b=(PENDING/n).read_bytes();assert H(b)==h
 (OUT/'dependency_sources').mkdir(exist_ok=True);(OUT/'dependency_sources'/n).write_bytes(b)
 pending.append({'module':'P196.UniformCapLeftTailDynamics.'+n.removesuffix('.lean'),'source_sha256':h,'source_bytes':len(b),'status':'SOURCE_ONLY_OWN_GATE_PENDING'})
b=REVIEW.read_bytes();assert H(b)=='0c698442c54c69241b27b08b07d47910fbf7b7e4381e3664ed26e739fbfc6e0c';(OUT/'adopted_dependency_review.json').write_bytes(b)
bindings={'schema':'p196-phase14-penultimate-independent-source-bindings/v1','source_commit':'113e18385a99b574c6b92053e5d6ccb3993a4234','source_tree':'966a4fe52c7a3e3535917066cec34e8d40d30c69','source_prefix':'research/checkpoints/ffba-left-tail-verified52/phase14-penultimate-source-20261224','source_files':rows,'accepted_core_sha256':H(CORE.read_bytes()),'accepted_API_supports':supports,'pending_dependencies':pending,'pending_dependency_review_sha256':H(REVIEW.read_bytes()),'native_proof_calls':0,'numeric_queries':0,'object_reads':0}
(OUT/'dependency_bindings.json').write_bytes(E(bindings))
report={'schema':'p196-phase14-penultimate-static-data-validation/v1','status':'PASS_SOURCE_METADATA_ONLY','modules':2,'public_endpoints':3,'source_files':4,'accepted_API_supports':len(supports),'pending_dependency_sources':len(pending),'actual_remote_readback_pins_matched':True,'dependency_bindings_sha256':H(E(bindings)),'compiler_calls':0,'checker_calls':0,'queries':0,'source_edits':0,'accepted_object_reads':0}
(OUT/'data_validation.json').write_bytes(E(report))
print(json.dumps(report,sort_keys=True))
