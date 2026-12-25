from pathlib import Path
import hashlib,json,re
BASE=Path('/tmp/p196_phase29_fourteen_candidate')
OUT=Path('/tmp/p196_phase29_fourteen_static_review_7a057_a05f')
CORE=Path('/tmp/p196_completion28_root_checkout/research/checkpoints/ffba-left-tail-verified52/completion28-source-20261224/accepted417_core.json')
expected=json.loads(r'''{"sources":[{"file":"RootEightPhaseTwentyNineFourteenEdges.lean","sha256":"7a057fceadcb769ae189519339c7feb2dade0e87631cda9dd00e1441c5d0aaff","bytes":18449,"commit":"5f79cb063b52ef260698758c08a0fbfb1ae7b915","path":"research/checkpoints/ffba-left-tail-verified52/phase29-fourteen-head-exclusion-source-20261224/RootEightPhaseTwentyNineFourteenEdges.lean"},{"file":"RootEightPhaseTwentyNineFourteenPhysical.lean","sha256":"a05f8d039be40bb7e98ad4dfdd9fc6e1f9aeb018685148f11e211979ad4c4eec","bytes":4575,"commit":"5f79cb063b52ef260698758c08a0fbfb1ae7b915","path":"research/checkpoints/ffba-left-tail-verified52/phase29-fourteen-head-exclusion-source-20261224/RootEightPhaseTwentyNineFourteenPhysical.lean"},{"file":"manifest.json","sha256":"8fae11a9c10a05b0ab1f155dd50d07f05d71042f35f34560eefac74a883b744a","bytes":5792,"commit":"5f79cb063b52ef260698758c08a0fbfb1ae7b915","path":"research/checkpoints/ffba-left-tail-verified52/phase29-fourteen-head-exclusion-source-20261224/manifest.json"}],"accepted_core_sha256":"7ed8122b101ee12f2a504d6abf3ce4144f3194ac23ce1d714577052116246172","accepted_support":[{"imports":["P196.N152CarrySeparation.TraceExit"],"module":"P196.N152CarrySeparation.NeutralRunInverse","object_sha256":"2bbbc9fa30fbfc78b2aa08f50b8c638066d806619754ed18e5a5ef5f3bf255ce","source_sha256":"bc1a20736048b5e2cc991c62b9ba2a30a13c9c59d114833312a07d62fe81640c"},{"imports":["Init"],"module":"P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic","object_sha256":"f4150a5aa58f6f0e3e30c4127f7800e32244b57fae2fc1407843a475da1d90e7","source_sha256":"c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56"},{"imports":["P196.UniformCapGluing.Core","P196.N152CarrySeparation.NeutralRunInverse"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix","object_sha256":"2b8eeeaa33e9b65d6f1c1576d0a64ce74e9b737856fe6b0208a8079faff9d240","source_sha256":"4313f5960d5000661c5dc3108dc42c7782e45b63d9ce7b92febf873cec973975"},{"imports":["P196.UniformCapGluing.Core","P196.N152CarrySeparation.NeutralRunInverse"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix","object_sha256":"912f42e85c3eff2e4c1f26c99f7ea5c570c81721168046370e3564f936199910","source_sha256":"759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002"},{"imports":["P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix","P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPrefix","object_sha256":"c96cdab3c707b5ee4c63e455c992e7824501e3d552d1bb2cd10dfc8fa636c6e7","source_sha256":"332735d3aba112413259ee0c01e2c109734635c47b0a0a15019c1764cc788dd1"},{"imports":["P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix","P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPhysical","object_sha256":"c6a0dff333e68375a15b6e14fb7e029ee712490699b6ec9b55fe6bc404d23436","source_sha256":"2c9ffc81010ccb1e1994c2ef2401147c286b32a95e8d64f34801948107e6f5da"},{"imports":["P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPrefix","P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical","object_sha256":"5ade5516480ec19bf3606b500bfb906d49b163ddbb939e70b3bd01b9ac2b5fcf","source_sha256":"5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987"},{"imports":["P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix","P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical","P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic","Lean.PrivateName"],"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical","object_sha256":"9c33845835985cc60939b7f3db2cb7c28fcb0d6df203941cac897643c269443a","source_sha256":"7c40949737452a4718e94e67c2f76c654319d3929980855f63152c5144f414d9"}],"pending_support":[{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads","source_sha256":"0b41fed91ce9818a466421f40cfcb80b4912f495ee266ae4b0abb8eb0f19e970","origin":"Completion28 frozen595db963","status":"OWN_PROOF_PENDING"},{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical","source_sha256":"b1711c2700a1306922a8ab5be8539839205da611fe2266a7f44b7aaf23847c56","origin":"Completion28 frozen595db963","status":"OWN_PROOF_PENDING"},{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineEdges","source_sha256":"632e27805746574655c881d138b65e82051c3572f0879404157edbf691ca2f56","origin":"Completion28 frozen595db963","status":"OWN_PROOF_PENDING"},{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion","source_sha256":"c504e25ea71b21f663d3a16faed17732e2c7a668c4f482eddd4bf7f8a10c66cc","origin":"Completion28 frozen595db963","status":"OWN_PROOF_PENDING"},{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads","source_sha256":"89ea27df6ee3ec90d9a61b43adf72b8a8d1435576de617b7abe31e2f80cbafd2","origin":"e47ab2c49fac4537c5e2ec53d2e648d85064628f","status":"SOURCE_ONLY_OUTSIDE28"},{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeadPhysical","source_sha256":"5a4919cf831f7b5910e36da8d62b5c5f52fe2c9eeaaf2ad0333f0b65d230fb93","origin":"e47ab2c49fac4537c5e2ec53d2e648d85064628f","status":"SOURCE_ONLY_OUTSIDE28"}],"endpoints":["phase22_six_seven_second_upper","phase29_fourteen_head_excluded","returning_phase12_two_phase29_ten_trace"]}''')
def sha(b): return hashlib.sha256(b).hexdigest()
rows=[]
for r in expected['sources']:
    b=(BASE/r['file']).read_bytes()
    assert sha(b)==r['sha256'] and len(b)==r['bytes'],r['file']
    rows.append({'file':r['file'],'sha256':sha(b),'bytes':len(b)})
core_bytes=CORE.read_bytes()
assert sha(core_bytes)==expected['accepted_core_sha256']
core=json.loads(core_bytes)
pairs={r['module']:r for r in core['pairs']}
assert len(pairs)==417
for r in expected['accepted_support']:
    assert pairs[r['module']]==r,r['module']
    b=(BASE/'dependencies'/(r['module'].split('.')[-1]+'.lean')).read_bytes()
    assert sha(b)==r['source_sha256']
for r in expected['pending_support']:
    b=(BASE/'dependencies'/(r['module'].split('.')[-1]+'.lean')).read_bytes()
    assert sha(b)==r['source_sha256']
manifest=json.loads((BASE/'manifest.json').read_text())
eps=[]
for m in manifest['modules']:
    t=(BASE/m['source_path']).read_text()
    assert re.findall(r'^import ([^\n]+)',t,re.M)==m['imports']
    eps.extend(re.findall(r'^#print axioms ([^\n]+)',t,re.M))
assert eps==expected['endpoints']
assert manifest['module_count']==2 and manifest['endpoint_count']==3
report={'schema':'p196-independent-data-validation-v1','status':'PASS_METADATA_ONLY',
        'source_rows':rows,'accepted_support_count':len(expected['accepted_support']),
        'pending_support_count':len(expected['pending_support']),'endpoints':eps,
        'accepted417_core_sha256':sha(core_bytes),'compiler_calls':0,'checker_calls':0,
        'numeric_queries':0,'proof_execution':False,'accepted_object_reads':0,
        'full_intake_calls':0,'network_calls':0}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'validation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
