from pathlib import Path
import hashlib,json,re
base=Path("/workspace/scratch/ffba608bf883/provenance/phase29_nine_exclusion_candidate")
expected=[{"path":"RootEightPhaseTwentyNineNineEdges.lean","sha256":"632e27805746574655c881d138b65e82051c3572f0879404157edbf691ca2f56","bytes":7329},{"path":"RootEightPhaseTwentyNineNineExclusion.lean","sha256":"c504e25ea71b21f663d3a16faed17732e2c7a668c4f482eddd4bf7f8a10c66cc","bytes":6288},{"path":"manifest.json","sha256":"f8ea5592f9aea3993f8706c4e786e5e8e80ac2b59c91e04a71c358c28c2f9f18","bytes":3936},{"path":"endpoint_registry.json","sha256":"e9477a88c8acf391175b8c0f94eddbf485c07b3313f9b5c258fde366d8b50711","bytes":875},{"path":"dependency_bindings.json","sha256":"ac9d04eec1d297e3bc57e9e7718c59455220e0f8d97872266b0fe2073a226ade","bytes":1235}]
records=[]
for e in expected:
 b=(base/e['path']).read_bytes()
 assert len(b)==e['bytes'] and hashlib.sha256(b).hexdigest()==e['sha256'],e['path']
 records.append(e)
m=json.loads((base/'manifest.json').read_text())
r=json.loads((base/'endpoint_registry.json').read_text())
assert m['module_count']==2 and m['endpoint_count']==5 and r['endpoint_count']==5
for i,mod in enumerate(m['modules']):
 t=(base/mod['source_path']).read_text()
 imports=re.findall(r'^import (.+)$',t,re.M)
 endpoints=['UniformCapLeftTailDynamics.'+n for n in re.findall(r'^theorem ([^\s(]+)',t,re.M)]
 audits=['UniformCapLeftTailDynamics.'+n for n in re.findall(r'^#print axioms (.+)$',t,re.M)]
 assert imports==mod['imports'] and endpoints==mod['endpoints'] and audits==endpoints
 assert not re.search(r'(?m)\b(?:sorry|admit|axiom|native_decide|conv_lhs|by_contra)\b',t)
 assert r['modules'][i]['source_sha256']==mod['source_sha256'] and r['modules'][i]['endpoints']==endpoints
out={'schema':'p196-phase29-nine-source-data-validation/v1','status':'PASS_SOURCE_METADATA_ONLY','files':records,'modules':2,'endpoints':5,'source_texts_unchanged':True,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_object_reads':0,'proof_acceptance':False}
(base/'data_validation.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
