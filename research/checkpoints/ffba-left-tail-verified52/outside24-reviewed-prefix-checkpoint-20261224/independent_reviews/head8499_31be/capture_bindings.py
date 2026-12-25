from pathlib import Path
import json,hashlib,re
P=Path('/workspace/scratch/ffba608bf883/provenance');S=Path('/tmp/p196_shared_late_prefix_head_candidate');D=Path('/tmp/p196_shared_late_prefix_head_static_review_8499f20e');H=lambda b:hashlib.sha256(b).hexdigest();E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
file=S/'RootEightLatePrefixHeadExclusion.lean';raw=file.read_bytes();assert H(raw)=='8499f20eca37ee94494cf6a82b8d6d7cad33aa658ec4b2fea449babb296128d8' and len(raw)==9349
manifest=json.loads((S/'manifest.json').read_bytes());deps=json.loads((S/'dependency_bindings.json').read_bytes());registry=json.loads((S/'axiom_registry.json').read_bytes());assert H((S/'dependency_bindings.json').read_bytes())==manifest['dependency_bindings_sha256']
assert manifest['source_sha256']==H(raw) and manifest['source_utf8_bytes']==len(raw) and manifest['imports']==re.findall(r'^import (\S+)',raw.decode(),re.M)
assert registry['modules']==[manifest['module']] and registry['endpoints']==manifest['endpoints'] and registry['endpoint_modules']=={e:manifest['module'] for e in manifest['endpoints']}
prints=re.findall(r'^#print axioms (\S+)',raw.decode(),re.M);assert ['UniformCapLeftTailDynamics.'+x for x in prints]==manifest['endpoints']
assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b',raw.decode());assert not re.search(r'^\s*(axiom|opaque|#eval|#reduce)\b',raw.decode(),re.M)
corefile=P/'accepted352_intake_preparation/frozen/accepted352_core.json';assert H(corefile.read_bytes())==manifest['accepted352_core_sha256'];core=json.loads(corefile.read_bytes());by={r['module']:r for r in core['pairs']};original=P/'completion23_terminal_51701830893/increment/original_artifact/lean';accepted=[];pending=[]
for row in deps['accepted_support']:
 assert row==by[row['module']];f=original/(row['module'].replace('.','/')+'.lean');b=f.read_bytes();assert H(b)==row['source_sha256'];accepted.append({**row,'source_utf8_bytes':len(b),'source_path':str(f),'source_bytes_matched':True,'object_bytes_read':False})
for row in deps['pending_support']:
 f=Path(row['local_path']);b=f.read_bytes();assert H(b)==row['source_sha256'] and len(b)==row['source_utf8_bytes'];assert re.findall(r'^import (\S+)',b.decode(),re.M)==row['imports'];pending.append({**row,'source_bytes_matched':True});(D/'pending_dependencies').mkdir(exist_ok=True);(D/'pending_dependencies'/f.name).write_bytes(b)
reviews=[]
for f in [P/'phase8_reverse_head_static_review_0953893f/review.json',P/'phase10_j18_twelve_static_review_c001_8850_0103/review.json']:
 b=f.read_bytes();reviews.append({'path':str(f),'sha256':H(b),'bytes':len(b),'adoption_scope':'Exact prerequisite headers/definitions and existing independent source review; no inherited compiler acceptance.'});(D/'adopted_reviews').mkdir(exist_ok=True);(D/'adopted_reviews'/(f.parent.name+'.json')).write_bytes(b)
(D/'RootEightLatePrefixHeadExclusion.lean.txt').write_bytes(raw)
for name in ['manifest.json','dependency_bindings.json','axiom_registry.json']:(D/('author_'+name)).write_bytes((S/name).read_bytes())
report={'schema':'p196-shared-late-prefix-head-source-readbacks/v1','status':'PASS_EXACT_SOURCE_AND_INTERFACE_BINDINGS','source_sha256':H(raw),'source_utf8_bytes':len(raw),'manifest_sha256':H((S/'manifest.json').read_bytes()),'registry_sha256':H((S/'axiom_registry.json').read_bytes()),'author_dependency_bindings_sha256':H((S/'dependency_bindings.json').read_bytes()),'accepted352_core_sha256':H(corefile.read_bytes()),'accepted_support':accepted,'pending_support':pending,'adopted_reviews':reviews,'endpoint_count':2,'compiler_calls':0,'official_checker_calls':0,'numeric_queries':0,'source_mutations':0,'accepted_object_files_read':0}
(D/'source_readbacks.json').write_bytes(E(report));print(json.dumps({'status':report['status'],'source_readbacks_sha256':H(E(report)),'accepted_support':len(accepted),'pending_support':len(pending),'adopted_review_pins':reviews,'proof_calls':0}))
