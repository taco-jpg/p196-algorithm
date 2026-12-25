from pathlib import Path
import hashlib,json,re,shutil
SRC=Path('/tmp/p196_phase15_nine_second_candidate')
OUT=Path('/tmp/p196_phase15_nine_second_static_review_5d0c_fc0a')
META=Path('/tmp/p196_completion26_terminal_51719063285/extracted_metadata/lean/P196/UniformCapLeftTailDynamics')
PEND=Path('/tmp/p196_completion27_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics')
CORE=Path('/tmp/p196_accepted394_intake_preparation/frozen/accepted394_core.json')
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return p.read_bytes()
def pin(p): 
 b=read(p); return {'sha256':sha(b),'utf8_bytes':len(b)}
expected={
 'RootEightPhaseFifteenNineSecond.lean':('5d0c3d64926097f3c13c23ba4af7ea0247525c2aa7ff5f99181a366a70ed6dc4',9881),
 'RootEightPhaseFifteenNineSecondPhysical.lean':('fc0a12c404f7881ee7807e180a9eee33fbdc237f63c1e61a0b7ee74654554c79',4673),
 'manifest.json':('a7a5dfc0345c2d2ec4332a9fa1c8e23cc1218a1831cc69e35d23014b44c513f2',2320),
 'axiom_registry.json':('a1e26eb0947792a66917ee17bfe303fa963557c0512e4ffb06d61cf8c6a6c6a0',964),
 'dependency_bindings.json':('424ac03e6c806073c78c586f7bae4130edf006adf5fc1a696063a45d6a38bf58',1301),
 'endpoint_statements.json':('bbbcf8663f8a64868c0a88059e0fbdbd925fb38f9d43c7b5ea1a565585955a61',1712)}
assert sha(read(CORE))=='fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
core=json.loads(read(CORE)); pairmap={r['module']:r for r in core['pairs']}
manifest=json.loads(read(SRC/'manifest.json'))
registry=json.loads(read(SRC/'axiom_registry.json'))['PhaseFifteenNineSecond']
headers=json.loads(read(SRC/'endpoint_statements.json'))
dep=json.loads(read(SRC/'dependency_bindings.json'))
OUT.mkdir(parents=True,exist_ok=True)
files={}
for name,(digest,size) in expected.items():
 b=read(SRC/name); assert sha(b)==digest and len(b)==size,name
 target=OUT/'source_packet'/name; target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
 files['source_packet/'+name]=pin(target)
rows=[]
for row in manifest['modules']:
 text=(SRC/row['source_path']).read_text()
 assert re.findall(r'^import (\S+)',text,re.M)==row['imports']
 got=re.findall(r'^#print axioms (\S+)',text,re.M)
 assert got==[x.rsplit('.',1)[-1] for x in row['endpoints']]
 for ep in row['endpoints']:
  short=ep.rsplit('.',1)[-1]; start=text.index('theorem '+short+'\n')
  end=text.index(' := by',start)
  assert text[start:end]==headers[ep],ep
 assert not re.search(r'\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num)\b',text)
 for option in ['autoImplicit false','Elab.async false','maxRecDepth 10000','maxHeartbeats 4000000']:
  assert 'set_option '+option in text
 rows.append(row)
assert manifest['module_count']==2 and manifest['endpoint_audit_count']==3
assert registry['modules']==[x['module'] for x in rows]
assert registry['endpoints']==[ep for row in rows for ep in row['endpoints']]
for row in rows:
 for ep in row['endpoints']: assert registry['endpoint_modules'][ep]==row['module']
support=[]
for d in dep['accepted_direct_dependencies']:
 pair=pairmap[d['module']]
 for key in ['source_sha256','object_sha256','imports']: assert pair[key]==d[key],(d['module'],key)
 p=META/(d['module'].rsplit('.',1)[1]+'.lean')
 assert sha(read(p))==d['source_sha256']
 target=OUT/'accepted_source_snapshots'/p.name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(read(p))
 files[str(target.relative_to(OUT))]=pin(target)
 support.append(dict(d,status='ACCEPTED394_TUPLE_METADATA_AND_SOURCE_BYTES_MATCH_OBJECT_UNOPENED'))
pending=[
 ('RootEightPhaseFifteenHeadFourteenExclusion','1d1c5c03bdd2b254a45ae0fd987919c3c11cc86fd87557c5f74feb15794910cc'),
 ('RootEightPhaseFifteenNineteenHeadCoupling','f3629129f7503f0bfdf3ef0734f722d026c234705177f789f6fa7a7faeebfdbe'),
 ('RootEightPhaseFifteenNineteenHeadPhysical','ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90'),
 ('RootEightPhaseSixteenPhysical','64476705f1596bc241bb155c321b3cf469c0940536f473eb28064ac51b58d7d0')]
pending_rows=[]
for name,digest in pending:
 p=PEND/(name+'.lean.txt');b=read(p);assert sha(b)==digest,name
 target=OUT/'pending_source_snapshots'/p.name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
 files[str(target.relative_to(OUT))]=pin(target)
 pending_rows.append({'module':'P196.UniformCapLeftTailDynamics.'+name,'source_sha256':digest,'source_utf8_bytes':len(b),'status':'SOURCE27_PENDING_NO_ACCEPTANCE_ASSUMED'})
for name,digest in [('RootEightPhaseFourteenEnds','10a5b3ff8d32a7f305353e9406da0ee63eda2910f41b2ce311c1263ebe8a0399'),('RootEightPhaseTwelvePhysical','e287c10800a2315ee62343a1ea27f8fbf59322c25b89cc90149d52ad263477bb')]:
 p=META/(name+'.lean');b=read(p);assert sha(b)==digest,name
 target=OUT/'accepted_source_snapshots'/p.name;target.write_bytes(b)
 files[str(target.relative_to(OUT))]=pin(target)
report={'schema':'p196-phase15-nine-second-independent-data-validation/v1','status':'PASS_DATA_ONLY_SOURCE_METADATA',
'new_modules':2,'new_endpoint_headers':3,'accepted394_core_sha256':sha(read(CORE)),
'source_bindings':rows,'accepted_direct_dependencies':support,'pending_dependencies':pending_rows,
'checks':{'six_current_files_exact':True,'imports_exact':True,'three_headers_exact':True,'registry_exact':True,'namespace_open_and_options_present':True,'source_immutable':all(pin(SRC/n)=={'sha256':d,'utf8_bytes':s} for n,(d,s) in expected.items())},
'execution':{'source_text_and_metadata_only':True,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'cap_queries':0,'intake_calls':0,'accepted_object_reads':0,'network_calls':0,'source_mutations':0},
'files':files}
out=OUT/'validation.json';out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'validation_path':str(out),**pin(out),'snapshot_files':len(files)},indent=2))
