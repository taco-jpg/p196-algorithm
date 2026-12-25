from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/ffba608bf883/provenance/phase15_tail_head_candidate')
O=Path('/tmp/p196_phase15_tail_head_static_review_01e0_8d65');O.mkdir()
H=lambda b:hashlib.sha256(b).hexdigest()
def snap(p,rel):
 b=p.read_bytes();d=O/rel;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
 return {'path':rel,'sha256':H(b),'bytes':len(b)}
m=json.loads((P/'manifest.json').read_bytes());reg=json.loads((P/'registry.json').read_bytes())
assert H((P/'manifest.json').read_bytes())=='8d7e1ab32af01d599a4c0422248f2fecfe1ca32b6b4f08a5b2f0d3727f334277'
assert H((P/'registry.json').read_bytes())=='5ad68bc5edbc2eb9f645a7228f6fefb973f40061e917fd5fc6918be7248ecf8b'
assert (m['module_count'],m['endpoint_count'])==(2,3)
for row in m['modules']:
 p=P/row['source_path'];b=p.read_bytes();s=b.decode()
 assert H(b)==row['source_sha256'] and len(b)==row['source_bytes']
 assert re.findall(r'^import\s+(\S+)',s,re.M)==row['imports']
 assert re.findall(r'^theorem\s+(\w+)',s,re.M)==[x.rsplit('.',1)[1] for x in row['endpoints']]
 assert re.findall(r'^#print axioms\s+(\S+)',s,re.M)==[x.rsplit('.',1)[1] for x in row['endpoints']]
 assert not re.search(r'\b(sorry|admit|unsafe|native_decide|conv_lhs|by_contra)\b',s)
 assert 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s
assert reg['modules']==[{'module':r['module'],'endpoints':r['endpoints']} for r in m['modules']]
corepath=Path('/tmp/p196_accepted380_intake_preparation/frozen/accepted380_core.json')
bindpath=corepath.parent/'completion25_original_bindings.json'
assert H(corepath.read_bytes())=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
assert H(bindpath.read_bytes())=='862ff971ea715b8b7002f895fe618233542ef7c4ddf0cb63920346478dce5e05'
core={r['module']:r for r in json.loads(corepath.read_bytes())['pairs']}
new={r['module']:r for r in json.loads(bindpath.read_bytes())['accepted_new_modules']}
dep=json.loads((P/'dependency_bindings.json').read_bytes())
assert H((P/'dependency_bindings.json').read_bytes())==m['dependency_bindings_sha256']
for r in dep['modules']:
 p=P/r['snapshot'];assert H(p.read_bytes())==r['source_sha256'] and p.stat().st_size==r['source_bytes']
 if r['status']=='ACCEPTED_COMPLETION25':
  a=core[r['module']];n=new[r['module']]
  assert a['source_sha256']==r['source_sha256'] and a['object_sha256']==r['accepted_object_sha256']
  assert n['receipt_sha256']==r['original_receipt_sha256'] and n['imported_audit_log_sha256']==r['imported_endpoint_audit_log_sha256']
  rp=P/'original_acceptance_receipts'/(r['module'].rsplit('.',1)[1]+'.json')
  assert H(rp.read_bytes())==r['original_receipt_sha256'] and json.loads(rp.read_bytes())['passed'] is True
 else:assert r['module'] not in core
for p in sorted(P.rglob('*')):
 if p.is_file():snap(p,'author_packet/'+p.relative_to(P).as_posix())
api=[]
base=Path('/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean')
for name in ['P196.N152CarrySeparation.NeutralRunInverse','P196.UniformCapAccounting.LeftPhase','P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth']:
 p=base/(name.replace('.','/')+'.lean');assert H(p.read_bytes())==core[name]['source_sha256']
 api.append(core[name]);snap(p,'accepted_API/'+name.replace('.','/')+'.lean.txt')
bindings={'schema':'p196-phase15-tail-head-independent-source-bindings/v1','source_modules':m['modules'],'adopted_author_dependency_bindings':dep,'additional_accepted_API':api,'accepted380_core_sha256':H(corepath.read_bytes()),'completion25_original_bindings_sha256':H(bindpath.read_bytes()),'object_bytes_read':0}
(O/'dependency_bindings.json').write_text(json.dumps(bindings,indent=2,sort_keys=True)+'\n')
report={'status':'PASS_SOURCE_HASH_IMPORT_ENDPOINT_AND_ORIGINAL_RECEIPT_DATA_ONLY','new_modules':2,'new_endpoint_audits':3,'accepted_original_receipts_checked':2,'pending_dependency_sources_checked':2,'compiler_calls':0,'checker_calls':0,'numeric_or_cap_queries':0,'prepare_calls':0,'read_intake_calls':0,'object_bytes_read':0,'source_mutations':0}
(O/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
(O/'validate_source_data.py').write_bytes(Path(__file__).read_bytes())
print(json.dumps({'directory':str(O),'bindings_sha256':H((O/'dependency_bindings.json').read_bytes()),'validation_sha256':H((O/'validation.json').read_bytes())}))

