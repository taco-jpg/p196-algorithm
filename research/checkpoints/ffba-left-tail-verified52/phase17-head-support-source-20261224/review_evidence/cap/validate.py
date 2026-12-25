from pathlib import Path
import hashlib,json,re,importlib.util,sys
sys.dont_write_bytecode=True
out=Path(__file__).resolve().parent
src=Path('/tmp/p196_phase17_head_support_candidate')
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
review=json.loads((out/'review_draft.json').read_text())
manifest_b=(src/'manifest.json').read_bytes();registry_b=(src/'registry.json').read_bytes()
manifest=json.loads(manifest_b)
lexer_p=Path('/tmp/p196_completion25_source_preparation/lean_source.py')
assert sha(lexer_p.read_bytes())=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
sp=importlib.util.spec_from_file_location('head_review_lexer',lexer_p);lex=importlib.util.module_from_spec(sp);sp.loader.exec_module(lex)
pins={}
def capture(p,n,pin=None):
 b=p.read_bytes();b.decode();assert pin is None or sha(b)==pin,str(p)
 q=out/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 pins[n]={'sha256':sha(b),'bytes':len(b)}
 return b
for r in review['modules']:
 n=r['module'].split('.')[-1]+'.lean';b=capture(src/n,'sources/'+n,r['source_sha256'])
 assert len(b)==r['source_utf8_bytes']
 m=next(x for x in manifest['modules'] if x['module']==r['module'])
 assert m['source_sha256']==r['source_sha256'] and m['endpoints']==r['endpoints']
 assert lex.imports(b.decode())==m['imports']
 assert not list(lex.banned_matches(lex.strip(b.decode())))
 assert len(re.findall(r'(?m)^\s*#print axioms ',b.decode()))==len(r['endpoints'])
before=capture(src/'history/physical_namespace_ea4e9d1a/before.lean.txt','history/before.lean.txt',review['preventive_namespace_delta']['original_source_sha256'])
after=(src/'RootEightPhaseSeventeenHeadPhysical.lean').read_bytes()
old=b'open N76UniformCapGluing N76LiteralBridge'
new=b'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge'
assert before.count(old)==1 and after==before.replace(old,new)
for p in sorted((src/'history/physical_namespace_ea4e9d1a').iterdir()):
 if p.is_file() and p.name!='before.lean.txt':capture(p,'history/'+p.name)
for r in manifest['pending_dependencies']:
 capture(Path(r['source_path']),'dependencies/'+r['module'].split('.')[-1]+'.lean.txt',r['source_sha256'])
base=Path('/workspace/scratch/ffba608bf883/provenance/accepted289_source_recovery/accepted_sources')
for r in review['accepted_API_bindings']:
 p=base/(r['module'].replace('.','/')+'.lean')
 capture(p,'accepted_API/'+r['module'].replace('.','/')+'.lean.txt',r['source_sha256'])
capture(src/'manifest.json','author_manifest.json')
capture(src/'registry.json','author_registry.json')
validation={'schema':'p196-phase17-head-support-source-validation/v1','status':'PASS_METADATA_ONLY','modules':2,'endpoints':3,'raw_bytes_unchanged':True,'physical_exact_one_name_delta':True,'pending_dependency_sources':4,'accepted_API_sources':2,'source_pins':pins,'compiler_calls':0,'checker_calls':0,'queries':0,'finite_enumerations':0,'object_reads':0}
vb=enc(validation);(out/'validation.json').write_bytes(vb)
review['current_manifest_sha256']=sha(manifest_b)
review['current_registry_sha256']=sha(registry_b)
review['data_validation_sha256']=sha(vb)
review['data_validation_script_sha256']=sha(Path(__file__).read_bytes())
review['snapshot_pins']=pins
rb=enc(review);(out/'review.json').write_bytes(rb)
print(json.dumps({'review_sha256':sha(rb),'review_bytes':len(rb),'validation_sha256':sha(vb),'manifest_sha256':sha(manifest_b),'snapshot_files':len(pins),'directory':str(out)}))
