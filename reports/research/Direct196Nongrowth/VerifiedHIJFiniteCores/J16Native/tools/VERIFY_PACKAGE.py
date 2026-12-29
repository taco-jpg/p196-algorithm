import base64,hashlib,json,pathlib,re,sys
root=pathlib.Path(sys.argv[1]).resolve()
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def eq(p,q):
 assert all(p[k]==q[k] for k in ('bytes','sha256','git_blob')),(p,q)
m=json.loads((root/'encoded/MANIFEST.json').read_text());r=json.loads((root/'RESULT.json').read_text());items=[]
eq(m['result_pin'],pin((root/'RESULT.json').read_bytes()))
assert r['status']=='THREEPASS_EXACT_SELECTED_TARGET'
assert len(r['stages'])==3 and all(s['status']=='PASS' and s['exit_code']==0 for s in r['stages'])
for o in m['objects']:
 parts=[]
 for i,p in enumerate(o['parts']):
  b=(root/'encoded'/p['path']).read_bytes();eq(pin(b),p);assert len(b)<=196608
  x=json.loads(b);assert x['part_index']==i and x['part_count']==len(o['parts'])
  z=base64.b64decode(x['data'],validate=True);eq(pin(z),x['raw_part_pin'])
  assert x['raw_offset']==sum(map(len,parts))
  parts.append(z)
 allb=b''.join(parts);eq(pin(allb),o['object_pin']);eq(pin(allb),r['outputs'][o['kind']])
 assert allb==pathlib.Path(o['original_local_path']).read_bytes()
 items.append({'kind':o['kind'],'pin':pin(allb),'parts':len(parts),'roundtrip_exact':True})
for name,p in r['selected'].items():eq(pin(pathlib.Path(p['path']).read_bytes()),p)
stdout=(root/'logs/3-imported_full_audit.stdout').read_text()
axioms={}
for name,body in re.findall(r"'([^']+)'([^']*)",stdout):
 if 'does not depend on any axioms' in body:axioms[name]=[]
 else:
  mm=re.search(r'axioms:\s*\[([^\]]*)\]',body)
  assert mm,(name,body)
  axioms[name]=[a.strip() for a in mm.group(1).split(',')]
assert len(axioms)==6
for a in axioms.values():assert a==[] or a==['propext','Classical.choice','Quot.sound']
v={'schema':'p196-387-native-package-local-validation-v1','status':'PASS','module':r['module'],'native_result':m['result_pin'],'objects':items,'public_axiom_queries':axioms,'source_audit_unchanged':True,'same_object_unchanged':all(s.get('same_object_unchanged',True) for s in r['stages']),'native_executions_by_validator':0,'remote_reads_by_validator':0,'scope':'Exact output-part reconstruction, selected input identity, terminal native stages and complete multiline axiom output only.'}
raw=json.dumps(v,indent=2,ensure_ascii=False)+'\n';p=root/'PACKAGING_VALIDATION.json'
if p.exists():assert p.read_text()==raw
else:p.write_text(raw)
print(json.dumps({'validation':pin(raw.encode()),'objects':items,'axiom_query_count':len(axioms)}))
