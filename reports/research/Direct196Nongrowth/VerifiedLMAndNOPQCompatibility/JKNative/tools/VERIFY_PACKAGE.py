import base64,hashlib,json,pathlib,re,sys
root=pathlib.Path(sys.argv[1]).resolve();selected=pathlib.Path(sys.argv[2]).resolve()
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def eq(a,b):assert all(a[k]==b[k] for k in ('bytes','sha256','git_blob')),(a,b)
m=json.loads((root/'encoded/MANIFEST.json').read_text());results={}
for x in m['results']:
 raw=pathlib.Path(x['local_file']).read_bytes();eq(pin(raw),x['pin'])
 r=json.loads(raw);assert r['status']==x['status'];results[x['tag']]=r
checked=[]
for o in m['objects']:
 parts=[]
 for i,p in enumerate(o['parts']):
  b=(root/'encoded'/p['path']).read_bytes();eq(pin(b),p);assert len(b)<=196608
  x=json.loads(b);assert x['attempt']==o['attempt'] and x['part_index']==i and x['part_count']==len(o['parts'])
  raw=base64.b64decode(x['data'],validate=True);eq(pin(raw),x['raw_part_pin']);assert x['raw_offset']==sum(map(len,parts));parts.append(raw)
 b=b''.join(parts);eq(pin(b),o['object_pin']);eq(pin(b),results[o['attempt']]['outputs'][o['kind']])
 assert b==pathlib.Path(o['original_local_path']).read_bytes()
 checked.append({'attempt':o['attempt'],'kind':o['kind'],'pin':pin(b),'parts':len(parts),'roundtrip_exact':True})
r=results['SELECTED'];assert len(r['stages'])==3 and all(x['status']=='PASS' and x['exit_code']==0 for x in r['stages'])
for rr in results.values():
 for p in rr['selected'].values():eq(pin(pathlib.Path(p['path']).read_bytes()),p)
stdout=(selected/'logs/3-imported_full_audit.stdout').read_text();axioms={}
for name,body in re.findall(r"'([^']+)'([^']*)",stdout):
 if 'does not depend on any axioms' in body:axioms[name]=[]
 else:
  mm=re.search(r'axioms:\s*\[([^\]]*)\]',body);assert mm,(name,body);axioms[name]=[x.strip() for x in mm.group(1).split(',')]
expected=json.loads((selected/'INPUT.json').read_text())['endpoints'];assert set(axioms)==set(expected)
for a in axioms.values():assert a==[] or a==['propext','Classical.choice','Quot.sound']
v={'schema':'p196-387-native-history-package-validation-v1','status':'PASS','module':r['module'],'objects':checked,'public_axiom_queries':axioms,'source_audit_identity_verified':True,'same_object_unchanged':all(s.get('same_object_unchanged',True) for s in r['stages']),'failed_history_preserved':'R0_FAILED' in results,'native_executions_by_validator':0,'remote_reads_by_validator':0,'scope':'Exact retained output reconstruction and selected terminal native/audit evidence; no proof execution.'}
raw=json.dumps(v,indent=2,ensure_ascii=False)+'\n';p=root/'PACKAGING_VALIDATION.json'
if p.exists():assert p.read_text()==raw
else:p.write_text(raw)
print(json.dumps({'validation':pin(raw.encode()),'objects':len(checked),'axiom_query_count':len(axioms),'failed_history_preserved':v['failed_history_preserved']}))
