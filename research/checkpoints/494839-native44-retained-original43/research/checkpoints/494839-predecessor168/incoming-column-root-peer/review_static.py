from pathlib import Path
import json,hashlib,re
root=Path('/workspace/scratch/494839441414/frontier_clock_zero_incoming_column')
out=Path('/workspace/scratch/494839441414/root_incoming_column_review');out.mkdir(exist_ok=True)
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
checks=[]
def check(name,ok,detail=None):
 checks.append({'name':name,'pass':bool(ok),'detail':detail})
 if not ok:raise AssertionError(name)
api=json.loads((root/'COMPLETE_API.json').read_text())
for group in ['own','called','inspected_reuse_only_not_imported']:
 for row in api[group]:
  b=(root/row['source_file']).read_bytes()
  check(group+':'+row['name']+':source',pin(b)==row['source'])
  full=row['full'].encode()
  check(group+':'+row['name']+':range',b[row['start_byte']:row['end_byte']]==full)
  check(group+':'+row['name']+':assembly',row['type']+row['delimiter']+row['body']==row['full'])
  for k in ['full','type','body']:check(group+':'+row['name']+':'+k,pin(row[k].encode())==row[k+'_pin'])
imports=json.loads((root/'IMPORTS_AND_QUALIFICATIONS.json').read_text())
for row in imports['subjects']:
 b=(root/row['source_file']).read_bytes();t=b.decode()
 check(row['module']+':sourcepin',pin(b)==row['source'])
 check(row['module']+':imports',re.findall(r'^import (\S+)',t,re.M)==row['imports'])
 check(row['module']+':prints',len(re.findall(r'^#print axioms ',t,re.M))==len(row['prints']))
 check(row['module']+':clean',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|constant|opaque)\b',t,re.M))
 check(row['module']+':resources',not re.search(r'set_option (?:maxHeartbeats|maxRecDepth) 0\b',t))
for row in imports['original_records']:
 b=(root/'reference'/(imports['original_source_files'][row['module']]+'.lean.txt')).read_bytes()
 check(row['module']+':original_source_hash',pin(b)['sha256']==row['source_sha256'])
order=imports['build_order'];seen={'Std'}
for mod in order:
 check(mod+':closure',all(dep in seen for dep in imports['imports'][mod]));seen.add(mod)
check('exact_source_count',len(imports['subjects'])==2)
check('exact_original_count',len(imports['original_records'])==6)
check('exact_print_count',sum(len(x['prints']) for x in imports['subjects'])==9)
report={'schema':'p196-incoming-column-root-static-comparison-v1','status':'PASS','checks':checks,'check_count':len(checks),'source_only':True,'Lean_invocations':0,'query_or_scalar_model_invocations':0}
p=out/'COMPARISON.json';p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'pin':pin(p.read_bytes())}))
