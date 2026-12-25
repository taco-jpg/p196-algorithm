from pathlib import Path
import hashlib,json,re
S=Path('/tmp/p196_head_ten_second_candidate');O=Path('/tmp/p196_head_ten_second_static_review_ccd3_f774')
F=Path('/tmp/p196_completion27_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics')
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return dict(path=n,sha256=sha(b),bytes=len(b))
m=json.loads((S/'manifest.json').read_text())
assert sha((S/'manifest.json').read_bytes())=='ca815309673858f530afebd658e2ad875c893bc0090d074296fcb57ee3d60812'
pins=['ccd31d700c8ec143ab13ec51f792a48d6826a644d472ca0cccc3b5e1f132394d','f7741a64149b241241bc7c49730e2bdea9381025010f2a9569ffc80f3d76eb89']
rows=[]
for p in sorted(S.rglob('*')):
 if p.is_file():rows.append(save('source_packet/'+p.relative_to(S).as_posix(),p.read_bytes()))
assert len(rows)==8
statements=json.loads((S/'endpoint_statements.json').read_text());eps=[]
for row,pin in zip(m['targets'],pins):
 b=(S/row['source_path']).read_bytes();t=b.decode();assert sha(b)==pin==row['source_sha256'];assert len(b)==row['source_utf8_bytes']
 assert re.findall(r'^import (\S+)\s*$',t,re.M)==row['imports']
 assert re.findall(r'^#print axioms (\S+)\s*$',t,re.M)==[e.split('.')[-1] for e in row['endpoints']]
 for e in [x for x in statements if x['module']==row['module']]:
  i=t.index('theorem '+e['endpoint'].split('.')[-1]);j=t.index(' := by',i);assert t[i:j]==e['statement']
 eps+=row['endpoints']
assert eps==json.loads((S/'registry.json').read_text())['endpoints']
core=Path('/tmp/p196_accepted394_intake_preparation/frozen/accepted394_core.json').read_bytes()
assert sha(core)=='fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
pair=next(r for r in json.loads(core)['pairs'] if r['module']=='P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix')
assert m['accepted_direct_dependencies']==[pair]
assert sha((S/'dependency_sources/RootEightPhaseFourteenPrefix.lean.txt').read_bytes())==pair['source_sha256']
for name,pin in [('RootEightPhaseFifteenHeadFourteenExclusion','1d1c5c03bdd2b254a45ae0fd987919c3c11cc86fd87557c5f74feb15794910cc'),('RootEightPhaseFifteenNineteenHeadCoupling','f3629129f7503f0bfdf3ef0734f722d026c234705177f789f6fa7a7faeebfdbe'),('RootEightPhaseFifteenNineteenHeadPhysical','ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90'),('RootEightPhaseSixteenPhysical','64476705f1596bc241bb155c321b3cf469c0940536f473eb28064ac51b58d7d0')]:
 b=(F/(name+'.lean.txt')).read_bytes();assert sha(b)==pin
 p=S/('dependency_sources/'+name+'.lean.txt')
 if p.exists():assert p.read_bytes()==b
 else:rows.append(save('pending_support/'+name+'.lean.txt',b))
v=dict(schema='p196-head-ten-second-source-data-validation/v1',status='PASS_NATIVE_SOURCE_DATA_ONLY',source_inputs=rows,accepted_direct_tuple=pair,core_sha256=sha(core),exact_endpoint_headers=3,endpoints=eps,outside_completion27=True,compiler_calls=0,checker_calls=0,numeric_queries=0,full_intake_calls=0,accepted_object_reads=0,source_edits=0)
pin=save('validation.json',(json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode())
print(json.dumps(pin))
