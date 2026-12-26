from pathlib import Path
import json,hashlib,re,argparse
p=argparse.ArgumentParser();p.add_argument('index',type=int);v=p.parse_args();assert v.index==12
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/actual_suffix13_local/build_v1/prepared';C=json.loads((D/'control.json').read_text());assert hashlib.sha256((D/'control.json').read_bytes()).hexdigest()=='35eb552a8e10dfb23a45973c116cce3d61e8ce4b01d7044b059955b3ee18e59f'
rows=C['modules'];row=rows[v.index];module=row['module'];base=R/'research_cache/actual_suffix13_native/attempt1/work';completed={}
for j in range(1,v.index):
 q=R/'research_cache/actual_remaining_native'/f'{j:02d}'/('attempt2' if j==11 else 'attempt1');r=json.loads((q/'RESULT.json').read_text());assert r['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and r['module']==rows[j]['module'];completed[r['module']]=q/'work'
after=json.loads((R/'research_cache/after_first_four_audit_native/attempt2/RESULT.json').read_text());assert after['status']=='PASS_EXISTING_OBJECT_CORRECTED_FULL2_AUDIT' and after['object']['sha256']=='049b27d02436a245aa2c8c6292b4fcce6d098db2a10a8cdf12bb04b05a8ddca6'
def pin(p):
 b=p.read_bytes();return dict(local_path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
allowed=set(C['old_order'])|set(C['new_order'][:v.index]);seen=set();order=[]
def visit(m):
 if m in seen:return
 assert m in allowed,m
 seen.add(m);root=completed.get(m,base);src=root/(m.replace('.','/')+'.lean');obj=src.with_suffix('.olean');assert src.is_file() and obj.is_file(),m
 for line in re.findall(r'^import\s+([^\n]+)',src.read_text(),re.M):
  for dep in line.split():
   if dep.startswith('P196.'):visit(dep)
 order.append((m,src,obj))
for m in row['imports']:visit(m)
deps=[]
for m,src,obj in order:
 for f in [src,obj,src.with_suffix('.trace')]:
  if f.exists():q=pin(f);q['original_local_path']=q.pop('local_path');q['path']=m.replace('.','/')+f.suffix;deps.append(q)
a=json.loads((R/'recovery/THREE_ADVANCE_ACTIVATION_2.json').read_text());a.pop('source_packet',None)
src=D/row['source_path'];audit=D/row['audit_path'];assert pin(src)['sha256']==row['source_sha256'] and pin(audit)['sha256']==row['audit_sha256']
a.update(module=module,source_commit='4cc707354b55832949d3f0ed6aa1e784744ef79c',output=str(R/'research_cache/actual_remaining_native'/f'{v.index:02d}'/'attempt1'),source=pin(src),audit=pin(audit),endpoints=pin(D/row['metadata_path']),endpoint_names=row['endpoints'],dependencies=deps,scope=dict(new_modules=1,full_endpoints=row['full_endpoint_count'],max_native=3,old_modules=len(order),old_native=0,closure=len(order)+1),dependency_status='Exact frozen-controller transitive suppliers copied. Old64 admitted; AfterFirstFour original compile/replay and corrected full2 audit passed; earlier remaining targets require their own successful original3. No old native reruns.',review='Unchanged source/full audit from independently reviewed LOCAL13 control8de711; scope narrowed to this still-unattempted target. Whole new13 source cohort remains unchanged. Original first-target audit failure and native0 wrapper failure preserved.',prior_failure=None,task=dict(id='p196-one-low-two-back-odd-seven-eight-successors-r91',fence=1),original_controller=dict(source_owner='4cc707354b55832949d3f0ed6aa1e784744ef79c',control=pin(D/'control.json'),module_index=v.index,scope='One next target only, strict original order; no batch native or admission inferred'),after_first_four_corrected_audit=pin(R/'research_cache/after_first_four_audit_native/attempt2/RESULT.json'))
a['corrected_dependency11']={'source_owner':'b5f3d0c751eb982ebaa24cb14e8e4848a0ae6c1a','repair':pin(R/'research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json'),'actual_original':pin(R/'research_cache/actual_remaining_native/11/attempt2/RESULT.json'),'preserved_failure':pin(R/'research_cache/actual_remaining_native/11/attempt1/RESULT.json'),'selection':'Explicit repaired11 original source/object; source/audit only gained one let delimiter each, proof and full statement unchanged.'}
assert json.loads((R/'research_cache/actual_remaining_native/11/attempt2/RESULT.json').read_text())['source_sha256']=='8966f2eb278f4fa481fa9eb7431987e55a7b5390a1a2403669c608f36ebda809'
f=R/'recovery'/f'ACTUAL_REMAINING_{v.index:02d}_ACTIVATION_1.json';assert not f.exists();f.write_text(json.dumps(a,indent=2)+'\n');print(json.dumps(dict(pin=pin(f),content=f.read_text(),new_module=module,old_modules=len(order))))
