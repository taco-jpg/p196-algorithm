from pathlib import Path
import json,re,hashlib,argparse
p=argparse.ArgumentParser();p.add_argument('--folder',required=True);p.add_argument('--owner',required=True);p.add_argument('--output',required=True);p.add_argument('--activation',required=True);p.add_argument('--provider',action='append',required=True);p.add_argument('--review',required=True);v=p.parse_args()
R=Path('/workspace/scratch/ab208c869d0b');D=R/v.folder;packet=json.loads((D/'SOURCE_PACKET.json').read_text());meta=json.loads((D/'ENDPOINTS.json').read_text());module=packet['module'];roots=[R/x for x in v.provider]
def pin(f):
 b=f.read_bytes();return dict(local_path=str(f),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
order=[];seen=set()
def visit(m):
 if m in seen:return
 seen.add(m);rel=m.replace('.','/');choices=[(r/(rel+'.lean'),r/(rel+'.olean')) for r in roots];choices=[(s,o) for s,o in choices if s.is_file() and o.is_file()];assert choices,('missing actual source/object provider',m)
 # Ambiguous provider bytes are rejected before a new process starts.
 assert len({(pin(s)['sha256'],pin(o)['sha256']) for s,o in choices})==1,('provider ambiguity',m)
 s,o=choices[0]
 for line in re.findall(r'^import\s+([^\n]+)',s.read_text(),re.M):
  for dep in line.split():
   if dep.startswith('P196.'):visit(dep)
 order.append((m,s,o))
source=D/packet.get('source_path',module.split('.')[-1]+'.lean.txt');audit=D/packet.get('audit_path','ImportedAudit.lean.txt')
for line in re.findall(r'^import\s+([^\n]+)',source.read_text(),re.M):
 for dep in line.split():
  if dep.startswith('P196.'):visit(dep)
deps=[]
for m,s,o in order:
 for f in [s,o,s.with_suffix('.trace')]:
  if f.exists():q=pin(f);q['original_local_path']=q.pop('local_path');q['path']=m.replace('.','/')+f.suffix;deps.append(q)
assert pin(source)['sha256']==packet['source']['sha256'] and pin(audit)['sha256']==packet['audit']['sha256']
a=json.loads((R/'recovery/SEVEN_ADVANCE_ACTIVATION_2.json').read_text());a.update(module=module,source_commit=v.owner,output=str(R/v.output),source=pin(source),audit=pin(audit),endpoints=pin(D/'ENDPOINTS.json'),endpoint_names=[x['fully_qualified_name'] for x in meta['endpoints']],source_packet=pin(D/'SOURCE_PACKET.json'),dependencies=deps,scope=dict(new_modules=1,full_endpoints=len(meta['endpoints']),max_native=3,old_modules=len(order),old_native=0,closure=len(order)+1),prior_failure=None,review=v.review,dependency_status='Literal import closure; exact compiled source/object providers copied, no old native work. New outputs remain subject to complete stage and full-type verification.')
assert len(set(a['endpoint_names']))==len(a['endpoint_names']) and all(x.startswith(module+'.') for x in a['endpoint_names'])
f=R/'recovery'/v.activation;assert not f.exists();f.write_text(json.dumps(a,indent=2)+'\n');print(json.dumps(dict(pin=pin(f),content=f.read_text(),module=module,old_modules=len(order))))
