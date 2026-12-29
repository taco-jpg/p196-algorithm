from pathlib import Path
import json,hashlib
root=Path('/workspace/scratch/0650993c5835/.root-epsilon-native')
a=json.loads((root/'G7Reachable530Input.json').read_text())
def ident(b):
 return {'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
def checked(path,want):
 b=Path(path).read_bytes();got=ident(b)
 for k in ['bytes','git_blob','sha256']:assert got[k]==want[k],(path,k)
 return b.decode()
def imports(s):
 return [m for line in s.splitlines() if line.startswith('import ') for m in line.split('--',1)[0].split()[1:]]
ctx=json.loads(checked(a['context']['path'],a['context']['identity']))
source=checked(a['root_source']['path'],a['root_source']['identity'])
base={p['module']:p for p in ctx['providers']};new={p['module']:p for p in a['accepted']}
assert len(new)==len(a['accepted'])
nodes={};standard=set();visiting=set()
def visit(m):
 if m in ['Std','Lean']:standard.add(m);return
 if m in nodes:return
 assert m not in visiting,('cycle',m)
 visiting.add(m)
 if m in new:
  p=new[m];rb=Path(p['receipt_path']).read_bytes();r=json.loads(rb)
  assert r['status']=='PASS' and r['module']==m
  assert len(r['stages'])==3 and all(x['returncode']==0 for x in r['stages'])
  s=checked(r['source']['path'],r['source']['identity'])
  row={'module':m,'kind':'accepted_overlay','imports':imports(s),'source':r['source']['identity'],'object':r['object']['identity'],'receipt':ident(rb),'original_plan':p}
 else:
  assert m in base,('unbound import',m)
  p=base[m];src=p['members']['source'];s=checked(src['context_path'],src['identity']);im=imports(s)
  assert im==p['imports'],('import list',m,im,p['imports'])
  row={'module':m,'kind':'original_provider','imports':im,'source':src['identity'],'object':p['members']['object']['identity']}
 for d in row['imports']:visit(d)
 nodes[m]=row;visiting.remove(m)
roots=imports(source)
for m in roots:visit(m)
overlay=[p for p in a['accepted'] if p['module'] in nodes and nodes[p['module']]['kind']=='accepted_overlay']
providers=[p for p in ctx['providers'] if p['module'] in nodes and nodes[p['module']]['kind']=='original_provider']
subset={k:v for k,v in ctx.items() if k!='providers'}
subset.update(providers=providers,provider_count=len(providers),schema='p196.authenticated-g7-reachable-provider-context530.v1',parent_context=a['context']['identity'],qualification='Exact unchanged provider rows restricted to complete source import closure; accepted overlay sources/objects/receipts and Std/Lean runtime leaves unchanged. No native call or new acceptance.')
report={'schema':'p196.g7-reachable-provider-selection530.v1','status':'CONTROL_ONLY_NATIVE_PENDING','root_source':a['root_source'],'root_imports':roots,'original_context':a['context'],'original_overlay_count':len(a['accepted']),'selected_overlay_count':len(overlay),'original_provider_count':len(ctx['providers']),'selected_provider_count':len(providers),'standard_leaves':sorted(standard),'nodes':[nodes[k] for k in sorted(nodes)],'accepted_overlay':overlay,'all_selected_provider_rows_unchanged':all(p==base[p['module']] for p in providers),'all_selected_overlay_rows_unchanged':all(p==new[p['module']] for p in overlay),'source_full_audit_and_proof_bytes_changed':False,'resource_caps_changed':False,'driver_changed':False,'native_calls':0,'qualification':'Complete explicit import closure can reduce unused search paths and identity work. Previous timeout cause and runtime benefit remain unestablished.'}
(root/'G7Reachable530Context.json').write_text(json.dumps(subset,indent=2)+'\n')
report['selected_context_identity']=ident((root/'G7Reachable530Context.json').read_bytes())
(root/'G7Reachable530Selection.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['root_imports','original_overlay_count','selected_overlay_count','original_provider_count','selected_provider_count','selected_context_identity']}))
