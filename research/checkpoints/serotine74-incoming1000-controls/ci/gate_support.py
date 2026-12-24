#!/usr/bin/env python3
"""Read-only proof input checks and exact original artifact restoration; no Lean calls."""
import hashlib,json,os,subprocess,sys,urllib.request,urllib.error,urllib.parse,zipfile
from pathlib import Path
R=Path.cwd(); P=Path(__file__).resolve().parent
M=json.loads((P/'gate_manifest.json').read_text())
O=Path(os.environ['RUNNER_TEMP'])/'r74-gate'; O.mkdir(parents=True,exist_ok=True)
def h(b): return hashlib.sha256(b).hexdigest()
def save(n,v): (O/n).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def blob(p):
 b=p.read_bytes(); return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,*args): return None

def restore():
 for a in M['original_artifacts']:
  url='https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/'+str(a['id'])+'/zip'
  q=urllib.request.Request(url,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json'})
  try: response=urllib.request.build_opener(NoRedirect).open(q,timeout=60)
  except urllib.error.HTTPError as e:
   if e.code not in (301,302,303,307,308): raise RuntimeError('Artifact API HTTP '+str(e.code)) from None
   location=e.headers.get('Location',''); parts=urllib.parse.urlsplit(location)
   assert parts.scheme=='https' and parts.netloc and not parts.username and not parts.password
   response=urllib.request.urlopen(location,timeout=60)
  with response: data=response.read(a['bytes']+1)
  assert len(data)==a['bytes'] and h(data)==a['sha256'], 'Original ZIP identity mismatch'
  archive=O/('original-'+str(a['id'])+'.zip'); archive.write_bytes(data)
  rows={}
  with zipfile.ZipFile(archive) as z:
   assert z.testzip() is None
   def read(rel):
    ns=[n for n in z.namelist() if n==rel or n.endswith('/'+rel)]
    assert len(ns)==1, 'Missing/ambiguous original member '+rel
    return z.read(ns[0])
   for mod in a['modules']:
    rel=mod.replace('.','/'); pin=M['dependencies'][mod]
    src=read('lean/'+rel+'.lean')
    assert h(src)==pin['source_sha256'] and src==(R/'lean'/f'{rel}.lean').read_bytes()
    products={s:read('lean/.lake/build/lib/lean/'+rel+s) for s in M['companions']}
    key=h(M['toolchain'].encode()+products['.olean']+products['.trace'])
    assert key==pin['accepted_key'], mod
    for s,b in products.items():
     dest=R/'lean/.lake/build/lib/lean'/(rel+s); dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(b)
    if a['include_ir']:
     for suffix in M['required_ir_companions']:
      part=read('lean/.lake/build/ir/'+rel+suffix)
      dest=R/'lean/.lake/build/ir'/(rel+suffix); dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(part)
      products[suffix]=part
    rows[mod]={'key':key,'products':{s:h(b) for s,b in products.items()}}
  save('artifact-restore-'+str(a['id'])+'.json',{'status':'passed','artifact_id':a['id'],'archive_sha256':h(data),'records':rows,'native_invocations':0,'ledger_modified':False})
  print('Pinned original artifact',a['id'],'restored for',len(a['modules']),'imports.')

def check(stage):
 errors=[]; rows={}
 for path,pin in M['policy_git_blobs'].items():
  if not (R/path).is_file() or blob(R/path)!=pin: errors.append('Policy mismatch: '+path)
 for path,pin in M['frozen_files'].items():
  if not (R/path).is_file() or h((R/path).read_bytes())!=pin: errors.append('Frozen input mismatch: '+path)
 assert (R/'lean/lean-toolchain').read_text().strip()==M['toolchain']
 changes=subprocess.check_output(['git','diff','--name-only','--no-renames','-z',M['base_commit'],'--']).decode()
 changes+=subprocess.check_output(['git','ls-files','--others','--exclude-standard','-z']).decode()
 paths=set(filter(None,changes.split('\0')))
 if {p for p in paths if p.startswith('lean/P196/') and p.endswith('.lean')}!={M['target_source']}: errors.append('Changed Lean scope is not exactly one target')
 if {p for p in paths if p.startswith('lean/registry.d/') and p.endswith('.json')}!={M['registry']}: errors.append('Registry scope is not the sole new project')
 registry=json.loads((R/M['registry']).read_text()); project=registry.get(M['project'],{})
 assert set(registry)=={M['project']} and project.get('modules')==M['registry_modules']
 assert project.get('roots')==M['registry_roots'] and project.get('endpoints')==M['endpoints']
 assert 'endpoint_modules' not in project
 assert set(project['roots'])==set(project['modules'])==set(M['requested_build_modules'])
 sys.path.insert(0,str(R/'tools')); from lean_source import imports
 found=set(); todo=[M['target_module']]
 while todo:
  mod=todo.pop()
  if mod in found: continue
  found.add(mod)
  todo.extend(m for m in imports((R/'lean'/(mod.replace('.','/')+'.lean')).read_text()) if m.startswith('P196.'))
 assert found==set(M['dependencies'])|{M['target_module']}, 'Dependency closure changed'
 assert set(M['reuse_modules']).isdisjoint(M['reconstruction_modules'])
 assert set(M['reuse_modules'])|set(M['reconstruction_modules'])==set(M['dependencies'])
 for mod,pin in M['dependencies'].items():
  rel=mod.replace('.','/'); src=(R/'lean'/(rel+'.lean')).read_bytes()
  row={'matches_original_accepted_key':False,'source_sha256':h(src),'mode':'reuse' if mod in M['reuse_modules'] else 'necessary_reconstruction'}
  if h(src)!=pin['source_sha256']: errors.append('Original source mismatch: '+mod)
  try:
   products={s:(R/'lean/.lake/build/lib/lean'/(rel+s)).read_bytes() for s in M['companions']}
   key=h(M['toolchain'].encode()+products['.olean']+products['.trace'])
   ir_products={s:(R/'lean/.lake/build/ir'/(rel+s)).read_bytes() for s in M['required_ir_companions']}
   row.update(source_sha256=h(src),key=key,products={s:h(b) for s,b in products.items()},ir_products={s:h(b) for s,b in ir_products.items()})
   row['matches_original_accepted_key']=h(src)==pin['source_sha256'] and key==pin['accepted_key']
  except OSError as e: row['error']=str(e)
  if mod in M['reuse_modules'] and not row['matches_original_accepted_key']: errors.append('Original reused dependency missing/mismatched: '+mod)
  if stage=='after' and mod in M['reconstruction_modules'] and 'error' in row: errors.append('Reconstruction outputs incomplete: '+mod)
  rows[mod]=row
 if stage=='after':
  before=json.loads((O/'dependencies-before.json').read_text())['records']
  for mod in M['reuse_modules']:
   if rows[mod]!=before[mod]: errors.append('Reused dependency products changed: '+mod)
  log=Path(os.environ['RUNNER_TEMP'])/'r17-full-lake-build.log'
  if not log.is_file(): errors.append('Full original Lake transcript missing')
  else:
   rebuilt={line.split('Built ',1)[1].split()[0] for line in log.read_text(errors='replace').splitlines() if 'Built P196.' in line}
   if rebuilt-set(M['requested_build_modules']): errors.append('Lake rebuilt outside explicit scope: '+repr(sorted(rebuilt-set(M['requested_build_modules']))))
 save('dependencies-'+stage+'.json',{'status':'failed' if errors else 'passed','records':rows,'errors':errors,'native_invocations':0,'ledger_modified':False})
 print(json.dumps({'stage':stage,'dependency_count':len(rows),'errors':errors}))
 if stage in ('before','after'):
  with zipfile.ZipFile(O/('dependency-products-'+stage+'.zip'),'w',zipfile.ZIP_DEFLATED) as z:
   for mod in M['dependencies']:
    rel=mod.replace('.','/')
    paths=['lean/'+rel+'.lean']+['lean/.lake/build/lib/lean/'+rel+s for s in M['companions']]
    paths+=['lean/.lake/build/ir/'+rel+s for s in M['required_ir_companions']]
    for path in paths:
     if (R/path).is_file(): z.write(R/path,path)
 if errors: raise SystemExit(1)

def final():
 r=json.loads((O/'verification.json').read_text()); replay=r['phases']['kernel_replay']
 assert r['status']=='passed' and r['mode']=='changed'
 assert r['requested_build_modules']==M['requested_build_modules'] and r['requested_audit_projects']==[M['project']]
 assert r['phases']['axioms']['endpoint_entries_checked']==7
 assert replay['module_count']==len(M['requested_build_modules']) and replay['incomplete_count']==0
 assert set(replay['accepted_module_keys'])==set(M['requested_build_modules'])
 after=json.loads((O/'dependencies-after.json').read_text()); assert after['status']=='passed'
 for mod in M['reconstruction_modules']:
  assert replay['accepted_module_keys'][mod]==after['records'][mod]['key']
 save('scope-confirmation.json',{'status':'passed','new_module':M['target_module'],'new_endpoint_count':7,'reconstructed_old_modules':M['reconstruction_modules'],'old_modules_new_math_credit':0,'fresh_replays':replay['requested_replay_count'],'accepted_reuses':replay['accepted_unchanged_count'],'accepted_module_keys':replay['accepted_module_keys'],'native_invocations':0})

if __name__=='__main__':
 mode=sys.argv[1]
 try:
  if mode=='restore': restore()
  elif mode in ('before','after'): check(mode)
  elif mode=='final': final()
  else: raise ValueError('Unknown helper mode')
 except Exception as e:
  detail=str(e) if mode!='restore' or isinstance(e,(AssertionError,RuntimeError)) else type(e).__name__
  save('failure-'+mode+'.json',{'status':'failed','error_type':type(e).__name__,'error':detail,'native_invocations':0})
  print(detail,file=sys.stderr); raise SystemExit(1)
