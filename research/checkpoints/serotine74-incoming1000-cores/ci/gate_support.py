#!/usr/bin/env python3
"""Derived from the proven r74 controller; no helper mode invokes Lean."""
import hashlib, io, json, math, os, re, subprocess, sys, time
import urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
R=Path.cwd(); P=Path(__file__).resolve().parent
M=json.loads((P/'gate_manifest.json').read_text())
O=Path(os.environ['RUNNER_TEMP'])/'r74-core-gate'; O.mkdir(parents=True,exist_ok=True)

def h(b): return hashlib.sha256(b).hexdigest()
def save(n,v): (O/n).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def require(ok,message):
 if not ok: raise RuntimeError(message)
def git(*args): return subprocess.check_output(['git',*args],cwd=R,text=True).strip()
def blob(p):
 b=p.read_bytes(); return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def role_path(mod,role):
 stem=mod.replace('.','/')
 if role=='source': return 'lean/'+stem+'.lean'
 if role in M['required_ir_companions']: return 'lean/.lake/build/ir/'+stem+role
 require(role in M['companions'],'Unknown product role')
 return 'lean/.lake/build/lib/lean/'+stem+role

def readiness():
 errors=[]
 if M['readiness'].get('ready') is not True: errors.append('Inactive: exact owner17 IR export member validation is pending')
 if M['readiness'].get('state')!='READY_EXACT_ORIGINAL_PRODUCTS': errors.append('Readiness state is not READY_EXACT_ORIGINAL_PRODUCTS')
 if M.get('allow_dependency_reconstruction') is not False or M.get('reconstruction_modules')!=[]: errors.append('Dependency reconstruction is outside this gate')
 roles={'source',*M['companions'],*M['required_ir_companions']}; available=set()
 for name in M['archive_restore_order']:
  a=M['archives'][name]
  if a.get('status')!='PINNED_ORIGINAL': errors.append('Unpinned archive: '+name)
  if not isinstance(a.get('bytes'),int) or a['bytes']<=0: errors.append('Missing actual archive size: '+name)
  if not re.fullmatch(r'[0-9a-f]{64}',a.get('sha256') or ''): errors.append('Missing actual archive digest: '+name)
  if 'embedded_path' in a:
   ep=R/a['embedded_path']
   if not ep.is_file() or ep.stat().st_size!=a['bytes'] or h(ep.read_bytes())!=a['sha256']: errors.append('Embedded original archive mismatch: '+name)
  elif 'parent' in a:
   if a['parent'] not in available or not a.get('member'): errors.append('Invalid nested archive binding: '+name)
  elif not isinstance(a.get('artifact_id'),int) or a['artifact_id']<=0: errors.append('Missing actual artifact ID: '+name)
  available.add(name)
 if available!=set(M['archives']): errors.append('Archive restore order mismatch')
 for mod,pin in M['dependencies'].items():
  if set(pin['products'])!=roles: errors.append('Product role set mismatch: '+mod)
  for role in roles:
   q=pin['products'].get(role)
   if not isinstance(q,dict): errors.append('Pending original product: '+mod+role); continue
   if q.get('archive') not in available or not q.get('member'): errors.append('Unbound product: '+mod+role)
   if not isinstance(q.get('bytes'),int) or q['bytes']<0: errors.append('Missing product size: '+mod+role)
   if not re.fullmatch(r'[0-9a-f]{64}',q.get('sha256') or ''): errors.append('Missing product digest: '+mod+role)
 save('readiness.json',{'status':'failed' if errors else 'passed','errors':errors,'native_invocations_by_helper':0})
 require(not errors,'; '.join(errors))

def contract():
 readiness()
 require(git('rev-parse',M['base_commit']+'^{commit}')==M['base_commit'],'Comparison base mismatch')
 for path,pin in M['policy_git_blobs'].items():
  require((R/path).is_file() and blob(R/path)==pin,'Canonical policy mismatch: '+path)
 for path,pin in M['frozen_files'].items():
  require((R/path).is_file() and h((R/path).read_bytes())==pin,'Frozen file mismatch: '+path)
 require((R/'lean/lean-toolchain').read_text().strip()==M['toolchain'],'Toolchain mismatch')
 delta=subprocess.check_output(['git','diff','--name-only','--no-renames','-z',M['base_commit'],'--'],cwd=R)
 delta+=subprocess.check_output(['git','ls-files','--others','--exclude-standard','-z'],cwd=R)
 paths={p for p in delta.decode().split('\0') if p}
 require(not(paths & set(M['policy_git_blobs'])),'Canonical policy path changed')
 require({p for p in paths if p.startswith('lean/P196/') and p.endswith('.lean')}==set(M['target_sources']),'Changed Lean scope is not exactly four original targets')
 require({p for p in paths if p.startswith('lean/registry.d/') and p.endswith('.json')}=={M['registry']},'Old registry change or extra registry project')
 reg=json.loads((R/M['registry']).read_text()); require(set(reg)=={M['project']},'Registry project mismatch'); project=reg[M['project']]
 require(project['modules']==M['registry_modules'] and project['roots']==M['registry_roots'],'Registry modules/roots mismatch')
 require(project['endpoints']==M['endpoints'] and 'endpoint_modules' not in project,'Registry endpoint interface mismatch')
 require(set(project['roots'])==set(project['modules'])==set(M['target_modules']),'Registry includes an inherited build root')
 require(len(M['target_modules'])==4 and len(M['endpoints'])==len(set(M['endpoints']))==23,'Four-module/23-endpoint scope mismatch')
 require(len(M['dependencies'])==18 and set(M['reuse_modules'])==set(M['dependencies']),'Eighteen reused imports mismatch')
 require(set(M['dependencies']).isdisjoint(M['target_modules']),'Inherited and new module overlap')
 sys.path.insert(0,str(R/'tools')); from lean_source import imports
 found=set(); todo=list(M['target_modules'])
 while todo:
  mod=todo.pop()
  if mod in found: continue
  found.add(mod)
  todo.extend(m for m in imports((R/role_path(mod,'source')).read_text()) if m.startswith('P196.'))
 require(found==set(M['dependencies'])|set(M['target_modules']),'Original import closure changed')

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,*args): return None

def fetch_original(a):
 url='https://api.github.com/repos/'+M['repository']+'/actions/artifacts/'+str(a['artifact_id'])+'/zip'
 q=urllib.request.Request(url,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json'})
 try: response=urllib.request.build_opener(NoRedirect).open(q,timeout=60)
 except urllib.error.HTTPError as e:
  if e.code not in (301,302,303,307,308): raise RuntimeError('Artifact API HTTP '+str(e.code)) from None
  location=e.headers.get('Location',''); parts=urllib.parse.urlsplit(location)
  require(parts.scheme=='https' and parts.netloc and not parts.username and not parts.password,'Invalid artifact redirect')
  response=urllib.request.urlopen(location,timeout=60)
 with response: return response.read(a['bytes']+1)

def restore():
 contract(); archives={}; receipts={}
 for name in M['archive_restore_order']:
  a=M['archives'][name]
  if 'embedded_path' in a: data=(R/a['embedded_path']).read_bytes()
  elif 'parent' in a: data=archives[a['parent']].read(a['member'])
  else: data=fetch_original(a)
  require(len(data)==a['bytes'] and h(data)==a['sha256'],'Original ZIP identity mismatch: '+name)
  (O/('original-'+name+'.zip')).write_bytes(data)
  z=zipfile.ZipFile(io.BytesIO(data)); require(len(z.namelist())==len(set(z.namelist())),'Duplicate ZIP member: '+name)
  require(z.testzip() is None,'Corrupt original ZIP: '+name); archives[name]=z
  receipts[name]={'bytes':len(data),'sha256':h(data),'artifact_id':a.get('artifact_id'),'parent':a.get('parent'),'member':a.get('member'),'embedded_path':a.get('embedded_path')}
 staged={}; rows={}
 for mod,pin in M['dependencies'].items():
  products={}
  for role,q in pin['products'].items():
   b=archives[q['archive']].read(q['member'])
   require(len(b)==q['bytes'] and h(b)==q['sha256'],'Original product mismatch: '+mod+role); products[role]=b
  require(products['source']==(R/role_path(mod,'source')).read_bytes(),'Original source differs from checkout: '+mod)
  key=h(M['toolchain'].encode()+products['.olean']+products['.trace'])
  require(key==pin['accepted_key'],'Original accepted object/trace mismatch: '+mod)
  staged[mod]=products; rows[mod]={'key':key,'products':{r:{'sha256':h(b),'bytes':len(b)} for r,b in products.items()}}
 # Bind every original member before writing any restored checkout output.
 for mod,products in staged.items():
  for role,b in products.items():
   if role=='source': continue
   dest=R/role_path(mod,role); dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(b)
 save('artifact-restore.json',{'status':'passed','archives':receipts,'records':rows,'native_invocations_by_helper':0,'ledger_modified_by_helper':False})

def records(modules):
 rows={}
 for mod in modules:
  products={}; missing=[]; data={}
  for role in ['source',*M['companions'],*M['required_ir_companions']]:
   path=R/role_path(mod,role)
   if not path.is_file(): missing.append(role); continue
   data[role]=path.read_bytes(); products[role]={'sha256':h(data[role]),'bytes':len(data[role])}
  key=h(M['toolchain'].encode()+data['.olean']+data['.trace']) if {'.olean','.trace'}<=data.keys() else None
  rows[mod]={'products':products,'missing':missing,'key':key}
 return rows

def archive_products(name,modules):
 included={}; path=O/name
 with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED) as z:
  for mod in modules:
   for role in ['source',*M['companions'],*M['required_ir_companions']]:
    rel=role_path(mod,role); src=R/rel
    if src.is_file():
     b=src.read_bytes(); z.writestr(rel,b); included[rel]={'sha256':h(b),'bytes':len(b)}
 return {'sha256':h(path.read_bytes()),'bytes':path.stat().st_size,'members':included}

def check(stage):
 contract(); rows=records(M['dependencies']); errors=[]; built=[]
 for mod,pin in M['dependencies'].items():
  row=rows[mod]
  if row['missing']: errors.append('Missing original products: '+mod+' '+repr(row['missing']))
  for role,q in pin['products'].items():
   if row['products'].get(role)!={'sha256':q['sha256'],'bytes':q['bytes']}: errors.append('Pinned original product differs: '+mod+role)
  if row['key']!=pin['accepted_key']: errors.append('Original accepted replay key differs: '+mod)
 if stage=='after':
  before=json.loads((O/'dependencies-before.json').read_text())
  require(before['status']=='passed','Before-native dependency preflight did not pass')
  for mod in M['dependencies']:
   if rows[mod]!=before['records'][mod]: errors.append('Inherited dependency bytes changed: '+mod)
  log=Path(os.environ['RUNNER_TEMP'])/'r17-full-lake-build.log'
  if not log.is_file(): errors.append('Original complete Lake transcript missing')
  else:
   built=sorted(set(re.findall(r'\b(?:Built|Building|Rebuilding) (P196\.[A-Za-z0-9_.]+)',log.read_text(errors='replace'))))
   outside=set(built)-set(M['target_modules'])
   if outside: errors.append('Lake built outside four new targets: '+repr(sorted(outside)))
  invocations=Path(os.environ['RUNNER_TEMP'])/'r17-lake-build-invocations.jsonl'
  if not invocations.is_file(): errors.append('Original Lake invocation receipt missing')
  else:
   observed=[json.loads(line) for line in invocations.read_text().splitlines() if line.strip()]
   target_calls=[v for v in observed if Path(v['cwd']).resolve()==(R/'lean').resolve()]
   if len(target_calls)!=1 or target_calls[0]['command'][1:]!=['build',*M['requested_build_modules']]:
    errors.append('Original Lake observer did not record exactly the four-target canonical build')
 save('dependencies-'+stage+'.json',{'status':'failed' if errors else 'passed','records':rows,'errors':errors,'observed_built_p196_modules':built,'native_invocations_by_helper':0,'ledger_modified_by_helper':False})
 archive_products('dependency-products-'+stage+'.zip',M['dependencies'])
 if stage=='after': save('target-products-after.json',{'status':'observed_actual_outputs','records':records(M['target_modules'])})
 require(not errors,'; '.join(errors))

def budget(mode):
 path=O/'native-budget.json'
 if mode=='budget-begin':
  require(not path.exists(),'Native budget was already started')
  save('native-budget.json',{'started_monotonic':time.monotonic(),'limit_seconds':M['resources']['native_wall_seconds_total']})
 else:
  data=json.loads(path.read_text()); elapsed=time.monotonic()-data['started_monotonic']
  if mode=='budget-remaining':
   remaining=math.floor(data['limit_seconds']-elapsed); require(remaining>0,'Native wall budget exhausted'); print(remaining)
  elif mode=='budget-finish':
   data.update(finished_monotonic=time.monotonic(),elapsed_seconds=elapsed,within_budget=elapsed<=data['limit_seconds']); save('native-budget.json',data)
  else: raise RuntimeError('Unknown budget mode')

def final():
 contract(); r=json.loads((O/'verification.json').read_text())
 require(r['status']=='passed' and r['mode']=='changed' and r['base']==M['base_commit'],'Canonical verifier did not pass the exact changed scope')
 require(r['source_commit']==git('rev-parse','HEAD'),'Canonical report source commit mismatch')
 require(r['requested_build_modules']==M['requested_build_modules'] and r['requested_audit_projects']==[M['project']],'Canonical selected scope differs')
 require(all(r['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms']),'A canonical phase is incomplete')
 replay=r['phases']['kernel_replay']
 require(replay['module_count']==4 and replay['incomplete_count']==0 and replay['requested_replay_count']==M['require_fresh_replay_count'] and replay['accepted_unchanged_count']==0,'Four fresh canonical target replays were not recorded')
 require(set(replay['accepted_module_keys'])==set(M['target_modules']),'Canonical replay key set differs')
 actual=records(M['target_modules'])
 for mod,pin in M['targets'].items():
  require(not actual[mod]['missing'],'Incomplete actual target products: '+mod)
  require(actual[mod]['products']['source']['sha256']==pin['source_sha256'],'Target source changed: '+mod)
  require(actual[mod]['key']==replay['accepted_module_keys'][mod],'Accepted target object/trace differs from actual outputs: '+mod)
 require(json.loads((O/'dependencies-after.json').read_text())['status']=='passed','Inherited output preservation failed')
 require(r['phases']['axioms']['endpoint_entries_checked']==23,'Canonical endpoint count differs')
 require(set(r['endpoint_audits'])=={M['project']},'Canonical endpoint project set differs')
 audit=r['endpoint_audits'][M['project']]
 require(audit['requested']==M['endpoints'] and set(audit['observed_axioms'])==set(M['endpoints']),'Canonical endpoint names differ')
 allowed=set(json.loads((R/'lean/registry.json').read_text())['allowed_axioms'])
 require(allowed=={'propext','Classical.choice','Quot.sound'},'Canonical axiom policy differs')
 require(all(set(v)<=allowed for v in audit['observed_axioms'].values()),'Unexpected canonical endpoint axiom')
 require((O/'imported-type-audit.exitcode').read_text().strip()=='0','Explicit imported type audit failed or is absent')
 output=(O/'imported-type-audit.log').read_text().replace('\n ',' ')
 ax=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
 observed={m.group(1):[a.strip() for a in (m.group(2) or '').split(',') if a.strip()] for m in ax.finditer(output)}
 require(set(observed)==set(M['endpoints']) and all(set(v)<=allowed for v in observed.values()),'Explicit 23-statement audit names/axioms differ')
 require(json.loads((O/'native-budget.json').read_text()).get('within_budget') is True,'Combined native wall budget exceeded')
 save('scope-confirmation.json',{'status':'passed','target_modules':M['target_modules'],'endpoint_count':23,'accepted_module_keys':replay['accepted_module_keys'],'fresh_replays':4,'reused_dependency_count':18,'reconstruction_count':0,'inherited_modules_new_math_credit':0,'explicit_type_audit_axioms':observed,'native_invocations_by_helper':0})

def collect():
 receipt={'status':'ACTUAL_OUTPUT_COLLECTION_ONLY','acceptance_claimed_by_collection':False,'dependencies':archive_products('dependency-products-final.zip',M['dependencies']),'targets':archive_products('target-products-final.zip',M['target_modules']),'actual_dependency_records':records(M['dependencies']),'actual_target_records':records(M['target_modules'])}
 ledger=R/'lean/.lake/kernel-replay-ok.json'
 if ledger.is_file():
  b=ledger.read_bytes(); (O/'actual-kernel-replay-ledger.json').write_bytes(b); receipt['actual_ledger_sha256']=h(b)
 frozen={}
 with zipfile.ZipFile(O/'frozen-inputs.zip','w',zipfile.ZIP_DEFLATED) as z:
  paths=set(M['frozen_files'])|{(P/'gate_manifest.json').relative_to(R).as_posix()}
  for rel in sorted(paths):
   path=R/rel
   if path.is_file():
    b=path.read_bytes();z.writestr(rel,b);frozen[rel]={'sha256':h(b),'bytes':len(b)}
 receipt['frozen_inputs']={'sha256':h((O/'frozen-inputs.zip').read_bytes()),'members':frozen}
 save('collection.json',receipt)

if __name__=='__main__':
 mode=sys.argv[1]
 try:
  if mode=='ready': contract()
  elif mode=='restore': restore()
  elif mode in ('before','after'): check(mode)
  elif mode.startswith('budget-'): budget(mode)
  elif mode=='final': final()
  elif mode=='collect': collect()
  else: raise RuntimeError('Unknown helper mode')
 except Exception as e:
  detail=str(e) if mode!='restore' or isinstance(e,(AssertionError,RuntimeError)) else type(e).__name__
  save('failure-'+mode+'.json',{'status':'failed','error_type':type(e).__name__,'error':detail,'native_invocations_by_helper':0})
  print(detail,file=sys.stderr); raise SystemExit(1)
