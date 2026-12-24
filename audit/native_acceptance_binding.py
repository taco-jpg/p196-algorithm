#!/usr/bin/env python3
"""Bind the two completed 0409 intakes; no Lean execution or repository imports."""
import argparse,hashlib,io,json,os,pathlib,re,subprocess,urllib.error,urllib.request,zipfile
UPSTREAM='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'
ORGANIZATION='63bb16e2e44e6bcbabf248af17df54ec40fcd269'
PRIOR_SOURCE='4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13'
PRIOR_BINDING='docs/audit/boolean_intake_binding.json'
PRIOR_HASH='1207672e034b5b5a384043c731b35ce601098e1f916e02440f0c9fbb596f8b74'
OUTPUT='docs/audit/native_acceptance_intake_binding.json'
REPO='taco-jpg/p196-algorithm'
SPECS=[
 {'project':'Actual196NativeSamples','report_path':'reports/research/Actual196NativeSamples/verification.json','report_git_blob':'cb28f79cb0723d1b607883aec09b2ed4f3b7956d','source_commit':'c3d4d4cc171ff29c0b857eb2eb303be0f1646aac','controller_commit':'d527e9605d3a547a88ec0a58552b318e7b70d408','run_id':51562607937,'job_id':159361303246,'artifact_id':17757299172,'artifact_zip_sha256':'1b3161747805ac4d4be7c6fa1219f85952ed36f140385508375927d2e673faed','modules':108,'endpoints':290,'fresh_replays':108,'accepted_keys':0},
 {'project':'W20ScalarT240Acceptance','report_path':'reports/research/W20ScalarT240Acceptance/verification.json','report_git_blob':'8308aa513631bc9caea2a5fcbd7024d0d750bbc9','source_commit':'92b132fd24e822fe66b126212211f4af77851e6e','controller_commit':'92b132fd24e822fe66b126212211f4af77851e6e','run_id':51561725820,'job_id':159358358832,'artifact_id':17758336904,'artifact_zip_sha256':'ad86f1726f2b9f135f70bc633999f3c19eb49f8f5d78a279aa44d0568cdb78bb','modules':1,'endpoints':3,'fresh_replays':0,'accepted_keys':1}
]
def need(value,message):
 if not value:raise AssertionError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def math_input(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}

def imports(raw):
 import re
 """Read only the Lean header; skip nested block and line comments."""
 result=[];depth=0
 for line in raw.decode().splitlines():
  clean='';i=0
  while i<len(line):
   if depth:
    op=line.find('/-',i);cl=line.find('-/',i)
    if op<0 and cl<0:break
    if op>=0 and (cl<0 or op<cl):depth+=1;i=op+2
    else:depth-=1;i=cl+2
   else:
    if line.startswith('--',i):break
    if line.startswith('/-',i):depth=1;i+=2
    else:clean+=line[i];i+=1
  clean=clean.strip()
  if not clean or clean=='prelude':continue
  if clean=='import':raise AssertionError('Unsupported bare multiline import header')
  if not clean.startswith('import '):break
  tokens=clean.split()[1:]
  assert tokens and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*",t) for t in tokens),clean
  result.extend(tokens)
 return result


def api(path):
 headers={'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'P196-independent-integration-audit'}
 if os.environ.get('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 with urllib.request.urlopen(urllib.request.Request('https://api.github.com/repos/'+REPO+'/'+path,headers=headers),timeout=60) as response:return json.load(response)
def download_artifact(artifact_id):
 class NoRedirect(urllib.request.HTTPRedirectHandler):
  def redirect_request(self,req,fp,code,msg,headers,newurl):return None
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-independent-integration-audit'}
 if os.environ.get('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 request=urllib.request.Request('https://api.github.com/repos/'+REPO+'/actions/artifacts/'+str(artifact_id)+'/zip',headers=headers)
 try:
  with urllib.request.build_opener(NoRedirect).open(request,timeout=60) as response:return response.read()
 except urllib.error.HTTPError as error:
  if error.code not in (301,302,303,307,308):raise
  location=error.headers['Location'];need(location.startswith('https://'),'non-HTTPS artifact location')
  with urllib.request.urlopen(location,timeout=60) as response:return response.read()

def validate(root,evidence_dir,hosted=True):
 root=pathlib.Path(root).resolve();evidence_dir=pathlib.Path(evidence_dir).resolve();evidence_dir.mkdir(parents=True,exist_ok=True)
 def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
 def tree(ref):
  result={}
  for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
   if row:
    meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob source tree');result[p.decode()]=h
  return result
 def ensure_commit(ref):
  if subprocess.run(['git','-C',str(root),'cat-file','-e',ref+'^{commit}'],capture_output=True).returncode:
   subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','--depth=1','origin',ref],check=True)
  need(git('rev-parse',ref+'^{commit}').decode().strip()==ref,'historical source commit differs')
 for ref in [UPSTREAM,ORGANIZATION,PRIOR_SOURCE]+[s['source_commit'] for s in SPECS]:ensure_commit(ref)
 current_paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
 current={p:blob((root/p).read_bytes()) for p in current_paths if math_input(p)}
 previous=tree(ORGANIZATION);old={p:h for p,h in previous.items() if math_input(p)}
 upstream=tree(UPSTREAM)
 need(set(old)<=set(current),'old mathematical input removed')
 need(all(current[p]==h for p,h in old.items()),'earlier mathematical input modified')
 added=set(current)-set(old)
 lean_added={p for p in added if p.endswith('.lean')}
 registry_added={p for p in added if p.startswith('lean/registry.d/')}
 need(len(lean_added)==109 and registry_added=={'lean/registry.d/Actual196NativeSamples.json','lean/registry.d/W20ScalarT240Acceptance.json'} and added==lean_added|registry_added,'unexpected mathematical delta')
 need(all(current[p]==upstream[p] for p in added),'new source bytes differ from pinned upstream')
 prior_raw=(root/PRIOR_BINDING).read_bytes();need(sha(prior_raw)==PRIOR_HASH,'previous completed binding changed');prior=json.loads(prior_raw)
 need(sha(json.dumps(old,sort_keys=True,separators=(',',':')).encode())==prior['current_mathematical_input_fingerprint_sha256'],'previous completed mathematical identity differs')
 current_snapshot={p:blob((root/p).read_bytes()) for p in current_paths}
 def bytes_at(snapshot,p):
  return (root/p).read_bytes() if current_snapshot.get(p)==snapshot[p] else git('cat-file','blob',snapshot[p])
 def registry_at(snapshot):
  merged=json.loads(bytes_at(snapshot,'lean/registry.json'))
  for p in sorted(snapshot):
   if p.startswith('lean/registry.d/') and p.endswith('.json'):
    fragment=json.loads(bytes_at(snapshot,p));need(not(set(fragment)&set(merged['projects'])),'duplicate registry project');merged['projects'].update(fragment)
  return merged
 reg=registry_at(current_snapshot);projects=reg['projects'];oldreg=registry_at(previous)
 need(set(projects)-set(oldreg['projects'])=={'Actual196NativeSamples','W20ScalarT240Acceptance'},'unexpected new registry groups')
 need(all(projects[p]==v for p,v in oldreg['projects'].items()),'old registry contract changed')
 current_sources={p[5:-5].replace('/','.'):sha((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
 toolchain=(root/'lean/lean-toolchain').read_text().strip()
 tool_hashes={p:sha((root/p).read_bytes()) for p in prior['verification_tools_sha256']}
 need(tool_hashes==prior['verification_tools_sha256'],'verifier/helper differs from previous completed gate')
 graph={m:imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in current_sources}
 records=[];covered=set();endpoint_total=0
 for spec in SPECS:
  raw=(root/spec['report_path']).read_bytes();need(blob(raw)==spec['report_git_blob'],'retained canonical report Git identity differs')
  report=json.loads(raw)
  need(report['status']=='passed' and not report['errors'] and report['mode']=='changed','report not a passed changed-source gate')
  need(report['source_commit']==spec['source_commit'] and report['toolchain']==toolchain,'canonical report source/toolchain differs')
  need(set(report['allowed_axioms'])=={'Classical.choice','Quot.sound','propext'},'axiom policy changed')
  need(report['verification_script_sha256']==tool_hashes['tools/verify.py'],'verifier fingerprint differs')
  for name,h in report['verification_support_sha256'].items():need(tool_hashes['tools/'+name]==h,'verifier helper fingerprint differs')
  for phase in ['rules','build','kernel_replay','axioms']:
   value=report['phases'][phase];need(value['status']=='passed' and not value.get('errors',[]),'incomplete canonical phase '+phase)
  need(report['phases']['build']['returncode']==0,'build return code differs')
  selected=report['requested_build_modules'];entry=projects[spec['project']]
  need(len(selected)==len(set(selected))==spec['modules'] and set(selected)==set(entry['modules']),'selected module universe differs')
  need(report['requested_audit_projects']==[spec['project']],'selected project universe differs')
  need(report['phases']['build']['selected_module_count']==len(selected),'selected build count differs')
  replay=report['phases']['kernel_replay']
  need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(spec['modules'],spec['fresh_replays'],spec['accepted_keys'],0),'kernel replay coverage differs')
  need(set(replay['accepted_module_keys'])==set(selected) and all(re.fullmatch('[0-9a-f]{64}',v) for v in replay['accepted_module_keys'].values()),'official accepted module keys incomplete')
  audits=report['endpoint_audits'];need(set(audits)=={spec['project']},'unexpected endpoint audit project');audit=audits[spec['project']]
  need(audit['requested']==entry['endpoints'] and len(audit['requested'])==len(set(audit['requested']))==spec['endpoints'],'requested endpoint identity differs')
  need(set(audit['observed_axioms'])==set(entry['endpoints']) and all(set(v)<={'Classical.choice','Quot.sound','propext'} for v in audit['observed_axioms'].values()),'endpoint axiom coverage or policy differs')
  need(report['phases']['axioms']['endpoint_entries_checked']==spec['endpoints'],'endpoint audit total differs')
  snapshot=tree(spec['source_commit']);srcreg=registry_at(snapshot)
  need(srcreg['projects'][spec['project']]==entry,'current project differs from verified source contract')
  srcmap={p[5:-5].replace('/','.'):sha(bytes_at(snapshot,p)) for p in snapshot if p.startswith('lean/P196/') and p.endswith('.lean')}
  need(srcmap==report['source_modules_sha256'],'retained report source universe/hash map differs from Git')
  registry_hash=sha(json.dumps(srcreg,sort_keys=True).encode())
  need(registry_hash==report['registry_sha256'],'verified source registry hash differs')
  need(report['source_tree_sha256']==sha(json.dumps({'modules':srcmap,'registry':registry_hash,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
  for config in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(snapshot[config]==current[config],'verified configuration differs from current')
  need(report['registered_projects']==len(srcreg['projects']) and report['registered_endpoint_entries']==sum(len(p['endpoints']) for p in srcreg['projects'].values()),'verified global registry totals differ')
  closure=set();todo=list(selected)
  while todo:
   m=todo.pop()
   if m in closure:continue
   need(m in current_sources and current_sources[m]==srcmap.get(m),'selected dependency is not exact current verified source: '+m);closure.add(m)
   for dep in graph[m]:
    if dep.startswith('P196.'):todo.append(dep)

  if hosted:
   run=api('actions/runs/'+str(spec['run_id']));job=api('actions/jobs/'+str(spec['job_id']));artifact=api('actions/artifacts/'+str(spec['artifact_id']))
   need(run['status']=='completed' and run['conclusion']=='success' and run['head_sha']==spec['controller_commit'],'hosted run identity or outcome differs')
   need(job['run_id']==spec['run_id'] and job['conclusion']=='success' and any(step['name']=='Run unchanged source verification gate' and step['conclusion']=='success' for step in job['steps']),'hosted canonical gate did not complete')
   need(artifact['workflow_run']['id']==spec['run_id'] and artifact['digest']=='sha256:'+spec['artifact_zip_sha256'] and not artifact['expired'],'artifact provenance differs')
   payload=download_artifact(spec['artifact_id']);need(sha(payload)==spec['artifact_zip_sha256'],'downloaded artifact digest differs')
   (evidence_dir/(str(spec['artifact_id'])+'.zip')).write_bytes(payload)
   with zipfile.ZipFile(io.BytesIO(payload)) as z:
    report_names=[n for n in z.namelist() if not n.endswith('/') and n.endswith('.json')]
    matching=[n for n in report_names if z.read(n)==raw]
    need(matching,'hosted artifact does not contain the exact retained canonical report; JSON members: '+repr(report_names))
   (evidence_dir/(str(spec['run_id'])+'-metadata.json')).write_text(json.dumps({'run':run,'job':job,'artifact':artifact},indent=2)+'\n')
  else:matching=[]
  record=dict(spec);record.update(report_sha256=sha(raw),report_bytes=len(raw),dependency_closure_modules=len(closure),source_tree_sha256=report['source_tree_sha256'],registry_sha256=report['registry_sha256'],artifact_report_members=matching,run_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id']),job_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id'])+'/job/'+str(spec['job_id']))
  records.append(record);covered.update(selected);endpoint_total+=spec['endpoints']
 need(covered=={p[5:-5].replace('/','.') for p in lean_added} and endpoint_total==293,'added verification union incomplete')
 counts={'active_lean_modules':len(current_sources),'registered_projects':len(projects),'endpoint_registrations':sum(len(p['endpoints']) for p in projects.values()),'unique_endpoint_names':len({e for p in projects.values() for e in p['endpoints']}),'missing_modules':[],'missing_project_contracts':[]}
 need(tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6769,537,11983,11386),'current proof counts differ')
 registry_hash=sha(json.dumps(reg,sort_keys=True).encode())
 current_hash=sha(json.dumps({'modules':current_sources,'registry':registry_hash,'toolchain':toolchain},sort_keys=True).encode())
 correction=prior['metadata_only_exception'];upstream_math={p:h for p,h in upstream.items() if math_input(p)}
 need(set(upstream_math)==set(current),'current mathematical universe differs from upstream')
 differences={p for p in current if current[p]!=upstream_math[p]}
 need(differences=={correction['path']} and upstream_math[correction['path']]==correction['upstream_blob'] and current[correction['path']]==correction['current_blob'],'unexpected proof/config/registry modification')
 binding={'schema_version':1,'status':'passed','current_upstream_commit':UPSTREAM,'organization_parent_commit':ORGANIZATION,'toolchain':toolchain,'current_scope':counts,'current_mathematical_input_count':len(current),'current_mathematical_input_fingerprint_sha256':sha(json.dumps(current,sort_keys=True,separators=(',',':')).encode()),'current_source_tree_sha256':current_hash,'current_registry_sha256':registry_hash,'verification_tools_sha256':tool_hashes,'metadata_only_exception':correction,'verified_baseline':{'binding_path':PRIOR_BINDING,'binding_sha256':PRIOR_HASH,'published_commit':ORGANIZATION,'scope':prior['current_scope']},'completed_current_gates':records,'added_module_count':109,'added_endpoint_registrations':293,'added_sources':[{'path':p,'git_blob':current[p],'sha256':sha((root/p).read_bytes())} for p in sorted(lean_added)],'added_registry_contracts':{name:projects[name] for name in sorted(set(projects)-set(oldreg['projects']))},'dependency_review':{'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'current_reverse_import_closure_size':prior['dependency_review']['current_reverse_import_closure_size']},'pending_modules':[],'pending_endpoint_registrations':[],'no_new_compilation_claimed':True,'limitations':['This is exact-source composition of completed canonical hosted gates, not one new full build.','Archive payload integrity does not establish archived Lean compilation.','The bounded statements do not resolve P196.']}
 return binding
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=pathlib.Path,required=True);parser.add_argument('--evidence-dir',type=pathlib.Path,required=True);parser.add_argument('--check',action='store_true');args=parser.parse_args()
 binding=validate(args.root,args.evidence_dir,hosted=not args.check);path=args.root/OUTPUT
 if args.check:
  stored=json.loads(path.read_text())
  for field in ['status','current_upstream_commit','current_scope','current_mathematical_input_count','current_mathematical_input_fingerprint_sha256','current_source_tree_sha256','current_registry_sha256','verification_tools_sha256','metadata_only_exception','verified_baseline','added_sources','added_registry_contracts','pending_modules','pending_endpoint_registrations']:need(stored[field]==binding[field],'stored intake binding field differs: '+field)
  need(len(stored['completed_current_gates'])==2,'unexpected stored gate count')
  for a,b in zip(stored['completed_current_gates'],binding['completed_current_gates']):
   for field in SPECS[0].keys():need(a[field]==b[field],'stored gate metadata differs')
   need(a['report_sha256']==b['report_sha256'],'stored gate report differs')
 else:path.write_text(json.dumps(binding,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'status':'passed','binding_path':OUTPUT,'binding_sha256':sha(path.read_bytes()),'current_scope':binding['current_scope'],'completed_runs':[r['run_id'] for r in binding['completed_current_gates']]},sort_keys=True))
if __name__=='__main__':main()
