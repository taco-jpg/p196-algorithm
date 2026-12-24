#!/usr/bin/env python3
"""Bind the fixed7b16 native closure and CNF intakes to completed canonical receipts; no Lean execution."""
import argparse,hashlib,io,json,os,pathlib,re,subprocess,urllib.error,urllib.request,zipfile
UPSTREAM='7b16b676a887cc04a4eef76baf61eee4e063b07e'
ORGANIZATION=None
BASELINE_SOURCE='696a4dd23f2105cf35316b542ea4966293a0efa6'
PRIOR_BLOB='e75397ea0ae6c652a6aeeb90431e1377e67535eb'
PRIOR_SOURCE=BASELINE_SOURCE
PRIOR_BINDING='docs/audit/concurrent_publication_binding.json'
PRIOR_HASH='ad2ce669fa5751a4a08b4a4cd4c7d4b657c9e28b39065e91c27dc341835ea70b'
OUTPUT='docs/audit/publication_current_binding.json'
REPO='taco-jpg/p196-algorithm'
SPECS=json.loads(r'''[{"project":"NativeVendorClosureCompleteness","role":"current","report_path":"reports/research/NativeVendorClosureCompleteness/verification.json","report_git_blob":"b21e59063bbae37970afbadd0336053260771ca7","source_commit":"94fdb0bb7d964404f78698f1a36d32187fbef5c6","controller_commit":"d927b79ff37526945c1d06fd898e617fa891467c","run_id":51595437661,"job_id":159470871961,"artifact_id":17771219174,"artifact_zip_sha256":"026ef28cffd0b48a8585cad6983b8ef7b8ecca1cc1fda245b614ace6d2ed6cd9","modules":2,"endpoints":9,"fresh_replays":2,"accepted_keys":0,"expected_workflow_conclusion":"success"},{"project":"NativeCNFClauseCompleteness","role":"current","report_path":"reports/research/NativeCNFClauseCompleteness/verification.json","report_git_blob":"db6eae0d7fc7df03b256a9ad262725240d89c7b3","source_commit":"ce36d081720e92d389cb1f49121bef011ff8c33f","controller_commit":"d81b252ba92910b0190bb55661abd63cbf44f485","run_id":51596903195,"job_id":159475769336,"artifact_id":17772223386,"artifact_zip_sha256":"6e75a4f95ae76039c5ba65ba1be7a3047082c8631d2a498d2bb0b7797b1d4e30","modules":2,"endpoints":26,"fresh_replays":2,"accepted_keys":0,"expected_workflow_conclusion":"success"}]''')
NEW_PROJECTS={s['project'] for s in SPECS}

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

def validate(root,evidence_dir,hosted=True,organization_parent=ORGANIZATION):
 need(isinstance(organization_parent,str) and bool(re.fullmatch('[0-9a-f]{40}',organization_parent)),'organization parent must be an exact commit')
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
 for ref in [UPSTREAM,organization_parent,PRIOR_SOURCE]+[s['source_commit'] for s in SPECS]+[s['report_commit'] for s in SPECS if s.get('report_commit')]:ensure_commit(ref)
 current_paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
 current={p:blob((root/p).read_bytes()) for p in current_paths if math_input(p)}
 previous=tree(BASELINE_SOURCE);old={p:h for p,h in previous.items() if math_input(p)}
 upstream=tree(UPSTREAM)
 need(set(old)<=set(current),'old mathematical input removed')
 need(all(current[p]==h for p,h in old.items()),'earlier mathematical input modified')
 added=set(current)-set(old)
 lean_added={p for p in added if p.endswith('.lean')}
 registry_added={p for p in added if p.startswith('lean/registry.d/')}
 need(len(lean_added)==4 and registry_added=={'lean/registry.d/'+p+'.json' for p in NEW_PROJECTS} and added==lean_added|registry_added,'unexpected mathematical delta')
 need(all(current[p]==upstream[p] for p in added),'new source bytes differ from pinned upstream')
 prior_raw=(root/PRIOR_BINDING).read_bytes();need(sha(prior_raw)==PRIOR_HASH and blob(prior_raw)==PRIOR_BLOB,'previous completed binding changed');prior=json.loads(prior_raw)
 need(prior['status']=='passed' and prior['current_upstream_commit']==BASELINE_SOURCE,'completed baseline scope/source differs')
 parent_tree=tree(organization_parent)
 need(parent_tree.get(PRIOR_BINDING)==PRIOR_BLOB and git('show',organization_parent+':'+PRIOR_BINDING)==prior_raw,'organization parent does not contain the exact completed baseline receipt')
 need({p:h for p,h in parent_tree.items() if math_input(p)}==old,'published baseline mathematical inputs differ from the pinned baseline source')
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
 need(set(projects)-set(oldreg['projects'])==NEW_PROJECTS,'unexpected new registry groups')
 need(all(projects[p]==v for p,v in oldreg['projects'].items()),'old registry contract changed')
 current_sources={p[5:-5].replace('/','.'):sha((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
 toolchain=(root/'lean/lean-toolchain').read_text().strip()
 tool_hashes={p:sha((root/p).read_bytes()) for p in prior['verification_tools_sha256']}
 need(tool_hashes==prior['verification_tools_sha256'],'verifier/helper differs from previous completed gate')
 graph={m:imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in current_sources}
 records=[];covered=set();endpoint_total=0;replay_keys={}
 for spec in SPECS:
  raw=git('show',spec['report_commit']+':'+spec['report_path']) if spec.get('report_commit') else (root/spec['report_path']).read_bytes()
  if spec.get('report_commit'):spec['report_git_blob']=tree(spec['report_commit'])[spec['report_path']]
  need(blob(raw)==spec['report_git_blob'],'retained canonical report Git identity differs')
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
  owners=entry.get('endpoint_modules',{})
  need(set(owners)==set(entry['endpoints']) and set(owners.values())<=set(entry['modules']),'explicit endpoint ownership differs')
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
   need(run['status']=='completed' and run['conclusion']==spec['expected_workflow_conclusion'] and run['head_sha']==spec['controller_commit'],'hosted run identity or outcome differs')
   need(job['run_id']==spec['run_id'] and job['conclusion']==spec['expected_workflow_conclusion'] and any(step['name']=='Run unchanged source verification gate' and step['conclusion']=='success' for step in job['steps']),'hosted canonical gate did not complete')
   if spec['expected_workflow_conclusion']=='failure':need([v['name'] for v in job['steps'] if v['conclusion']=='failure']==[spec['expected_failed_step']],'failure extended beyond publication')
   need(artifact['workflow_run']['id']==spec['run_id'] and artifact['workflow_run']['head_sha']==spec['controller_commit'] and artifact['digest']=='sha256:'+spec['artifact_zip_sha256'] and not artifact['expired'],'artifact provenance differs')
   payload=download_artifact(spec['artifact_id']);need(sha(payload)==spec['artifact_zip_sha256'],'downloaded artifact digest differs')
   (evidence_dir/(str(spec['artifact_id'])+'.zip')).write_bytes(payload)
   with zipfile.ZipFile(io.BytesIO(payload)) as z:
    report_names=[n for n in z.namelist() if not n.endswith('/') and n.endswith('.json')]
    matching=[n for n in report_names if z.read(n)==raw]
    need(matching,'hosted artifact does not contain the exact retained canonical report; JSON members: '+repr(report_names))
   (evidence_dir/(str(spec['run_id'])+'-metadata.json')).write_text(json.dumps({'run':run,'job':job,'artifact':artifact},indent=2)+'\n')
  else:matching=[]
  record=dict(spec);record.update(report_sha256=sha(raw),report_bytes=len(raw),dependency_closure_modules=len(closure),source_tree_sha256=report['source_tree_sha256'],registry_sha256=report['registry_sha256'],artifact_report_members=matching,run_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id']),job_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id'])+'/job/'+str(spec['job_id']))
  records.append(record);covered.update(selected);replay_keys[(spec['project'],spec['role'])]=replay['accepted_module_keys']
  if spec['role']=='current':endpoint_total+=spec['endpoints']
 need(covered=={p[5:-5].replace('/','.') for p in lean_added} and endpoint_total==35,'added verification union incomplete')
 counts={'active_lean_modules':len(current_sources),'registered_projects':len(projects),'endpoint_registrations':sum(len(p['endpoints']) for p in projects.values()),'unique_endpoint_names':len({e for p in projects.values() for e in p['endpoints']}),'missing_modules':[],'missing_project_contracts':[]}
 need(tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6862,562,12248,11651),'current proof counts differ')
 registry_hash=sha(json.dumps(reg,sort_keys=True).encode())
 current_hash=sha(json.dumps({'modules':current_sources,'registry':registry_hash,'toolchain':toolchain},sort_keys=True).encode())
 correction=None;upstream_math={p:h for p,h in upstream.items() if math_input(p)}
 need(set(upstream_math)==set(current),'current mathematical universe differs from upstream')
 differences={p for p in current if current[p]!=upstream_math[p]}
 need(not differences,'unexpected proof/config/registry modification')
 need(len(records)==2 and {r['project'] for r in records}==NEW_PROJECTS and all(r['fresh_replays']==2 and r['accepted_keys']==0 for r in records),'both groups require their own completed two-module fresh replay')
 binding={'schema_version':1,'status':'passed','current_upstream_commit':UPSTREAM,'organization_parent_commit':organization_parent,'toolchain':toolchain,'current_scope':counts,'current_mathematical_input_count':len(current),'current_mathematical_input_fingerprint_sha256':sha(json.dumps(current,sort_keys=True,separators=(',',':')).encode()),'current_source_tree_sha256':current_hash,'current_registry_sha256':registry_hash,'verification_tools_sha256':tool_hashes,'metadata_only_exception':correction,'historical_metadata_only_exception':prior.get('metadata_only_exception') or prior.get('historical_metadata_only_exception'),'verified_baseline':{'binding_path':PRIOR_BINDING,'binding_sha256':PRIOR_HASH,'binding_git_blob':PRIOR_BLOB,'source_commit':BASELINE_SOURCE,'published_commit':organization_parent,'last_published_organization_commit':organization_parent,'scope':prior['current_scope']},'completed_current_gates':records,'added_module_count':4,'added_endpoint_registrations':35,'added_sources':[{'path':p,'git_blob':current[p],'sha256':sha((root/p).read_bytes())} for p in sorted(lean_added)],'added_registry_contracts':{name:projects[name] for name in sorted(set(projects)-set(oldreg['projects']))},'dependency_review':{'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'previous_binding_remains_immutable':True,'new_group_accepted_keys_match_fresh_replay':True,'current_gate_independently_fresh':True},'pending_modules':[],'pending_endpoint_registrations':[],'no_new_compilation_claimed':True,'limitations':['This is exact-source composition of completed canonical hosted gates, not one new full build.','Archive payload integrity does not establish archived Lean compilation.','The vendor table and generic typed clause completeness are proved; concrete numeric identifiers, exact finite-instance relabel equality, FactsSound premises and saved SAT-proof lifting remain separate.','No satisfying model, state-count impossibility or P196 verdict follows solely from these completeness implications.','The two retained failed compiler snapshots remain historical failures and do not participate in current acceptance.']}
 return binding
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=pathlib.Path,required=True);parser.add_argument('--evidence-dir',type=pathlib.Path,required=True);parser.add_argument('--check',action='store_true');parser.add_argument('--organization-parent',required=True);args=parser.parse_args()
 binding=validate(args.root,args.evidence_dir,hosted=not args.check,organization_parent=args.organization_parent);path=args.root/OUTPUT
 if args.check:
  stored=json.loads(path.read_text())
  for field in ['status','current_upstream_commit','organization_parent_commit','current_scope','current_mathematical_input_count','current_mathematical_input_fingerprint_sha256','current_source_tree_sha256','current_registry_sha256','verification_tools_sha256','metadata_only_exception','verified_baseline','added_sources','added_registry_contracts','pending_modules','pending_endpoint_registrations']:need(stored[field]==binding[field],'stored intake binding field differs: '+field)
  need(len(stored['completed_current_gates'])==2,'unexpected stored gate count')
  for a,b,spec in zip(stored['completed_current_gates'],binding['completed_current_gates'],SPECS):
   for field in spec.keys():need(a[field]==b[field],'stored gate metadata differs')
   need(a['report_sha256']==b['report_sha256'],'stored gate report differs')
 else:path.write_text(json.dumps(binding,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'status':'passed','binding_path':OUTPUT,'binding_sha256':sha(path.read_bytes()),'current_scope':binding['current_scope'],'completed_runs':[r['run_id'] for r in binding['completed_current_gates']]},sort_keys=True))
if __name__=='__main__':main()
