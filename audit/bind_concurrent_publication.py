#!/usr/bin/env python3
"""Bind the fixed696 structural-cap intake to its completed canonical receipt; no Lean execution."""
import argparse,hashlib,io,json,os,pathlib,re,subprocess,urllib.error,urllib.request,zipfile
UPSTREAM='696a4dd23f2105cf35316b542ea4966293a0efa6'
ORGANIZATION=None
BASELINE_SOURCE='e4b55a89c9b44d6113286f0e20449848e0c7d1a0'
PRIOR_BLOB='0a37979aa55ea7fbb6ef6f1931b6a914f1191916'
PRIOR_SOURCE=BASELINE_SOURCE
PRIOR_BINDING='docs/audit/publication_tail_binding.json'
PRIOR_HASH='885df398224b362b4cec9c91854f0cc420a1f780dc2e54ed379a2a346e470456'
OUTPUT='docs/audit/concurrent_publication_binding.json'
REPO='taco-jpg/p196-algorithm'
SPECS=json.loads(r'''[{"project":"F86CapStructuralRepair2","projects":["Actual196AnchorNormalForm","Actual196AnchorNormalFormN","CanonicalBooleanCertificateCompleteness","NativeEncodingClosureCompleteness","NativeEncodingSafetyCompleteness","PeriodicCapDynamics","PeriodicCapLeftFiveHeadArithmetic","PeriodicCapRootRestrictions","PeriodicCapWidth","UniformLeftRootPairElevenPhaseThree","UniformLeftRootPairPhaseThree"],"added_projects":["PeriodicCapDynamics","PeriodicCapLeftFiveHeadArithmetic","PeriodicCapRootRestrictions","PeriodicCapWidth","UniformLeftRootPairElevenPhaseThree","UniformLeftRootPairPhaseThree"],"role":"current","report_path":"reports/research/F86CapStructuralRepair2/verification.json","report_git_blob":"1e55f4f832bf0f108925eec74482f35d3bcdcad9","report_sha256":"3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b","artifact_report_member":"round_0001/verification.json","artifact_source_receipt_member":"round_0001/source_receipt.json","artifact_source_receipt_sha256":"3568d9fa343d6d13dea3320028f310b519e80fd3c54ba94d7bf932c32459be70","artifact_publication_receipt_member":"round_0001/publication_receipt.json","artifact_publication_receipt_sha256":"64c1db9d80a0ea74b74f0c1c94c9c75587b4187cddf778372d372bb1ec3121f5","source_commit":"696a4dd23f2105cf35316b542ea4966293a0efa6","controller_commit":"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8","run_id":51594031307,"job_id":159466137004,"artifact_id":17771502676,"artifact_zip_sha256":"09aed9bd492e1a63d8d79276434eb798bc2cc3195089b9c5a88971b6b56fb11e","modules":43,"endpoints":75,"fresh_replays":43,"accepted_keys":0,"added_modules":33,"added_endpoints":34,"expected_workflow_conclusion":"success","expected_gate_step":"Reconcile and verify exact source before publishing","changed_base":"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86"}]''')
ADDED_PROJECTS=set(SPECS[0]['added_projects'])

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
 need(len(lean_added)==33 and registry_added=={'lean/registry.d/'+p+'.json' for p in ADDED_PROJECTS} and added==lean_added|registry_added,'unexpected mathematical delta')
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
 need(set(projects)-set(oldreg['projects'])==ADDED_PROJECTS,'unexpected new registry groups')
 need(sum(len(projects[p]['endpoints']) for p in ADDED_PROJECTS)==34,'unexpected new endpoint count')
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
  need(blob(raw)==spec['report_git_blob'] and sha(raw)==spec['report_sha256'],'retained canonical report identity differs')
  report=json.loads(raw)
  need(report['status']=='passed' and not report['errors'] and report['mode']=='changed','report not a passed changed-source gate')
  need(report['source_commit']==spec['source_commit'] and report['toolchain']==toolchain and report['base']==spec['changed_base'],'canonical report source/toolchain/base differs')
  need(set(report['allowed_axioms'])=={'Classical.choice','Quot.sound','propext'},'axiom policy changed')
  need(report['verification_script_sha256']==tool_hashes['tools/verify.py'],'verifier fingerprint differs')
  for name,h in report['verification_support_sha256'].items():need(tool_hashes['tools/'+name]==h,'verifier helper fingerprint differs')
  for phase in ['rules','build','kernel_replay','axioms']:
   value=report['phases'][phase];need(value['status']=='passed' and not value.get('errors',[]),'incomplete canonical phase '+phase)
  need(report['phases']['build']['returncode']==0,'build return code differs')
  selected=report['requested_build_modules'];entries={p:projects[p] for p in spec['projects']}
  need(len(selected)==len(set(selected))==spec['modules'] and set(selected)=={m for entry in entries.values() for m in entry['modules']},'selected module universe differs')
  need(report['requested_audit_projects']==spec['projects'],'selected project universe differs')
  need({p[5:-5].replace('/','.') for p in lean_added}<set(selected),'new-module coverage is not the expected proper subset')
  need({m for p in ADDED_PROJECTS for m in projects[p]['modules']}=={p[5:-5].replace('/','.') for p in lean_added},'new project module ownership differs')
  need(report['phases']['build']['selected_module_count']==len(selected),'selected build count differs')
  replay=report['phases']['kernel_replay']
  need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(spec['modules'],spec['fresh_replays'],spec['accepted_keys'],0),'kernel replay coverage differs')
  need(set(replay['accepted_module_keys'])==set(selected) and all(re.fullmatch('[0-9a-f]{64}',v) for v in replay['accepted_module_keys'].values()),'official accepted module keys incomplete')
  audits=report['endpoint_audits'];need(set(audits)==set(spec['projects']),'unexpected endpoint audit projects')
  for project,entry in entries.items():
   audit=audits[project]
   need(audit['requested']==entry['endpoints'] and len(audit['requested'])==len(set(audit['requested'])),'requested endpoint identity differs: '+project)
   need(set(audit['observed_axioms'])==set(entry['endpoints']) and all(set(v)<={'Classical.choice','Quot.sound','propext'} for v in audit['observed_axioms'].values()),'endpoint axiom coverage or policy differs: '+project)
   owners=entry.get('endpoint_modules',{})
   need(set(owners)==set(entry['endpoints']) and set(owners.values())<=set(entry['modules']),'explicit endpoint owner map differs: '+project)
  need(sum(len(entry['endpoints']) for entry in entries.values())==spec['endpoints'],'audited registration count differs')
  need(report['phases']['axioms']['endpoint_entries_checked']==spec['endpoints'],'endpoint audit total differs')
  snapshot=tree(spec['source_commit']);srcreg=registry_at(snapshot)
  need(all(srcreg['projects'][p]==entry for p,entry in entries.items()),'current project differs from verified source contract')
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
   need(job['run_id']==spec['run_id'] and job['conclusion']==spec['expected_workflow_conclusion'] and any(step['name']==spec['expected_gate_step'] and step['conclusion']=='success' for step in job['steps']),'hosted canonical gate did not complete')
   if spec['expected_workflow_conclusion']=='failure':need([v['name'] for v in job['steps'] if v['conclusion']=='failure']==[spec['expected_failed_step']],'failure extended beyond publication')
   need(artifact['workflow_run']['id']==spec['run_id'] and artifact['workflow_run']['head_sha']==spec['controller_commit'] and artifact['digest']=='sha256:'+spec['artifact_zip_sha256'] and not artifact['expired'],'artifact provenance differs')
   payload=download_artifact(spec['artifact_id']);need(sha(payload)==spec['artifact_zip_sha256'],'downloaded artifact digest differs')
   (evidence_dir/(str(spec['artifact_id'])+'.zip')).write_bytes(payload)
   with zipfile.ZipFile(io.BytesIO(payload)) as z:
    report_names=[n for n in z.namelist() if not n.endswith('/') and n.endswith('.json')]
    matching=[n for n in report_names if z.read(n)==raw]
    need(matching==[spec['artifact_report_member']],'hosted artifact does not contain the exact unique canonical report')
    for field in ['source','publication']:
     member=spec['artifact_'+field+'_receipt_member'];need(z.namelist().count(member)==1,'duplicate or missing artifact receipt')
     receipt_raw=z.read(member);need(sha(receipt_raw)==spec['artifact_'+field+'_receipt_sha256'],'artifact receipt raw hash differs')
     receipt=json.loads(receipt_raw)
     if field=='source':
      need(receipt['commit']==UPSTREAM and receipt['bootstrap']==spec['controller_commit'] and receipt['base']==spec['changed_base'] and receipt['main_before_gate']==BASELINE_SOURCE,'artifact source receipt differs')
      need(receipt['tree']==git('rev-parse',UPSTREAM+'^{tree}').decode().strip(),'artifact source tree differs')
      need(receipt['parents']==[spec['controller_commit'],BASELINE_SOURCE] and receipt['status']=='SOURCE_PREPARED_GATE_NOT_YET_RUN','source preparation history differs')
     else:
      need(receipt['status']=='PUSH_SUCCEEDED_READBACK_MATCH' and receipt['commit']==receipt['readback']==UPSTREAM and receipt['expected_previous']==BASELINE_SOURCE and receipt['force'] is False and receipt['report_sha256']==sha(raw),'actual publication receipt differs')
   (evidence_dir/(str(spec['run_id'])+'-metadata.json')).write_text(json.dumps({'run':run,'job':job,'artifact':artifact},indent=2)+'\n')
  else:matching=[]
  record=dict(spec);record.update(report_sha256=sha(raw),report_bytes=len(raw),dependency_closure_modules=len(closure),source_tree_sha256=report['source_tree_sha256'],registry_sha256=report['registry_sha256'],artifact_report_members=matching,run_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id']),job_url='https://github.com/'+REPO+'/actions/runs/'+str(spec['run_id'])+'/job/'+str(spec['job_id']))
  records.append(record);covered.update(selected);replay_keys[(spec['project'],spec['role'])]=replay['accepted_module_keys']
  if spec['role']=='current':endpoint_total+=sum(len(projects[p]['endpoints']) for p in spec['added_projects'])
 need({p[5:-5].replace('/','.') for p in lean_added}<=covered and len(covered)==43 and len(covered-{p[5:-5].replace('/','.') for p in lean_added})==10 and endpoint_total==34,'added verification union incomplete')
 counts={'active_lean_modules':len(current_sources),'registered_projects':len(projects),'endpoint_registrations':sum(len(p['endpoints']) for p in projects.values()),'unique_endpoint_names':len({e for p in projects.values() for e in p['endpoints']}),'missing_modules':[],'missing_project_contracts':[]}
 need(tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6858,560,12213,11616),'current proof counts differ')
 registry_hash=sha(json.dumps(reg,sort_keys=True).encode())
 current_hash=sha(json.dumps({'modules':current_sources,'registry':registry_hash,'toolchain':toolchain},sort_keys=True).encode())
 correction=None;upstream_math={p:h for p,h in upstream.items() if math_input(p)}
 need(set(upstream_math)==set(current),'current mathematical universe differs from upstream')
 differences={p for p in current if current[p]!=upstream_math[p]}
 need(not differences,'unexpected proof/config/registry modification')
 need(len(records)==1 and records[0]['project']=='F86CapStructuralRepair2' and records[0]['fresh_replays']==43 and records[0]['accepted_keys']==0,'structural intake requires its completed 43-module fresh replay')
 binding={'schema_version':1,'status':'passed','current_upstream_commit':UPSTREAM,'organization_parent_commit':organization_parent,'toolchain':toolchain,'current_scope':counts,'current_mathematical_input_count':len(current),'current_mathematical_input_fingerprint_sha256':sha(json.dumps(current,sort_keys=True,separators=(',',':')).encode()),'current_source_tree_sha256':current_hash,'current_registry_sha256':registry_hash,'verification_tools_sha256':tool_hashes,'metadata_only_exception':correction,'historical_metadata_only_exception':prior.get('metadata_only_exception') or prior.get('historical_metadata_only_exception'),'verified_baseline':{'binding_path':PRIOR_BINDING,'binding_sha256':PRIOR_HASH,'binding_git_blob':PRIOR_BLOB,'source_commit':BASELINE_SOURCE,'published_commit':organization_parent,'last_published_organization_commit':organization_parent,'scope':prior['current_scope']},'completed_current_gates':records,'added_module_count':33,'added_endpoint_registrations':34,'added_sources':[{'path':p,'git_blob':current[p],'sha256':sha((root/p).read_bytes())} for p in sorted(lean_added)],'added_registry_contracts':{name:projects[name] for name in sorted(set(projects)-set(oldreg['projects']))},'dependency_review':{'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'previous_binding_remains_immutable':True,'new_group_accepted_keys_match_fresh_replay':True,'current_gate_independently_fresh':True},'pending_modules':[],'pending_endpoint_registrations':[],'no_new_compilation_claimed':True,'limitations':['This is exact-source composition of completed canonical hosted gates, not one new full build.','Archive payload integrity does not establish archived Lean compilation.','The new root domains are necessary restrictions; no cap witness or P196 decision is supplied.','The numerical LEFT5 certificate blocks and final width-five exclusion remain unfinished; conditional rejection and evaluator equivalence do not supply those missing checks.','Pending or uncompiled wording in the hash-pinned original intake is preserved as history; this receipt binds only the unchanged registered structural scope.']}
 return binding
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=pathlib.Path,required=True);parser.add_argument('--evidence-dir',type=pathlib.Path,required=True);parser.add_argument('--check',action='store_true');parser.add_argument('--organization-parent',required=True);args=parser.parse_args()
 binding=validate(args.root,args.evidence_dir,hosted=not args.check,organization_parent=args.organization_parent);path=args.root/OUTPUT
 if args.check:
  stored=json.loads(path.read_text())
  for field in ['status','current_upstream_commit','organization_parent_commit','current_scope','current_mathematical_input_count','current_mathematical_input_fingerprint_sha256','current_source_tree_sha256','current_registry_sha256','verification_tools_sha256','metadata_only_exception','verified_baseline','added_sources','added_registry_contracts','pending_modules','pending_endpoint_registrations']:need(stored[field]==binding[field],'stored intake binding field differs: '+field)
  need(len(stored['completed_current_gates'])==1,'unexpected stored gate count')
  for a,b,spec in zip(stored['completed_current_gates'],binding['completed_current_gates'],SPECS):
   for field in spec.keys():need(a[field]==b[field],'stored gate metadata differs')
   need(a['report_sha256']==b['report_sha256'],'stored gate report differs')
 else:path.write_text(json.dumps(binding,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'status':'passed','binding_path':OUTPUT,'binding_sha256':sha(path.read_bytes()),'current_scope':binding['current_scope'],'completed_runs':[r['run_id'] for r in binding['completed_current_gates']]},sort_keys=True))
if __name__=='__main__':main()
