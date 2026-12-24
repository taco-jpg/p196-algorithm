#!/usr/bin/env python3
"""Bind completed canonical round receipts to the exact published active tree; no Lean execution."""
import argparse,base64,hashlib,io,json,os,pathlib,re,subprocess,urllib.error,urllib.request,zipfile
REPO='taco-jpg/p196-algorithm'
TARGET='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'
TARGET_TREE='41c3b6ce32bb40fafdef8d187ab67739adb4a38b'
SOURCE='485abd0364fe5188b996da7f0bf326c3b5fc8a7c'
BASELINE='e3a98aeb77c8d10287966b006b1b9e89cd71cd9d'
PRIOR='docs/audit/native_acceptance_intake_binding.json'
PRIOR_SHA='bf603b2fff26edacf8637347cfa58ef22cef7b1b7f218751c6acc98533eb138e'
PENDING='docs/audit/post_review_binding.json'
PENDING_SHA='3abc9d45e0052dfbd6f08eb39a9651a87d32131914b33da0c865991f57877013'
OUTPUT='docs/audit/post_review_proof_binding.json'
RUN=51560865234;JOB=159355525963;ARTIFACT=17760578561
CONTROLLER='48a979dae930eec1b7928800d04e19d2362f6332'
ZIP_SHA='fe8b3b3737add4a810287ed2604d7e99da4d85a865fcb610433ac9a60d9c3785'
FINAL_REPORT_SHA='0a3304decd35170fb42732080e9314397fb3001fcdd0333b8466403b2554c16e'
GROUPS={'Actual196TwentyOneStateLowerBound','W20ScalarT240OuterThird51','UniformLeftRootPairTwo','Actual196UniversalStateConstraint','PeriodicCapReturn'}
POLICY={'Classical.choice','Quot.sound','propext'}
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
def download_path(path):
 class NoRedirect(urllib.request.HTTPRedirectHandler):
  def redirect_request(self,req,fp,code,msg,headers,newurl):return None
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-independent-integration-audit'}
 if os.environ.get('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 request=urllib.request.Request('https://api.github.com/repos/'+REPO+'/'+path,headers=headers)
 try:
  with urllib.request.build_opener(NoRedirect).open(request,timeout=60) as response:return response.read()
 except urllib.error.HTTPError as error:
  if error.code not in (301,302,303,307,308):raise
  location=error.headers['Location'];need(location.startswith('https://'),'non-HTTPS artifact location')
  with urllib.request.urlopen(location,timeout=60) as response:return response.read()

def collect(root,out):
 root=pathlib.Path(root).resolve();out=pathlib.Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
 def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
 def ensure(ref):
  need(re.fullmatch('[0-9a-f]{40}',ref),'invalid source commit')
  if subprocess.run(['git','-C',str(root),'cat-file','-e',ref+'^{commit}'],capture_output=True).returncode:
   subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','--depth=1','origin',ref],check=True)
  need(git('rev-parse',ref+'^{commit}').decode().strip()==ref,'source commit differs')
 def tree(ref):
  result={}
  for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
   if row:
    meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob file');result[p.decode()]=h
  return result
 need(git('rev-parse','HEAD').decode().strip()==TARGET and git('rev-parse','HEAD^{tree}').decode().strip()==TARGET_TREE,'published input differs')
 need(not git('status','--porcelain'),'published input is dirty')
 for ref in [SOURCE,BASELINE]:ensure(ref)
 current_tree=tree(TARGET);current={p:h for p,h in current_tree.items() if math_input(p)}
 oldtree=tree(BASELINE);old={p:h for p,h in oldtree.items() if math_input(p)}
 need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed baseline mathematical source changed')
 added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
 need(len(lean_added)==15 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in GROUPS},'unexpected mathematical extension')
 pending_raw=(root/PENDING).read_bytes();need(sha(pending_raw)==PENDING_SHA,'pending snapshot changed');pending=json.loads(pending_raw)
 prior_raw=(root/PRIOR).read_bytes();need(sha(prior_raw)==PRIOR_SHA,'completed baseline receipt changed');prior=json.loads(prior_raw)
 need(prior['status']=='passed' and sha(json.dumps(old,sort_keys=True,separators=(',',':')).encode())==prior['current_mathematical_input_fingerprint_sha256'],'completed baseline input identity differs')
 identity=sha(json.dumps(current,sort_keys=True,separators=(',',':')).encode())
 need(pending['input_identity_status']=='passed' and pending['status']=='pending-additional-proof-verification' and identity==pending['current_mathematical_input_fingerprint_sha256'],'pending source identity differs')
 cache={}
 def bytes_at(snapshot,p):
  key=snapshot[p]
  if key not in cache:
   cache[key]=(root/p).read_bytes() if current_tree.get(p)==key else git('cat-file','blob',key)
   need(blob(cache[key])==key,'source blob bytes differ')
  return cache[key]
 def registry(snapshot):
  result=json.loads(bytes_at(snapshot,'lean/registry.json'))
  for p in sorted(snapshot):
   if p.startswith('lean/registry.d/') and p.endswith('.json'):
    part=json.loads(bytes_at(snapshot,p));need(not(set(part)&set(result['projects'])),'duplicate registry project');result['projects'].update(part)
  return result
 current_reg=registry(current_tree);projects=current_reg['projects'];oldreg=registry(oldtree)
 need(set(projects)-set(oldreg['projects'])==GROUPS and all(projects[k]==v for k,v in oldreg['projects'].items()),'existing registry contract changed')
 current_sources={p[5:-5].replace('/','.'):sha(bytes_at(current_tree,p)) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
 need(set(pending['pending_modules'])=={p[5:-5].replace('/','.') for p in lean_added},'pending module list differs')
 new_endpoints=[{'project':p,'endpoint':e} for p in sorted(GROUPS) for e in projects[p]['endpoints']]
 need(new_endpoints==pending['pending_endpoint_registrations'] and len(new_endpoints)==48,'pending endpoints differ')
 toolchain=(root/'lean/lean-toolchain').read_text().strip()
 tool_hashes={p:sha((root/p).read_bytes()) for p in prior['verification_tools_sha256']}
 need(tool_hashes==prior['verification_tools_sha256'] and toolchain==prior['toolchain'],'completed verifier or toolchain changed')
 graph={m:imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in current_sources}
 run=api('actions/runs/'+str(RUN));job=api('actions/jobs/'+str(JOB));artifact=api('actions/artifacts/'+str(ARTIFACT))
 need(run['status']=='completed' and run['conclusion']=='success' and run['head_sha']==CONTROLLER,'canonical run provenance differs')
 need(job['run_id']==RUN and job['status']=='completed' and job['conclusion']=='success' and any(s['name']=='Reconcile and verify exact source before publishing' and s['conclusion']=='success' for s in job['steps']),'canonical job step incomplete')
 need(artifact['workflow_run']['id']==RUN and artifact['workflow_run']['head_sha']==CONTROLLER and artifact['digest']=='sha256:'+ZIP_SHA and not artifact['expired'],'canonical artifact provenance differs')
 payload=download_path('actions/artifacts/'+str(ARTIFACT)+'/zip');need(sha(payload)==ZIP_SHA,'canonical ZIP digest differs');(out/'canonical-rounds.zip').write_bytes(payload)
 joblog=download_path('actions/jobs/'+str(JOB)+'/logs');need(FINAL_REPORT_SHA.encode() in joblog and SOURCE.encode() in joblog and joblog.count(b'ALL CHECKS PASSED')>=3,'complete canonical execution log differs');(out/'canonical-job.log').write_bytes(joblog)
 (out/'canonical-metadata.json').write_text(json.dumps({'run':run,'job':job,'artifact':artifact},indent=2)+'\n')
 reports=[];retained={};previous_keys={};previous_selected=set();final_closure=set()

 with zipfile.ZipFile(io.BytesIO(payload)) as z:
  names=z.namelist();need(len(names)==len(set(names)),'duplicate artifact members')
  for round_no,count,fresh,cached in [(1,24,24,0),(2,144,120,24),(3,145,1,144)]:
   suffix='round_%04d/verification.json'%round_no;members=[n for n in names if n==suffix or n.endswith('/'+suffix)]
   need(len(members)==1,'canonical report member missing or ambiguous: '+suffix)
   raw=z.read(members[0]);report=json.loads(raw)
   need(report['status']=='passed' and not report['errors'] and report['mode']=='changed','canonical report did not pass')
   source=report['source_commit'];ensure(source);snapshot=tree(source)
   need(report['toolchain']==toolchain and set(report['allowed_axioms'])==POLICY,'canonical toolchain or axiom policy differs')
   need(report['verification_script_sha256']==tool_hashes['tools/verify.py'],'canonical verifier digest differs')
   for name,h in report['verification_support_sha256'].items():need(tool_hashes['tools/'+name]==h,'canonical helper digest differs')
   for p,h in tool_hashes.items():need(sha(bytes_at(snapshot,p))==h,'source verifier/helper differs')
   for config in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(snapshot[config]==current[config],'canonical runtime configuration differs')
   for phase in ['rules','build','kernel_replay','axioms']:
    v=report['phases'][phase];need(v['status']=='passed' and not v.get('errors',[]),'incomplete canonical phase '+phase)
   need(report['phases']['build']['returncode']==0,'canonical build did not succeed')
   selected=report['requested_build_modules'];need(len(selected)==len(set(selected))==count,'selected module count differs')
   need(report['phases']['build']['selected_module_count']==count,'build selection count differs')
   replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
   need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(count,fresh,cached,0),'kernel replay totals differ')
   need(set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',v) for v in keys.values()),'canonical kernel acceptance key coverage differs')
   need(set(previous_keys)<=set(keys) and all(keys[m]==h for m,h in previous_keys.items()),'accepted-key lineage changed')
   need(cached==len(previous_keys) and len(set(selected)-previous_selected)==fresh,'fresh/accepted lineage partition differs')
   source_reg=registry(snapshot);source_projects=source_reg['projects']
   srcmap={p[5:-5].replace('/','.'):sha(bytes_at(snapshot,p)) for p in snapshot if p.startswith('lean/P196/') and p.endswith('.lean')}
   need(srcmap==report['source_modules_sha256'],'canonical report source universe differs from Git')
   regsha=sha(json.dumps(source_reg,sort_keys=True).encode())
   need(regsha==report['registry_sha256'] and report['source_tree_sha256']==sha(json.dumps({'modules':srcmap,'registry':regsha,'toolchain':toolchain},sort_keys=True).encode()),'canonical source fingerprint differs')
   need(report['registered_projects']==len(source_projects) and report['registered_endpoint_entries']==sum(len(p['endpoints']) for p in source_projects.values()),'canonical global registry counts differ')
   requested=report['requested_audit_projects'];audits=report['endpoint_audits']
   need(len(requested)==len(set(requested)) and set(requested)==set(audits),'canonical project audit selection differs')
   endpoint_total=0
   for project in requested:
    entry=source_projects[project];audit=audits[project]
    need(audit['requested']==entry['endpoints'] and len(audit['requested'])==len(set(audit['requested'])),'canonical requested endpoint list differs')
    need(set(audit['observed_axioms'])==set(entry['endpoints']) and all(set(v)<=POLICY for v in audit['observed_axioms'].values()),'canonical endpoint axiom coverage differs')
    endpoint_total+=len(entry['endpoints'])
   need(report['phases']['axioms']['endpoint_entries_checked']==endpoint_total,'canonical endpoint total differs')
   if round_no==3:
    need(source==SOURCE and sha(raw)==FINAL_REPORT_SHA,'final canonical report identity differs')
    need(srcmap==current_sources and GROUPS<=set(requested) and endpoint_total==385,'final canonical coverage differs')
    need({p[5:-5].replace('/','.') for p in lean_added}<=set(selected),'new mathematical source omitted from canonical gate')
    need(all(projects[p]==source_projects[p] for p in requested),'current audited registry contract differs')
    todo=list(selected)
    while todo:
     module=todo.pop()
     if module in final_closure:continue
     need(module in current_sources and current_sources[module]==srcmap.get(module),'current dependency differs: '+module);final_closure.add(module)
     todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
   report_path='reports/research/PeriodicCapReturn/'+('verification.json' if round_no==3 else 'verification_round_%04d.json'%round_no)
   retained[report_path]=raw
   reports.append({'round':round_no,'report_path':report_path,'report_sha256':sha(raw),'report_git_blob':blob(raw),'report_bytes':len(raw),'artifact_member':members[0],'source_commit':source,'source_tree_sha256':report['source_tree_sha256'],'registry_sha256':report['registry_sha256'],'selected_modules':count,'fresh_replays':fresh,'accepted_unchanged':cached,'endpoint_registrations_audited':endpoint_total,'requested_audit_projects':requested,'accepted_module_keys':keys})
   previous_keys=keys;previous_selected=set(selected)

 source_tree=tree(SOURCE);source_inputs={p:h for p,h in source_tree.items() if math_input(p)}
 correction=prior['metadata_only_exception']
 need(set(source_inputs)==set(current) and {p for p in current if current[p]!=source_inputs[p]}=={correction['path']} and source_inputs[correction['path']]==correction['upstream_blob'] and current[correction['path']]==correction['current_blob'],'unexpected current mathematical input modification')
 counts={'active_lean_modules':len(current_sources),'registered_projects':len(projects),'endpoint_registrations':sum(len(p['endpoints']) for p in projects.values()),'unique_endpoint_names':len({e for p in projects.values() for e in p['endpoints']}),'missing_modules':[],'missing_project_contracts':[]}
 need(tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6784,542,12031,11434),'current verified counts differ')
 regsha=sha(json.dumps(current_reg,sort_keys=True).encode());current_fp=sha(json.dumps({'modules':current_sources,'registry':regsha,'toolchain':toolchain},sort_keys=True).encode())
 need(current_fp==pending['current_source_tree_sha256'] and regsha==pending['current_registry_sha256'],'current scope fingerprint differs from published pending snapshot')
 record={'schema_version':1,'status':'passed','current_upstream_commit':SOURCE,'organization_parent_commit':TARGET,'toolchain':toolchain,'current_scope':counts,'current_mathematical_input_count':len(current),'current_mathematical_input_fingerprint_sha256':identity,'current_source_tree_sha256':current_fp,'current_registry_sha256':regsha,'verification_tools_sha256':tool_hashes,'metadata_only_exception':correction,'verified_baseline':{'binding_path':PRIOR,'binding_sha256':PRIOR_SHA,'published_commit':BASELINE,'scope':prior['current_scope']},'previous_pending_binding':{'path':PENDING,'sha256':PENDING_SHA,'published_commit':TARGET},'completed_current_gates':reports,'canonical_execution':{'run_id':RUN,'job_id':JOB,'controller_commit':CONTROLLER,'run_conclusion':'success','job_conclusion':'success','artifact_id':ARTIFACT,'artifact_zip_sha256':ZIP_SHA,'job_log_sha256':sha(joblog),'run_url':'https://github.com/'+REPO+'/actions/runs/'+str(RUN),'job_url':'https://github.com/'+REPO+'/actions/runs/'+str(RUN)+'/job/'+str(JOB)},'kernel_lineage':{'rounds':3,'final_selected_modules':145,'fresh_replays_by_round':[24,120,1],'accepted_keys_by_round':[0,24,144],'all_final_keys_traced_to_fresh_successful_replay':True,'final_endpoint_registrations_audited':385},'added_module_count':15,'added_endpoint_registrations':48,'added_sources':[{'path':p,'git_blob':current[p],'sha256':sha((root/p).read_bytes())} for p in sorted(lean_added)],'added_registry_contracts':{p:projects[p] for p in sorted(GROUPS)},'dependency_review':{'selected_dependency_closure_modules':len(final_closure),'all_selected_dependencies_match_current_source':True,'all_existing_mathematical_inputs_unchanged':True,'all_current_lean_sources_match_final_canonical_source':True},'new_compilation_claimed':False,'P196_resolved':False,'historical_archive_full_verification_complete':False}
 retained[OUTPUT]=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode()
 entries=[]
 for p,raw in retained.items():
  destination=root/p;need(not destination.exists(),'new retained evidence path already exists: '+p);destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
  entries.append({'path':p,'mode':'100644','type':'blob','sha':blob(raw),'sha256':sha(raw),'bytes':len(raw)})
 return record,entries
def upload(root,entries):
 for e in entries:
  raw=(root/e['path']).read_bytes();need(blob(raw)==e['sha'] and sha(raw)==e['sha256'],'output changed before upload')
  value={'encoding':'base64','content':base64.b64encode(raw).decode()}
  request=urllib.request.Request('https://api.github.com/repos/'+REPO+'/git/blobs',data=json.dumps(value).encode(),headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json','User-Agent':'P196-receipt-only-collector'},method='POST')
  with urllib.request.urlopen(request,timeout=120) as response:result=json.load(response)
  need(result['sha']==e['sha'],'remote evidence blob differs')
def main():
 p=argparse.ArgumentParser();p.add_argument('--root',type=pathlib.Path,required=True);p.add_argument('--output-dir',type=pathlib.Path,required=True);a=p.parse_args()
 record,entries=collect(a.root,a.output_dir);upload(a.root,entries)
 result={'status':'passed','target_commit':TARGET,'target_tree':TARGET_TREE,'canonical_run_id':RUN,'canonical_job_id':JOB,'artifact_id':ARTIFACT,'artifact_zip_sha256':ZIP_SHA,'current_scope':record['current_scope'],'added_module_count':15,'added_endpoint_registrations':48,'kernel_lineage':record['kernel_lineage'],'new_compilation_claimed':False,'files':entries}
 (a.output_dir/'completed-proof-binding-result.json').write_text(json.dumps(result,indent=2)+'\n')
 print('P196_COMPLETED_PROOF_BINDING_JSON_BEGIN');print(json.dumps(result,sort_keys=True,separators=(',',':')));print('P196_COMPLETED_PROOF_BINDING_JSON_END')
if __name__=='__main__':main()
