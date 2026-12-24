#!/usr/bin/env python3
"""Record exact current intake while retaining a completed historical proof scope."""
import argparse,hashlib,json,pathlib,subprocess
UPSTREAM='485abd0364fe5188b996da7f0bf326c3b5fc8a7c'
PUBLICATION='92af573a93dc23479019fd189ca711318fb086a1'
ORGANIZATION='e3a98aeb77c8d10287966b006b1b9e89cd71cd9d'
PRIOR_PATH='docs/audit/native_acceptance_intake_binding.json'
PRIOR_SHA='bf603b2fff26edacf8637347cfa58ef22cef7b1b7f218751c6acc98533eb138e'
OUTPUT='docs/audit/post_review_binding.json'
NEW_GROUPS={'Actual196TwentyOneStateLowerBound','UniformLeftRootPairTwo','W20ScalarT240OuterThird51','Actual196UniversalStateConstraint','PeriodicCapReturn'}
def need(v,m):
 if not v:raise AssertionError(m)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def math_input(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
def make(root):
 root=pathlib.Path(root).resolve()
 def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
 def snapshot(ref):
  found={}
  for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
   if row:
    meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob source');found[p.decode()]=h
  return found
 paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
 current={p:blob((root/p).read_bytes()) for p in paths if math_input(p)}
 parent=snapshot(ORGANIZATION);old={p:h for p,h in parent.items() if math_input(p)};up=snapshot(UPSTREAM)
 need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed mathematical source changed')
 added=set(current)-set(old);new_sources={p for p in added if p.endswith('.lean')}
 need(len(new_sources)==15 and added-new_sources=={'lean/registry.d/'+p+'.json' for p in NEW_GROUPS},'unexpected mathematical intake')
 need(all(current[p]==up[p] for p in added),'intake differs from frozen upstream')
 review_raw=(root/'docs/audit/pending_intake_binding.json').read_bytes();need(sha(review_raw)=='add0f22de1ea9959e82b75b5f9cecb3cad4292f94a037816f381eece9cc058c8','historical eleven-module intake changed')
 prior_raw=(root/PRIOR_PATH).read_bytes();need(sha(prior_raw)==PRIOR_SHA,'completed prior binding changed');prior=json.loads(prior_raw)
 need(prior['status']=='passed' and sha(json.dumps(old,sort_keys=True,separators=(',',':')).encode())==prior['current_mathematical_input_fingerprint_sha256'],'completed prior input identity differs')
 registry=json.loads((root/'lean/registry.json').read_text())
 for p in sorted(root.glob('lean/registry.d/*.json')):
  part=json.loads(p.read_text());need(not(set(part)&set(registry['projects'])),'duplicate registry project');registry['projects'].update(part)
 projects=registry['projects'];new_contracts={p:projects[p] for p in sorted(NEW_GROUPS)}
 new_modules={m for p in new_contracts.values() for m in p['modules']}
 need(new_modules=={p[5:-5].replace('/','.') for p in new_sources},'new module ownership differs')
 pending=[{'project':p,'endpoint':e} for p in sorted(NEW_GROUPS) for e in projects[p]['endpoints']]
 need(len(pending)==48,'new endpoint count differs')
 sources={p[5:-5].replace('/','.'):sha((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
 toolchain=(root/'lean/lean-toolchain').read_text().strip()
 tools={p:sha((root/p).read_bytes()) for p in prior['verification_tools_sha256']}
 need(tools==prior['verification_tools_sha256'] and toolchain==prior['toolchain'],'verification toolchain or tools changed')
 reg_sha=sha(json.dumps(registry,sort_keys=True).encode())
 fingerprint=sha(json.dumps({'modules':sources,'registry':reg_sha,'toolchain':toolchain},sort_keys=True).encode())
 counts={'active_lean_modules':len(sources),'registered_projects':len(projects),'endpoint_registrations':sum(len(p['endpoints']) for p in projects.values()),'unique_endpoint_names':len({e for p in projects.values() for e in p['endpoints']}),'missing_modules':[],'missing_project_contracts':[]}
 need(tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6784,542,12031,11434),'current registry counts differ')
 correction=prior['metadata_only_exception'];pinned={p:h for p,h in up.items() if math_input(p)}
 need(set(pinned)==set(current) and {p for p in current if current[p]!=pinned[p]}=={correction['path']} and pinned[correction['path']]==correction['upstream_blob'] and current[correction['path']]==correction['current_blob'],'unexpected current proof-input delta')
 return {'schema_version':1,'published_organization_commit':PUBLICATION,'preceding_pending_binding':{'path':'docs/audit/pending_intake_binding.json','sha256':sha(review_raw),'published_commit':PUBLICATION},'organization_review_scope_commit':UPSTREAM,'later_additions_outside_this_review':True,'status':'pending-additional-proof-verification','input_identity_status':'passed','current_upstream_commit':UPSTREAM,'organization_parent_commit':ORGANIZATION,'current_scope':counts,'completed_scope':prior['current_scope'],'completed_binding':{'path':PRIOR_PATH,'sha256':PRIOR_SHA,'published_commit':ORGANIZATION},'current_mathematical_input_count':len(current),'current_mathematical_input_fingerprint_sha256':sha(json.dumps(current,sort_keys=True,separators=(',',':')).encode()),'current_source_tree_sha256':fingerprint,'current_registry_sha256':reg_sha,'toolchain':toolchain,'verification_tools_sha256':tools,'metadata_only_exception':correction,'pending_modules':sorted(new_modules),'pending_endpoint_registrations':pending,'new_registry_contracts':new_contracts,'new_sources':[{'path':p,'git_blob':current[p],'sha256':sha((root/p).read_bytes())} for p in sorted(new_sources)],'all_previous_mathematical_inputs_unchanged':True,'new_compilation_claimed':False,'reason':'The completed 6,769-module source-compatible proof binding is preserved unchanged. Fifteen newer upstream Lean modules and 48 registrations are retained and statically inventoried, but their canonical proof evidence has not yet been independently bound by this organization pass. Existing upstream reports keep their exact historical claims and bytes.','historical_archive_full_verification_complete':False}
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=pathlib.Path,required=True);p.add_argument('--check',action='store_true');a=p.parse_args();record=make(a.root);path=a.root/OUTPUT
 if a.check:need(json.loads(path.read_text())==record,'current intake identity record differs')
 else:path.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'input_identity_status':'passed','proof_coverage_status':record['status'],'current_scope':record['current_scope'],'completed_scope':record['completed_scope'],'pending_modules':len(record['pending_modules']),'pending_endpoint_registrations':len(record['pending_endpoint_registrations']),'binding_sha256':sha(path.read_bytes())},sort_keys=True))
if __name__=='__main__':main()
