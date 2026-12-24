#!/usr/bin/env python3
"""Apply exact completed-evidence and documentation overlays to the published dc10 tree."""
import ast,base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
BASE='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff';TREE='41c3b6ce32bb40fafdef8d187ab67739adb4a38b'
def need(v,m):
 if not v:raise AssertionError(m)
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
need(git('rev-parse','HEAD').decode().strip()==BASE and git('rev-parse','HEAD^{tree}').decode().strip()==TREE and not git('status','--porcelain'),'published input differs')
git('config','user.name','P196 organization audit');git('config','user.email','noreply@github.com')
overlay=json.loads((controller/'audit/overlay.json').read_text());entries=overlay['entries']
need(overlay['base_commit']==BASE and len(entries)==len({e['path'] for e in entries}) and {e['path'] for e in entries}==set(overlay['approved_paths']),'overlay identity differs')
new_paths={'docs/audit/post_review_proof_binding.json','reports/research/PeriodicCapReturn/verification.json','reports/research/PeriodicCapReturn/verification_round_0001.json','reports/research/PeriodicCapReturn/verification_round_0002.json'}
applied=[]
for e in entries:
 p=e['path'];need(not p.startswith('lean/') and ((root/p).exists() or p in new_paths),'unapproved new overlay')
 old=blob((root/p).read_bytes()) if (root/p).exists() else None
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-completion-reconciliation','Authorization':'Bearer '+os.environ['GH_TOKEN']}
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+e['sha'],headers=headers)
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','unexpected blob encoding');raw=base64.b64decode(value['content']);need(blob(raw)==e['sha']==value['sha'],'overlay byte identity differs')
 destination=root/p;destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
 applied.append({'path':p,'previous_git_blob':old,'current_git_blob':e['sha']})
proof=(root/'docs/audit/post_review_proof_binding.json').read_bytes();binding=json.loads(proof)
need(hashlib.sha256(proof).hexdigest()=='8c1a87655e916cf48f3a4398dce71c7725927159bb0c48aa39414f7c27e29fd9' and binding['status']=='passed','completed binding differs')
inputs={}
for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0'):
 if p and (p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}):inputs[p]=blob((root/p).read_bytes())
need(hashlib.sha256(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()).hexdigest()==binding['current_mathematical_input_fingerprint_sha256'],'completed proof source identity differs')
for p,h in binding['verification_tools_sha256'].items():need(hashlib.sha256((root/p).read_bytes()).hexdigest()==h,'verifier helper changed')
for gate in binding['completed_current_gates']:
 raw=(root/gate['report_path']).read_bytes();need(hashlib.sha256(raw).hexdigest()==gate['report_sha256'] and blob(raw)==gate['report_git_blob'],'retained report identity differs')
try:import yaml
except ImportError:
 subprocess.run([sys.executable,'-m','pip','install','--quiet','PyYAML==6.0.2'],check=True)
 import yaml
old_text=git('show',BASE+':.github/workflows/verify.yml').decode();new_text=(root/'.github/workflows/verify.yml').read_text();old_yaml=yaml.safe_load(old_text);new_yaml=yaml.safe_load(new_text)
need(old_yaml['jobs']['verify']==new_yaml['jobs']['verify'] and old_yaml['concurrency']==new_yaml['concurrency'],'verification job or concurrency changed')
old_lines=old_text.splitlines();new_lines=new_text.splitlines();need(len(old_lines)==len(new_lines) and sum(a!=b for a,b in zip(old_lines,new_lines))==2,'workflow change exceeds required pin repair')
step=next(s for s in new_yaml['jobs']['organization']['steps'] if s.get('name')=='Fetch pinned checkpoint source snapshots')
run=step['run'];start="python3 - <<'PY'\n";need(run.startswith(start) and run.rstrip().endswith('\nPY'),'unexpected fetch wrapper')
body=run[len(start):].rsplit('\nPY',1)[0];parsed=ast.parse(body);compile(parsed,'verify.yml source-pin fetch','exec')
sets=[ast.literal_eval(n.value) for n in parsed.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='commits' for t in n.targets)]
need(len(sets)==1 and sets[0]=={'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27','ac6c154bdc8d5c9a4dafc08ffba9e34579f28476'},'historical pin set differs')
record={'status':'prepared','base_commit':BASE,'proof_coverage_status':'passed','current_scope':binding['current_scope'],'new_compilation_claimed':False,'required_workflow_pin_repair':'validated YAML and embedded Python; verification job and concurrency unchanged','overlays':applied}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
