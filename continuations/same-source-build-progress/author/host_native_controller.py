import datetime,json,subprocess,sys
sys.path.insert(0,'/workspace/p196-root301-work')
from p196_io import ROOT,REPO,encode,save,identity
from git_objects import git,remote_head,list_tree
base=ROOT/'native-continuation'
p=json.loads((base/'controller-preparation.json').read_bytes())
ref='refs/heads/'+p['custody_branch']
observed=git(['ls-remote','origin',ref]).decode().strip()
assert observed=='', 'New custody branch already exists; inspect before any retry.'
assert list_tree(p['tree'])==p['entries']
intent={'schema':'p196.root301.native-controller.custody-intent.v1','commit':p['commit'],'tree':p['tree'],'ref':ref,'expected_ref_absent':True,'native_activation':False,'workflow_push_selector_matches':False,'main_updated':False,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
save('native-continuation/controller-custody-intent.json',encode(intent))
cmd=['git','-c','http.sslCAInfo=/opt/codex/browser-runtime/acs-proxy-ca-bundle.pem','push','--porcelain','origin',p['commit']+':'+ref]
r=subprocess.run(cmd,cwd=REPO,capture_output=True,timeout=240)
save('native-continuation/controller-custody-push.stdout',r.stdout);save('native-continuation/controller-custody-push.stderr',r.stderr)
actual=remote_head(p['custody_branch'])
out={'schema':'p196.root301.native-controller.custody-publication.v1','status':'HOSTED_EXACT_CONTROLLER_NO_ACTIVATION' if r.returncode==0 and actual==p['commit'] else 'PUSH_OR_READBACK_FAILURE','commit':p['commit'],'tree':p['tree'],'ref':ref,'observed_head':actual,'push_exit_code':r.returncode,'stdout':identity(r.stdout),'stderr':identity(r.stderr),'native_activation':False,'main_updated':False}
save('native-continuation/controller-custody-publication.json',encode(out));print(json.dumps(out,sort_keys=True),flush=True)
assert r.returncode==0 and actual==p['commit']
