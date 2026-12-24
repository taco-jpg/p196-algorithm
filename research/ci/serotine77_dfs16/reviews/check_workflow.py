from pathlib import Path
import ast, hashlib, json, re, subprocess, yaml
r=Path('/tmp/p196_r77_dfs16/gate_draft')
out=r.parent/'independent_control_review'
w=yaml.safe_load((r/'workflow.yml').read_text())
checks=[]
def check(n,c):
    if not c: raise AssertionError(n)
    checks.append(n)
check('one push trigger',set(w['on'])=={'push'})
push=w['on']['push']
check('sole finite r77 branch',push['branches']==['research/serotine77-tailbridge-verify-20261224'])
check('only own control/workflow path trigger',push['paths']==['research/ci/serotine77_dfs16/**','.github/workflows/research-serotine77-tailbridge.yml'])
check('read-only repository permission',w['permissions']=={'contents':'read'})
check('serial original concurrency group',w['concurrency']=={'group':'serotine77-original-tailbridge','cancel-in-progress':False})
check('one isolated job',list(w['jobs'])==['assigned-dfs16-only'])
j=w['jobs']['assigned-dfs16-only']
check('isolated hosted runner',j['runs-on']=='ubuntu-24.04')
check('outer finite timeout',j['timeout-minutes']==240)
check('one Lean thread',j['env']['LEAN_NUM_THREADS']=='1')
steps=j['steps']
check('pinned read-only checkout',steps[1]['uses']=='actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683' and steps[1]['with']['persist-credentials'] is False)
check('single control sparse checkout',steps[1]['with']['sparse-checkout'].split()==['research/ci/serotine77_dfs16','.github/workflows/research-serotine77-tailbridge.yml'])
check('artifact always preserved',steps[-1]['if']=='always()' and steps[-1]['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02')
check('hidden receipts included',steps[-1]['with']['include-hidden-files'] is True and steps[-1]['with']['if-no-files-found']=='error')
check('all raw receipt exposure always',steps[-2]['if']=='always()' and 'FIRST FAILED NATIVE STAGE LOG' in steps[-2]['run'])
shells=[]
python_blocks=[]
for i,s in enumerate(steps):
    if 'run' not in s: continue
    code=s['run']
    check('shell stage '+str(i)+' strict pipefail',code.startswith('set -euo pipefail'))
    result=subprocess.run(['bash','-n'],input=code,text=True,capture_output=True)
    check('shell stage '+str(i)+' syntax',result.returncode==0)
    shells.append({'step':i,'name':s['name'],'bash_n_exit':result.returncode,'source_sha256':hashlib.sha256(code.encode()).hexdigest()})
    for match in re.finditer(r"<<'([A-Za-z_0-9]+)'[^\n]*\n(.*?)\n\1(?:\n|$)",code,re.S):
        ast.parse(match.group(2))
        python_blocks.append({'step':i,'delimiter':match.group(1),'source_sha256':hashlib.sha256(match.group(2).encode()).hexdigest()})
preflight=steps[2]['run']
check('first attempt only',"os.environ['GITHUB_RUN_ATTEMPT']=='1'" in preflight)
check('flags fail closed',"c['ready_to_execute'] is True and c['launch_enabled'] is True" in preflight)
check('six imports zero old gates',"len(p['accepted_modules'])==6" in preflight and "p['accepted_dependency_compilations']==0" in preflight and "p['accepted_dependency_replays']==0" in preflight)
check('exact target source and audit preflight', '282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e' in preflight and 'f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a' in preflight and "p['new_endpoint_count']==16" in preflight)
check('actual executed workflow retained', 'executed-workflow.yml' in preflight)
runtime=steps[4]['run']
check('official exact Lean release', 'https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst' in runtime)
check('archive hash before extraction',runtime.index('6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe')<runtime.index('tar --zstd'))
check('official checker pinned source', 'https://github.com/leanprover/lean4checker' in runtime and 'e11f65c651edd58d68ba260015d2bfde5102cd7f' in runtime and 'checkout --quiet --detach FETCH_HEAD' in runtime)
check('prepare before bootstrap before verification', ' prepare --out ' in steps[3]['run'] and ' runtime --out ' in steps[5]['run'] and ' verify --out ' in steps[6]['run'])
check('no GH token passed in workflow', 'GH_TOKEN' not in (r/'workflow.yml').read_text() and 'GITHUB_TOKEN' not in (r/'workflow.yml').read_text())
b=(r/'workflow.yml').read_bytes()
report={'schema':'p196-dfs16-independent-workflow-review-v1','status':'PASS_WORKFLOW_STRUCTURE_PENDING_MANIFEST_FREEZE','workflow':{'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()},'manifest_binding':j['env']['MANIFEST_SHA'],'checks':checks,'checks_count':len(checks),'shell_syntax_blocks':shells,'embedded_python_blocks':python_blocks,'actual_shell_bodies_executed':False,'native_calls':0,'remote_mutations':0,'unresolved_structure_findings':[]}
f=out/'workflow_structure_review.json'
f.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'path':str(f),'bytes':f.stat().st_size,'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'checks':len(checks),'shellblocks':len(shells),'pythonblocks':len(python_blocks),'manifest_binding':j['env']['MANIFEST_SHA']}))
