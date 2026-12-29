import ast, json, pathlib, re, sys
sys.path.insert(0,'/workspace/p196-root301-work')
from p196_io import ROOT, identity, exact, save, encode
base=ROOT/'native-continuation'; checks=[]
def check(name, condition):
    checks.append({'name':name,'passed':bool(condition)})
    if not condition: raise AssertionError(name)
def spans(body, edits):
    raw=body.encode()
    for i,e in enumerate(edits):
        pos=e['start_utf8']; old=e['old'].encode(); new=e['new'].encode()
        check('sequential exact span '+str(i),pos>=0 and raw[pos:pos+len(old)]==old)
        raw=raw[:pos]+new+raw[pos+len(old):]
    return raw
s=json.loads((base/'SOURCE.json').read_bytes());records={r['role']:r for r in s['records']}
check('exact source packet',identity((base/'SOURCE.json').read_bytes())=={'bytes':1829678,'git_blob':'937856e7a0c7e9d18cf0d76bd3d5bdf5d844900d','sha256':'4a1da58cd58d9d5d7fd0ca653ed6807f412b3d77baf04556bec822897c3c1405'})
check('unique complete36 records',len(records)==len(s['records'])==36)
for name,r in records.items():
    check('complete inline '+name,exact(identity(r['body'].encode()),r['identity']))
pairs=json.loads(records['correspondence.json']['body'])
check('whole12 pairs',len(pairs['pairs'])==pairs['pair_count']==12)
for p in pairs['pairs']:
    for phase in ('before','after'):
        check(p['name']+' '+phase+' identity',exact(identity(p[phase]['body'].encode()),p[phase]['identity']))
    check(p['name']+' forward',spans(p['before']['body'],p['forward'])==p['after']['body'].encode())
    check(p['name']+' inverse',spans(p['after']['body'],p['inverse'])==p['before']['body'].encode())
    role='controls/'+p['name'] if 'controls/'+p['name'] in records else p['name']
    check(p['name']+' operative after',p['after']['body']==records[role]['body'])
check('153 bidirectional spans',sum(len(p['forward']) for p in pairs['pairs'])==sum(len(p['inverse']) for p in pairs['pairs'])==153)
manifest=json.loads(records['source-manifest.json']['body']);recipe=json.loads(records['recipe.json']['body']);contract=json.loads(records['contract.json']['body'])
for r in manifest['files']:
    raw=(base/'materialized/controls'/r['path']).read_bytes()
    check('materialized control '+r['path'],exact(identity(raw),r))
    if r['path'].endswith('.py'):ast.parse(raw,filename=r['path']);check('Python syntax '+r['path'],True)
for r in recipe['input_materialization']['input_data_files']:
    check('whole external input '+r['path'],exact(identity((base/'materialized/controls'/r['path']).read_bytes()),r))
binding=json.loads((base/'derived-binding.json').read_bytes());donor=json.loads((base/'donor-binding.json').read_bytes())
check('only two binding fields changed',{k for k in set(binding)|set(donor) if binding.get(k)!=donor.get(k)}=={'control_files','compiler_policy_execution'})
check('exact source/domain/runtime/native command/cache epoch',all(binding[k]==donor[k] for k in ['source','candidate_commit','candidate_tree','runtime_contract','native_command','cache_epoch']))
execution=binding['compiler_policy_execution'];check('all7492 fresh with zero inherited',execution['fresh_official_replays_required']==7492 and execution['accepted_unchanged_count_required']==0 and not execution['inherited_replay_acceptance'])
check('only compilation-progress reuse',execution['compilation_progress_only'] and execution['cache_restore_allowed'] and not execution['cache_fallback_allowed'] and not execution['native_acceptance'])
check('closed donor DATA',execution['donor']['original_data_commit']=='133a57c1bb1466f95dc61274253054d689a2a635')
check('genuine already adopted donor',json.loads(records['evidence/donor-Root-adoption.json']['body'])==json.loads((ROOT/'failed-full-Root-DATA-adoption.json').read_bytes()))
workflow=records['controls/workflow.yml.in']['body'];times=[int(x) for x in re.findall(r'^        timeout-minutes: (\d+)$',workflow,re.M)]
check('360 total explicit step minutes',sum(times)==360)
check('unchanged360 job cap','    timeout-minutes: 360\n' in workflow)
check('five distinct render tokens',set(re.findall(r'@@[A-Z_0-9]+@@',workflow))=={'@@BRANCH@@','@@CANDIDATE_COMMIT@@','@@CANDIDATE_TREE@@','@@BINDING_SHA256@@','@@POLICY_AUTHORIZATION_SHA256@@'})
check('exact restore no fallback','fail-on-cache-miss: true' in workflow and 'restore-keys:' not in workflow and execution['donor']['cache_key'] in workflow)
check('unchanged native limits',recipe['unchanged_bounds']['native_phase_seconds']==18480 and recipe['unchanged_bounds']['compiler_wall_seconds']==1200 and recipe['unchanged_bounds']['virtual_memory_kib']==8388608 and recipe['unchanged_bounds']['compiler_j']==1)
fixtures=json.loads(records['author-fixtures-2/compiler-policy-tests.json']['body'])
check('author fixture outcome retained',fixtures['status']=='passed' and fixtures['actual_count']==fixtures['expected_count']==40 and not fixtures['errors'] and not fixtures['failures'] and not fixtures['skips'])
check('new operational actuals unbound',all(s[k] is None for k in ['actual_GitHub_tests','actual_activation','actual_authority','actual_binding','actual_controller','actual_native']))
out={'schema':'p196.root301.native-continuation.source-checks.v1','status':'PASS_SOURCE_AND_DERIVED_BINDING_ONLY','source':identity((base/'SOURCE.json').read_bytes()),'binding':identity((base/'derived-binding.json').read_bytes()),'checks':checks,'count':len(checks),'author_tests_are_not_root_execution':True,'native_acceptance':False,'authority':None,'controller':None,'main_updated':False}
save('native-continuation/Root-source-checks.json',encode(out))
print(json.dumps({'status':out['status'],'count':len(checks),'receipt':identity(encode(out)),'fixtures_fields':list(fixtures)},sort_keys=True))
