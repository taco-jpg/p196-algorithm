from pathlib import Path
import ast,difflib,hashlib,json,re
BASE=Path('/workspace/p196-prior-review301/full-continuation')
B,A,O=BASE/'before',BASE/'after',BASE/'package'
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def encoded(v):return (json.dumps(v,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def save(name,v):
    raw=encoded(v);(O/name).write_bytes(raw);return pin(raw)
checks=[]
def check(name,condition,detail=None):
    checks.append({'name':name,'pass':bool(condition),'detail':detail})
    if not condition:raise ValueError(name)
def whole_pair(name,before,after):
    a=before.decode().splitlines(keepends=True);b=after.decode().splitlines(keepends=True)
    ao=[0];bo=[0]
    for x in a:ao.append(ao[-1]+len(x.encode()))
    for x in b:bo.append(bo[-1]+len(x.encode()))
    forward=[];inverse=[];raw=before;delta=0
    for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
        if tag=='equal':continue
        old=''.join(a[i:j]);new=''.join(b[k:l]);start=ao[i]+delta
        check(name+':forward-preimage-'+str(len(forward)),raw[start:start+len(old.encode())]==old.encode())
        raw=raw[:start]+new.encode()+raw[start+len(old.encode()):]
        forward.append({'start_utf8':start,'old':old,'new':new})
        inverse.insert(0,{'start_utf8':bo[k],'old':new,'new':old})
        delta+=len(new.encode())-len(old.encode())
    check(name+':complete-forward',raw==after)
    for i,s in enumerate(inverse):
        start=s['start_utf8'];old=s['old'].encode();new=s['new'].encode()
        check(name+':inverse-preimage-'+str(i),raw[start:start+len(old)]==old)
        raw=raw[:start]+new+raw[start+len(old):]
    check(name+':complete-inverse',raw==before)
    return {'name':name,'before':{'identity':pin(before),'body':before.decode()},'after':{'identity':pin(after),'body':after.decode()},'forward':forward,'inverse':inverse}
manifest=json.loads((O/'source-manifest.json').read_bytes())
old_manifest=json.loads((B/'source-manifest.json').read_bytes())
for row in old_manifest['files']:
    check('complete-old-control:'+row['path'],pin((B/row['path']).read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')})
for row in manifest['files']:
    check('complete-current-control:'+row['path'],pin((A/row['path']).read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')})
changed=[r['path'] for r in manifest['files'] if (B/r['path']).read_bytes()!=(A/r['path']).read_bytes()]
check('exact-six-executable-bodies',set(changed)=={'final_full_gate.py','compiler_policy_transition.py','compilation_progress.py','cache_metadata_preflight.py','workflow.yml.in','test_compiler_policy_transition.py'})
pairs=[whole_pair(n,(B/n).read_bytes(),(A/n).read_bytes()) for n in changed]
metadata=['source-manifest.json','binding-template.json','authority-template.json','contract.json','recipe.json','role-interface.json']
pairs += [whole_pair(n,(B/n).read_bytes(),(O/n).read_bytes()) for n in metadata]
pair_pin=save('correspondence.json',{'schema':'p196.full-continuation.whole-source-correspondence.v1','pairs':pairs,'pair_count':len(pairs),'forward_spans':sum(len(p['forward']) for p in pairs),'inverse_spans':sum(len(p['inverse']) for p in pairs)})

def definitions(body):
    tree=ast.parse(body);result={}
    for node in tree.body:
        if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef)):result[node.name]=ast.get_source_segment(body,node)
        if isinstance(node,ast.ClassDef):
            for method in node.body:
                if isinstance(method,(ast.FunctionDef,ast.AsyncFunctionDef)):result[node.name+'.'+method.name]=ast.get_source_segment(body,method)
    return result
declarations={}
for row in manifest['files']:
    name=row['path']
    if not name.endswith('.py'):continue
    before=definitions((B/name).read_text());after=definitions((A/name).read_text())
    check('declaration-domain:'+name,set(before)==set(after))
    declarations[name]={'total':len(after),'changed':[n for n in after if before[n]!=after[n]],'literal':[n for n in after if before[n]==after[n]]}
test=declarations['test_compiler_policy_transition.py']
methods=[n for n in definitions((A/'test_compiler_policy_transition.py').read_text()) if n.startswith('CompilerPolicyBoundaryTests.test_')]
check('all40-policy-methods',len(methods)==40)
check('five-owned-methods-only',len(test['changed'])==5 and all(n.startswith('CompilerPolicyBoundaryTests.test_') for n in test['changed']))
for name,expected in [('final_full_gate.py',['load_binding']),('compiler_policy_transition.py',['authorize']),('compilation_progress.py',['require_donor_relation','load_donor']),('cache_metadata_preflight.py',[])]:
    check('narrow-declarations:'+name,declarations[name]['changed']==expected)
old_w=(B/'workflow.yml.in').read_text();w=(A/'workflow.yml.in').read_text()
old_steps=re.findall(r'^        timeout-minutes: (\d+)$',old_w,re.M);new_steps=re.findall(r'^        timeout-minutes: (\d+)$',w,re.M)
check('step-budget',sum(map(int,old_steps))==358 and sum(map(int,new_steps))==360 and len(old_steps)==16 and len(new_steps)==17)
check('job-budget','    timeout-minutes: 360\n' in w)
check('one-exact-strict-restore',w.count('uses: actions/cache/restore@v4')==1 and '--timeout 45 cache-metadata-phase --' in w and '          fail-on-cache-miss: true\n' in w and 'restore-keys:' not in w)
def steps(text):
    out={}
    for block in re.split(r'^      - name:',text,flags=re.M)[1:]:
        m=re.search(r'^        id: (\w+)$',block,re.M)
        if m:out[m.group(1)]=block
    return out
os,ns=steps(old_w),steps(w)
check('only-added-restore-step',set(ns)-set(os)=={'cache_restore'} and not(set(os)-set(ns)))
for n,b in os.items():
    if n not in ('control_integrity','cache_guard'):check('literal-workflow-step:'+n,ns[n]==b)
check('five-audits',all('--timeout 270 '+n+' --' in w for n in ['fresh-incoming-full-type-audit','fresh-twelve-full-type-audit','fresh-fourteen-full-type-audit','one-low-full-type-audit','full22-full-type-audit']))
c=manifest['source_counts']
check('exact-source-counts',[c[k] for k in ['active_modules','mathematical_inputs','native_inputs','tracked_files','registered_projects','registered_endpoints']]==[7492,8181,8185,36503,685,13362])
check('current-fences',manifest['required_assembly_fence']==26 and manifest['required_transport_fence']==28)
check('literal-eleven-old-inputs',manifest['input_data_files'][:11]==old_manifest['input_data_files'])
check('thirty-three-static-leaves',len(manifest['files'])+len(manifest['input_data_files'])==33)
author=json.loads((BASE/'author-fixtures-2/author-run.json').read_bytes());test_result=author['test_receipt']
check('actual-author40-tests',author['returncode']==0 and test_result['status']=='passed' and test_result['actual_count']==40 and not test_result['errors'] and not test_result['failures'] and not test_result['skips'])
check('actual-author-source-identity',all(author['sources_before'][r['path']]=={k:r[k] for k in ('bytes','sha256','git_blob')} for r in manifest['files']))
check('actual-author-after-equality',author['sources_before']==author['sources_after'])
check('actual-author-bounded-no-native',not author['timed_out'] and not author['output_limit'] and author['native_invocations']==0 and author['elapsed_seconds']<45)
authority=json.loads((O/'authority-template.json').read_bytes())
check('genuine-authority-fields-null',all(authority[n] is None for n in ['status','executor','assembly_fence','transport_fence','binding','branch','root_source_approval','root_input_approval','not_before_utc','execution_expires_at_utc']))
check('zero-inherited-replay',authority['accepted_unchanged_count_required']==0 and authority['fresh_official_replays_required']==7492 and authority['native_acceptance'] is False)
history=['Read-only Functions resets; all six source drafts were already hosted.','Metadata calls aborted before dispatch by incoming messages performed no operation.','Exact local pin checks caught six duplicate terminal LF bytes introduced by apply_patch; only those proved bytes were removed before tests.','The first40-case run had two errors after a new fixture imported progress under a temporarily mocked verifier constant. Current import precedes that mock; complete failure output and old draft remain preserved.']
author_pin=save('author-checks.json',{'schema':'p196.full-continuation.author-source-checks.v1','checks':checks,'passed':len(checks),'failed':0,'declarations':declarations,'whole_pairs':pair_pin,'actual_local_fixture_receipt':pin((BASE/'author-fixtures-2/author-run.json').read_bytes()),'prior_failed_local_fixture_receipt':pin((BASE/'author-fixtures-1/author-run.json').read_bytes()),'qualified_history':history,'native_execution':False,'cache_restore':False,'actual_controller':None,'actual_authority':None,'runtime_fit':None})
print(json.dumps({'pairs':pair_pin,'author':author_pin,'checks':len(checks)},sort_keys=True))
