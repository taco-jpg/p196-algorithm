#!/usr/bin/env python3
"""Independent text/data review. Never imports or executes either native driver."""
import argparse
import ast
import copy
import hashlib
import json
import pathlib
import re


def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--inputs', required=True)
    p.add_argument('--output', required=True)
    args = p.parse_args()
    inp = json.loads(pathlib.Path(args.inputs).read_text())
    f = inp['files']
    checks = []
    def check(name, ok, evidence=None):
        assert ok, name
        x = dict(name=name, passed=True)
        if evidence is not None:
            x['evidence'] = evidence
        checks.append(x)
    def raw(key):
        return f[key]['content']
    def obj(key):
        return json.loads(raw(key))
    def exact(d, text):
        return all(d[k] == pin(text)[k] for k in ['bytes','sha256','git_blob'])
    for k,v in f.items():
        check('Complete input body has its exact pin: '+k, exact(v,v['content']))

    driver = raw('current/run_bound_audit_continuation.py')
    builder = raw('current/prepare_audit_continuation.py')
    dt,bt = ast.parse(driver),ast.parse(builder)
    ds,bs = ast.unparse(dt),ast.unparse(bt)
    for name,tree in [('driver',dt),('builder',bt)]:
        compile(tree,'<reviewed-'+name+'>','exec')
        check('Python syntax parses without executing '+name,True)
    calls = [n for n in ast.walk(dt) if isinstance(n,ast.Call)]
    native = [n for n in calls if isinstance(n.func,ast.Attribute) and n.func.attr=='run_stage']
    check('Exactly one native-stage call site',len(native)==1)
    n=native[0]
    check('Only the audit stage can be called',isinstance(n.args[0],ast.Constant) and n.args[0].value=='audit')
    check('Unchanged single-thread warning-as-error audit command',ast.unparse(n.args[1])=="[str(args.compiler), '-DwarningAsError=true', '-j1', str(audit)]")
    check('Original work is the audit import path and working directory',ast.unparse(n.args[2])=='work' and "LEAN_PATH=str(work)" in ds)
    check('No direct process or shell API is present',not any(isinstance(n.func,ast.Attribute) and n.func.attr in ['Popen','run','call','check_call','check_output','system','execv','execve'] for n in calls))
    check('Explicit local execution switch is mandatory',"add_argument('--execute-local', action='store_true', required=True)" in ds)
    check('Exact activation and driver digests are enforced',"hashlib.sha256(ab).hexdigest() == v.activation_sha256" in ds and "digest(__file__) == a['driver_sha256']" in ds)
    check('Single distinct CPU placement is enforced',"os.sched_setaffinity(0, {cpu})" in ds and "os.sched_getaffinity(0) == {cpu}" in ds)
    check('Native process counter starts at zero and ends at one',"h.NATIVE_PROCESSES == 0" in ds and "h.NATIVE_PROCESSES == 1" in ds)
    check('Runtime validation is called before and after the audit',sum(isinstance(n.func,ast.Attribute) and n.func.attr=='validate_runtime' for n in calls)==2)
    check('Entire snapshot set is checked after the audit',"h.check_snapshots(snapshots)" in ds)
    check('Original compile/replay reused, timeout separately retained',"stages=ss[:2] + [audit_record]" in ds and "prior_failed_audit=ss[2]" in ds)
    check('Result awards no theorem admission',"acceptance_credit=0" in ds)
    check('Same full endpoint list and axiom policy are used',"old['endpoint_names']" in ds and "old['scope']['full_endpoints']" in ds and "['propext', 'Classical.choice', 'Quot.sound']" in ds)
    check('Fresh output directory is mandatory',"assert not out.exists()" in ds)
    check('Source, object, originals, runtime and helper are snapshotted',all(x in ds for x in ['source, obj, original_audit, metadata, reuse_path, old_result_path, old_activation','args.compiler, args.checker, args.runtime_receipt']))
    guard_requirements = [
        dict(name='Runtime control is explicitly pinned in activation and bound before validation',
             present="bound(a['runtime_control'])" in ds and "runtime_control=pin(Path(a['runtime_control']))" in bs),
        dict(name='Original stage receipts/logs and reused closure are cross-bound to original result records',
             present="record['dependency_reuse_sha256'] == digest(reuse_path)" in ds and
                     'json.loads(q.read_bytes()) == record' in ds and "digest(q) == record['log_sha256']" in ds),
    ]
    reconstructed={'run_bound_audit_continuation.py':driver,'prepare_audit_continuation.py':builder}
    for edit in reversed(obj('review/SUGGESTED_GUARDS.json')['edits']):
        body=reconstructed[edit['file']]
        check('Exact single authorized DATA-guard replacement: '+edit['file'],body.count(edit['after'])==1)
        reconstructed[edit['file']]=body.replace(edit['after'],edit['before'])
    for name,body in reconstructed.items():
        check('Full inverse preserves original program outside DATA guards: '+name,body==raw('v0/'+name))

    helper = raw('shared/stage_helper')
    ht=ast.parse(helper)
    hf={n.name:ast.get_source_segment(helper,n) for n in ht.body if isinstance(n,ast.FunctionDef)}
    check('Exact previously used native helper is retained',pin(helper)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
    check('Helper uses official process wall limit and kills timed-out process group',all(s in hf['run_stage'] for s in ['process.wait(timeout=SECONDS)','os.killpg(process.pid, signal.SIGKILL)','start_new_session=True']))
    check('Helper enforces unchanged object during audit',"if stage in {'replay', 'audit'}:" in hf['run_stage'] and "record.get('input_object_sha256') == record.get('object_sha256')" in hf['run_stage'])
    check('Helper audit parser rejects missing/extra/duplicate names and output',all(s in hf['parse_axioms'] for s in ['len(found) == len(expected) == len(parsed)','set(parsed) == set(expected)','not AXIOMS.sub']))
    check('Helper installs fresh exact bytes, never replacing an old file',"path.open('xb')" in hf['install'] and "path.read_bytes() == data" in hf['install'])
    limits=dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
    check('Continuation asserts unchanged exact resource limits',"dict(memory_bytes=8589934592, cpu_seconds=1200, wall_seconds=1200)" in ds)
    rt=obj('shared/runtime_control');receipt=obj('shared/runtime_receipt');manifest=obj('shared/runtime_manifest')
    check('Accepted runtime control remains byte exact',pin(raw('shared/runtime_control'))['sha256']=='51ce4bb5866f5cacc566ec3cc913eb29b20f508b216e0f0e8e3d2ac88068654c')
    check('Runtime receipt and manifest bind the exact published runtime',rt['runtime']['export_receipt_sha256']==pin(raw('shared/runtime_receipt'))['sha256'] and rt['runtime']['manifest_sha256']==pin(raw('shared/runtime_manifest'))['sha256'])
    check('Runtime receipt, manifest, compiler and checker authorities agree',receipt['status']=='PASS_TOOL_EXPORT' and receipt['toolchain']==manifest['toolchain']==rt['toolchain'] and receipt['checker_commit']==manifest['checker_commit']==rt['checker_commit'] and all(receipt[k]==manifest[k]==rt['runtime'][k] for k in ['lean_sha256','checker_sha256']))

    controls=[('paired','ACTUAL_PAIRED_EXIT_AUDIT_CONTINUATION_2.json',0,13),('finite','SEVEN_ELEVEN_FINITE_AUDIT_CONTINUATION_2.json',1,32)]
    summaries=[]
    def validate(a,label,expected_cpu,arity,record_checks=False):
        def require(name,ok,evidence=None):
            assert ok,name
            if record_checks: check(label+': '+name,True,evidence)
        require('Exact continuation scope',a['scope']==dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_audit=True))
        require('Current driver digest',a['driver_sha256']==pin(driver)['sha256'])
        for k in ['original_result','original_activation','source','audit','endpoints','original_dependency_reuse']:
            require('Exact '+k,exact(a[k],raw(label+'/'+k)))
        if 'runtime_control' in a:
            require('Exact pinned runtime control',exact(a['runtime_control'],raw('shared/runtime_control')))
        old=obj(label+'/original_activation');r=obj(label+'/original_result');m=obj(label+'/endpoints');reuse=obj(label+'/original_dependency_reuse');ss=r['stages']
        require('Same module and original activation',a['module']==old['module']==m['module']==r['module'] and r['activation_blob']==pin(raw(label+'/original_activation'))['git_blob'])
        require('Only original timeout is retried',r['status']=='FAILED' and r['native_processes']==3 and r['old_native']==0 and len(ss)==3 and [s['stage'] for s in ss]==['compile','replay','audit'] and all(s['status']=='PASS' and s['exit_code']==0 for s in ss[:2]) and ss[2]['status']=='TIMEOUT' and ss[2]['exit_code']==124)
        work=pathlib.PurePosixPath(old['output'])/'work'
        require('Same original source and object paths',a['source']['local_path']==str(work/(a['module'].replace('.','/')+'.lean')) and a['object']['local_path']==str(work/(a['module'].replace('.','/')+'.olean')))
        require('Fresh output is a sibling, outside the immutable original',pathlib.PurePosixPath(a['output']).parent==pathlib.PurePosixPath(old['output']).parent and a['output']!=old['output'] and not a['output'].startswith(old['output']+'/'))
        require('Explicit intended single CPU',a['cpu']==expected_cpu)
        require('Same complete audit and source metadata',exact(m['source'],raw(label+'/source')) and exact(m['audit'],raw(label+'/audit')) and old['source']['sha256']==r['source_sha256']==a['source']['sha256'] and old['audit']['sha256']==r['audit_sha256']==a['audit']['sha256'])
        eps=m['endpoints'];require('Exact full endpoint count, arity and names',m['full_endpoint_count']==old['scope']['full_endpoints']==r['full_endpoints']==len(eps)==1 and eps[0]['argument_count']==len(eps[0]['argument_names'])==arity and old['endpoint_names']==[e['fully_qualified_name'] for e in eps])
        audit=raw(label+'/audit')
        for e in eps:
            example=e.get('complete_audit_example',e.get('audit_example'))
            require('Complete literal expanded example is retained',example is not None and example in audit)
        require('Exact fully qualified axiom query list',re.findall(r'^#print axioms (\S+)\s*$',audit,re.M)==old['endpoint_names'])
        for s in ss:
            require('Original '+s['stage']+' JSON equals its immutable result record',obj(label+'/evidence/'+s['stage']+'.json')==s)
            require('Original '+s['stage']+' log and closure pins match',pin(raw(label+'/evidence/'+s['stage']+'.log'))['sha256']==s['log_sha256'] and s['dependency_reuse_sha256']==a['original_dependency_reuse']['sha256'])
            require('Original '+s['stage']+' source/object/audit/limits remain exact',s['source_sha256']==a['source']['sha256'] and s['audit_source_sha256']==a['audit']['sha256'] and s['object_sha256']==a['object']['sha256'] and s['object_bytes']==a['object']['bytes'] and s['limits']==limits)
        require('Official original replay used this same object',ss[1]['input_object_sha256']==a['object']['sha256'] and ss[1]['command']==[old['checker'],a['module']])
        require('Both timed-out audit logs remain empty',raw(label+'/evidence/audit.log')=='')
        require('Same helper and runtime-control location',old['stage_helper_sha256']==pin(helper)['sha256'] and ('runtime_control' not in a or a['runtime_control']['local_path']==old['runtime_control']))
        deps={d['path']:d for d in old['dependencies']}
        require('Unchanged complete dependency inventory and old-native zero',reuse['old_native']==0 and len(deps)==len(old['dependencies']) and set(deps)==set(reuse['files']))
        for path,d in deps.items():
            q=reuse['files'][path]
            require('Original copied dependency pin: '+path,q['bytes']==d['bytes'] and q['sha256']==d['sha256'] and q['source']==d['original_local_path'] and q['destination']==str(work/path))
        return dict(module=a['module'],control=pin(json.dumps(a,indent=2)+'\n'),object=a['object'],audit=a['audit'],source=a['source'],original_result=a['original_result'],cpu=a['cpu'],full_endpoints=1,argument_count=arity,old_dependency_files=len(deps),original_stages=[{k:s[k] for k in ['stage','status','exit_code','seconds','log_sha256']} for s in ss])
    for lab,name,cpu,arity in controls:
        a=obj('current/'+name);summaries.append(validate(a,lab,cpu,arity,True))
        old=obj('v0/'+name.replace('_2.json','_1.json'));inv=copy.deepcopy(a)
        del inv['runtime_control'];inv['driver_sha256']=old['driver_sha256'];inv['output']=old['output']
        check(lab+': Control changes only DATA pin, driver digest and fresh output identity',inv==old)

    # Independent DATA rejection cases; no tested driver is executed.
    negatives=[]
    for lab,name,cpu,arity in controls:
        base=obj('current/'+name)
        if 'runtime_control' not in base:
            base['runtime_control']={**pin(raw('shared/runtime_control')),'local_path':obj(lab+'/original_activation')['runtime_control']}
        mutations=[('changed audit digest',lambda a:a['audit'].__setitem__('sha256','0'*64)),('changed object digest',lambda a:a['object'].__setitem__('sha256','0'*64)),('wrong CPU',lambda a:a.__setitem__('cpu',1-cpu)),('old directory as output',lambda a:a.__setitem__('output',obj(lab+'/original_activation')['output'])),('wrong runtime control',lambda a:a['runtime_control'].__setitem__('sha256','0'*64)),('compile replay added',lambda a:a['scope'].__setitem__('new_compilations',1))]
        for label,mut in mutations:
            a=copy.deepcopy(base);mut(a)
            try:validate(a,lab,cpu,arity)
            except (AssertionError,KeyError):negatives.append(dict(case=lab+': '+label,rejected=True))
            else:raise AssertionError('Negative accepted: '+label)

    current={k:pin(v['content']) for k,v in f.items() if k.startswith('current/')}
    findings=[
      'Review is DATA-only: neither continuation driver nor its builder, native helper or runtime is executed by this checker.',
      'Both actual original compile and official same-object replay succeeded; their full imported audits timed out with empty logs. Those failed originals remain unchanged.',
      'Current controls place the two audit-only continuations on CPU 0 and CPU 1 respectively. No performance improvement is claimed before an actual run.',
      'Both original complete literal full1 audits remain byte-identical, with 13 and 32 argument endpoints respectively. No type check is removed.',
      'Exactly one audit stage is permitted per control, using the original import work directory and unchanged object. No module compilation or replay is rerun.',
      'The same native helper, 8 GiB memory, 1200 CPU seconds, 1200 wall seconds, warning-as-error, and single-thread options remain fixed.',
      'Original result, activation, stage receipts, log hashes, copied dependency inventory and exact runtime authorities are cross-checked as text/data.',
      'Object pins are bound from genuine original result/activation records. This review does not read original object bodies, old dependency binaries or runtime executable bodies.',
      'The runtime helper will verify actual compiler/checker bodies and copied files before the Root-owned continuation. This review awards no fresh binary validation credit.',
      'Independent DATA negative tests reject modified audit/object/runtime pins, changed CPU, old output reuse and added compilation scope. They are not executions of the proposed driver.',
      'Root retains exclusive execution and subsequent theorem admission authority. The proposed result awards acceptance_credit=0.',
      'Reviewer identified and, after explicit Root authorization, applied three narrow DATA-guard replacements. This authorship is disclosed; the original Root driver, builder and _1 controls remain exact immutable history. All other program bytes reverse exactly.',
    ]
    status='PASS' if all(g['present'] for g in guard_requirements) else 'BLOCKED_PENDING_EXPLICIT_ORIGINAL_BINDINGS'
    report=dict(schema='p196-independent-bound-audit-continuation-review-v1',status=status,inputs=pin(pathlib.Path(args.inputs).read_bytes()),program=pin(pathlib.Path(__file__).read_bytes()),current=current,modules=summaries,guard_requirements=guard_requirements,checks=checks,check_count=len(checks),data_rejections=negatives,data_rejection_count=len(negatives),findings=findings,finding_count=len(findings),native_executions=0,provider_original_acquisitions=0,old_binary_body_reads=0,activation_or_ref_actions=0)
    pathlib.Path(args.output).write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps(dict(status=status,checks=len(checks),data_rejections=len(negatives),findings=len(findings),report=pin(pathlib.Path(args.output).read_bytes()))))


if __name__=='__main__':
    main()
