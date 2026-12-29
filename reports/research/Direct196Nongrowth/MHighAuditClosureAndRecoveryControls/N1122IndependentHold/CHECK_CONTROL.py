#!/usr/bin/env python3
"""Exact-source control review. Only an isolated cleanup AST runs under pure mocks."""
import ast, copy, hashlib, json
from pathlib import Path
R=Path(__file__).resolve().parent
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def main():
    x=json.loads((R/'INPUT.json').read_text()); checks=[]
    def ck(name,ok):
        checks.append(dict(name=name,passed=bool(ok)))
        assert ok,name
    for k,v in x['members'].items(): ck('identity '+k,pin(v['body'].encode())==v['identity'])
    s=x['members']['controller']['body']; tree=ast.parse(s)
    fs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    def text(n): return ast.get_source_segment(s,fs[n])
    p=json.loads(x['members']['plan']['body']); d=json.loads(x['members']['disposition']['body'])
    ck('disabled plan',p['execution_authorized'] is False and p['additional_allowance_allocated'] is False)
    ck('historical RUNNING preserved',json.loads(x['members']['old_result']['body'])['status']=='RUNNING')
    ck('old charge unknown',all(p['old_accounting'][k] is None for k in ['actual_active_seconds','actual_cleanup_seconds','actual_upper_bound_seconds','combined_family_actual_bound']))
    ck('no old reusable credit',p['old_accounting']['old_reusable_credit']==0)
    ck('exact new bounds',p['bounds']==dict(active_ns=300000000000,replay_ns=120000000000,cleanup_ns=5000000000,sampled_group_rss_bytes=3*1024**3,per_process_address_space_bytes=8*1024**3,workers=1,maximum_new_attempts=1,maximum_native_stages=3))
    ck('disposition no activation',d['prospective']['execution_authorized'] is False)
    ck('default checker exact',p['stages'][1]['argv']==[p['runtime_files'][1]['path'],p['module']])
    ck('compile and audit strict',all(all(t in p['stages'][i]['argv'] for t in ['-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false']) for i in [0,2]))
    ck('full5/full12 unchanged',p['public_arities']==[5,12] and x['members']['audit']['body'].count('\nexample ')==2)
    ck('compile source contains both queries',all('#print axioms '+e.split('.')[-1] in x['members']['source']['body'] for e in p['endpoints']))
    ck('audit contains both full queries',all('#print axioms '+e in x['members']['audit']['body'] for e in p['endpoints']))
    for t in ['manager.get("agent") != 365','manager.get("approved") is not True','root.get("approved") is not True','review.get("reviewer") in (None, 388)','claim.get("status") != "active"','claim["fence"] <= 0','a.get("unknown_old_execution_acknowledged") is not True']:
        ck('activation '+t,t in text('require_activation'))
    ck('current preparation fence2 separate',x['prospective_execution_claim']['fence']==2 and x['prospective_execution_claim']['taskId']==p['required_claim_taskId'])
    ck('source and same object rechecked','validate_frozen(plan, kept)' in text('run') and 'kept.extend(products)' in text('run'))
    ck('old outcome stop gate','STOP_REPLACEMENT_RECOVER_ACCEPTED_CANDIDATE' in text('observe_old') and 'any_target_product' in text('observe_old'))
    ck('one actual Popen site',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(tree))==1)
    ck('strict standard-three whitelist','ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}' in s)
    ck('axiom duplicate and sorry rejected','len(matches) != 1' in text('axiom_gate') and '"sorryAx"' in text('axiom_gate'))
    ck('retained group final kill','finally:\n        try:\n            os.killpg(proc.pid, signal.SIGKILL)' in text('cleanup_group'))
    ck('post-exit limits and reconciliation',all(t in text('post_exit_violations') for t in ['active_ns > cap_ns','total_active_ns > bounds["active_ns"]','total_cleanup_ns > bounds["cleanup_ns"]','peak_rss > bounds["sampled_group_rss_bytes"]','not cleanup["group_vacancy_observed"]']))
    ck('stop first failure','if violations:\n                break' in text('run'))
    ck('durable file and directory','os.fsync(f.fileno())' in text('durable') and 'fsync_directory(path.parent)' in text('durable'))
    ck('child CPU and AS observed','observed_cpus != [cpu]' in text('restrict_child') and 'observed_as != (as_bytes, as_bytes)' in text('restrict_child'))
    ck('launch masks until child receipt',text('run').index('launch_mask =')<text('run').index('proc = subprocess.Popen')<text('run').index('".STARTED.json"')<text('run').index('signal.pthread_sigmask(signal.SIG_SETMASK, launch_mask)'))
    candidates=[n for n in ast.walk(fs['run']) if isinstance(n,ast.Try) and n.finalbody and isinstance(n.finalbody[0],ast.If) and ast.unparse(n.finalbody[0].test)=='start_ns is not None']
    ck('unique actual cleanup fragment',len(candidates)==1); target=candidates[0]
    frag=ast.fix_missing_locations(ast.Module(body=copy.deepcopy(target.finalbody),type_ignores=[]))
    ck('fragment cannot launch',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(frag)))
    code=compile(frag,'<exact-mocked-cleanup>','exec'); traces=[]
    for fail in [None,1,2]:
        events=[]
        class Time:
            n=0
            def monotonic_ns(self):
                self.n+=1; events.append(['time',self.n])
                if self.n==fail: raise RuntimeError('Controller received signal 15')
                return 100+self.n
        class Signal:
            SIGINT=2; SIGTERM=15; SIGKILL=9; SIG_BLOCK=0; SIG_SETMASK=2
            def pthread_sigmask(self,a,b): events.append(['mask',a]); return set()
        class Proc: pid=12345
        class PathMock:
            def exists(self): return False
        class OS:
            def killpg(self,a,b): events.append(['kill',a,b])
        class Trace:
            def format_exc(self): return 'mocked'
        def cleanup(*args): events.append(['cleanup']); return dict(cleanup_ns=1,errors=[])
        env=dict(start_ns=1,active_ns=0,proc=Proc(),time=Time(),signal=Signal(),cleanup_available=5000000000,cleanup_group=cleanup,plan=p,cleanup={},error=None,os=OS(),traceback=Trace(),seconds=str,out_path=PathMock(),err_path=PathMock())
        error=None
        try: exec(code,env)
        except BaseException as e: error=repr(e)
        traces.append(dict(interrupt_call=fail,events=events,error=error,cleanup_calls=sum(v[0]=='cleanup' for v in events),kill_calls=sum(v[0]=='kill' for v in events)))
    ck('baseline reaches cleanup',traces[0]['cleanup_calls']==1 and traces[0]['error'] is None)
    for i in [1,2]: ck('pre-mask signal countercondition '+str(i),traces[i]['cleanup_calls']==0 and traces[i]['kill_calls']==0 and traces[i]['error'] is not None)
    outer=next(n for n in fs['run'].body if isinstance(n,ast.Try) and n.handlers)
    fallback='\n'.join(ast.unparse(n) for h in outer.handlers for n in h.body)+'\n'+'\n'.join(ast.unparse(n) for n in outer.finalbody)
    ck('outer path has no cleanup fallback','cleanup_group' not in fallback and 'killpg' not in fallback)
    finding=dict(id='N1122-C01',status='OPEN_BLOCKING_CONTROL_FINDING',entry_lines=[target.finalbody[0].lineno,target.finalbody[1].lineno],summary='Managed SIGINT/SIGTERM may interrupt either initial timestamp before the cleanup mask. The exception bypasses cleanup_group and reaches an outer handler with no retained-group cleanup.',repair='Prefer a non-raising recorded-stop handler checked at safe prelaunch/supervision points; preserve explicit cleanup and accounting. A first-statement mask alone does not cover interruption during entry evaluation.',scope='Exact isolated finally AST, pure mocked time/signal/proc/path objects; no real controller run, Popen, OS signals, filesystem writes from fragment, or process probe.')
    report=dict(schema='direct386-N1122-independent-control-review-v1',status='HOLD_CONCRETE_SIGNAL_CLEANUP_FINDING',reviewer=386,author=388,checks=checks,passed_checks=len(checks),findings=[finding],isolated_mock_traces=traces,input=pin((R/'INPUT.json').read_bytes()),checker=pin(Path(__file__).read_bytes()),controller=x['members']['controller']['identity'],plan=x['members']['plan']['identity'],author105_reexecuted=False,controller_imports=0,controller_run_calls=0,controller_preflight_calls=0,native_calls=0,real_processes_created=0,real_signals_sent=0,process_or_resource_probes=0,activation=None,allocation=None)
    (R/'REPORT.json').write_text(json.dumps(report,indent=2)+'\n'); (R/'FINDINGS.json').write_text(json.dumps([finding],indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],checks=len(checks),findings=1,mock_cases=3,native=0)))
if __name__=='__main__': main()
