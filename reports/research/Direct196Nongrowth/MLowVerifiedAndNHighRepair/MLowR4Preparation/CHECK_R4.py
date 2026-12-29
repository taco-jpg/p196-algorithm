#!/usr/bin/env python3
"""Focused R4 inverse and recorded-stop mocks; no old suite or controller execution."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path(__file__).resolve().parent
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def main():
    d=json.loads((R/'CHECK_INPUT.json').read_text());checks=[]
    def ck(n,v):
        checks.append(dict(name=n,passed=bool(v)));assert v,n
    for k,v in d['members'].items():ck('identity '+k,pin(v['body'].encode())==v['identity'])
    new=d['members']['CONTROLLER.py']['body'];old=d['members']['history/CONTROLLER.R3.py']['body']
    p=json.loads(d['members']['PLAN.json']['body']);op=json.loads(d['members']['history/PLAN.R3.json']['body'])
    ledger=json.loads(d['members']['EXACT_CHANGE_LEDGER.json']['body'])
    restored=new
    for e in reversed(ledger['operations']):
        ck('unique inverse '+e['label'],restored.count(e['after'])==1)
        restored=restored.replace(e['after'],e['before'],1)
    ck('whole R3 inverse',restored==old)
    ck('all nested historical metadata retained',p['repair_history'][0]==op['repair_history'])
    for k in ['ledger','stages','selected','runtime','fixtures','input','history','resources','additional_budget_ns','source_compile_allowed','provider_compile_or_replay_allowed','execution_enabled']:
        ck('unchanged plan '+k,p[k]==op[k])
    ck('execution stays disabled',p['execution_enabled'] is False)
    ck('selected controller plan binding',p['controller']['git_blob']==pin(new.encode())['git_blob'])
    nt=ast.parse(new);ot=ast.parse(old)
    nf={n.name:n for n in nt.body if isinstance(n,ast.FunctionDef)};of={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)}
    for k in ['prepare','require_activation','restrict_child','audit_gate','exit_violations','pin','verify','durable']:
        ck('unchanged function '+k,ast.dump(nf[k],include_attributes=False)==ast.dump(of[k],include_attributes=False))
    ck('handler has no raise/call',not any(isinstance(n,(ast.Raise,ast.Call)) for n in ast.walk(nf['managed_interrupt'])))
    ck('only records first request','if STOP_REQUESTED is None:STOP_REQUESTED=signum' in new)
    ck('no attempted flag can skip cleanup','clean_attempted' not in new)
    ck('bounded supervisor replaces whole-stage blocking wait','timeout=min(0.05,remaining/NS)' in new and 'proc.wait(timeout=remaining)' not in new)
    ck('safe prelaunch stop gate','STOP_REQUESTED_BEFORE_POPEN_' in new)
    ck('unconditional retained-child cleanup','if proc is not None:' in ast.get_source_segment(new,nf['run']) and
       'code,clean,clean_error=cleanup(proc)' in new)
    ck('normal post-exit code also reaches final cleanup','finally:\n                active=time.monotonic_ns()-start' in new)
    ck('non-raising handler remains through final accounting',new.index('for sig in handlers:signal.signal(sig,managed_interrupt)')<new.index('    finally:\n        restore_errors=[]') and
       new.rindex('durable(ROOT/"RESULT.json",result)',0,new.index('    finally:\n        restore_errors=[]'))>new.index('result["stop_request_signal"]=STOP_REQUESTED'))
    ck('recorded stop cannot become successful continuation','if STOP_REQUESTED is not None:result["status"]="INTERRUPTED_STOP_REQUEST"' in new)
    ck('no signal request discarded with SIG_IGN','SIG_IGN' not in ast.get_source_segment(new,nf['cleanup']))
    ck('cleanup clock is protected by KILL-finally',isinstance(nf['cleanup'].body[1],ast.Assign) or any(isinstance(n,ast.Try) and n.finalbody for n in nf['cleanup'].body))
    ck('single Popen site retained',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(nt))==1)
    # Only the three changed helpers are evaluated, with no imports and fake effects.
    frag=ast.fix_missing_locations(ast.Module(body=[copy.deepcopy(nf[k]) for k in ['managed_interrupt','supervised_wait','cleanup']],type_ignores=[]))
    code=compile(frag,'<R4-pure-mocked-helpers>','exec');traces=[]
    class TimeoutExpired(Exception):pass
    for mode in ['normal_wait','signal_during_wait','already_stopped','expired_cap','signal_at_cleanup_entry','clock_error_at_cleanup_entry']:
        events=[]
        class Signal:SIGTERM=15;SIGKILL=9
        class Subprocess:pass
        Subprocess.TimeoutExpired=TimeoutExpired
        class OS:
            def killpg(self,pid,sig):events.append(['kill',pid,sig])
        class Time:
            calls=0
            def monotonic_ns(self):
                self.calls+=1;events.append(['clock',self.calls])
                if mode=='signal_at_cleanup_entry' and self.calls==1:env['managed_interrupt'](15,None)
                if mode=='clock_error_at_cleanup_entry' and self.calls==1:raise RuntimeError('synthetic clock failure')
                return 1000000000*self.calls if mode=='expired_cap' else self.calls*1000000
        class Proc:
            pid=12345
            calls=0
            def wait(self,timeout):
                self.calls+=1;events.append(['wait',timeout])
                if mode=='signal_during_wait' and self.calls==1:
                    env['managed_interrupt'](15,None);raise TimeoutExpired()
                return 0
        env=dict(STOP_REQUESTED=None,NS=1000000000,time=Time(),os=OS(),signal=Signal(),subprocess=Subprocess())
        exec(code,env)
        if mode=='already_stopped':env['managed_interrupt'](2,None)
        error=None;result=None
        try:
            result=env['cleanup'](Proc()) if 'cleanup' in mode else env['supervised_wait'](Proc(),0,500000000)
        except BaseException as e:error=repr(e)
        trace=dict(mode=mode,events=events,result=result,error=error,stop=env['STOP_REQUESTED']);traces.append(trace)
        if mode=='normal_wait':ck(mode,result==(0,False,None) and max(e[1] for e in events if e[0]=='wait')<=0.05)
        elif mode=='signal_during_wait':ck(mode,result[2]=='CONTROLLER_INTERRUPTED_SIGNAL_15' and len([e for e in events if e[0]=='wait'])==1)
        elif mode=='already_stopped':ck(mode,result[2]=='CONTROLLER_INTERRUPTED_SIGNAL_2' and not any(e[0]=='wait' for e in events))
        elif mode=='expired_cap':ck(mode,result==(None,True,None) and not any(e[0]=='wait' for e in events))
        elif mode=='signal_at_cleanup_entry':ck(mode,error is None and env['STOP_REQUESTED']==15 and any(e==['kill',12345,9] for e in events))
        else:ck(mode,error is not None and any(e==['kill',12345,9] for e in events))
    report=dict(schema='direct386-MLow-R4-focused-author-report-v1',status='PASS_FOCUSED_REPAIR_SOURCE_AND_MOCKED_HELPERS',checks=checks,check_count=len(checks),isolated_mock_cases=traces,input=pin((R/'CHECK_INPUT.json').read_bytes()),checker=pin(Path(__file__).read_bytes()),controller=pin(new.encode()),plan=pin(d['members']['PLAN.json']['body'].encode()),previous78_and28_replayed=False,controller_imports=0,controller_prepare_calls=0,controller_run_calls=0,native_calls=0,real_processes_created=0,real_signals_sent=0,allocation=None,activation=None)
    (R/'AUTHOR_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],checks=len(checks),mock_cases=len(traces),native=0)))
if __name__=='__main__':main()
