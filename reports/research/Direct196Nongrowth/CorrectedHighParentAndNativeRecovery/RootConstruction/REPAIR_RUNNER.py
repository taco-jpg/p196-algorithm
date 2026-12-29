import pathlib,json,hashlib,os,ast
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115')
assert not (r/'RESULT.json').exists()
assert json.loads((r/'ACTIVATION.json').read_text())['enabled'] is False
hist=r/'metadata-history/runner-v1'
hist.mkdir(parents=True,exist_ok=True)
for name in ['RUN.py','PLAN.json','INPUT.json','MATERIALIZATION.json','ACTIVATION.json']:
 b=(r/name).read_bytes()
 with (hist/name).open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
old=(r/'RUN.py').read_text()
anchor='def run():\n'
helper='''def cleanup_child_group(proc):
    started=time.monotonic()
    issues=[]
    try: os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError: pass
    except Exception as exc: issues.append("TERM:"+repr(exc))
    try: proc.wait(timeout=0.5)
    except subprocess.TimeoutExpired: pass
    except Exception as exc: issues.append("TERM_WAIT:"+repr(exc))
    try: os.killpg(proc.pid,signal.SIGKILL)
    except ProcessLookupError: pass
    except Exception as exc: issues.append("KILL:"+repr(exc))
    code=None
    try: code=proc.wait(timeout=max(0.001,5-(time.monotonic()-started)))
    except Exception as exc: issues.append("FINAL_WAIT:"+repr(exc))
    return code,time.monotonic()-started,issues

'''
assert old.count(anchor)==1
new=old.replace(anchor,helper+anchor)
start=new.index('        code=None; error=None; timed_out=False; cleanup=0.0; active=0.0\n')
end=new.index('        total+=active; cleanup_total+=cleanup\n',start)
prior=new[start:end]
replacement='''        code=None; error=None; timed_out=False; cleanup=0.0; active=0.0
        proc=None; cleanup_issues=[]
        begin=time.monotonic()
        try:
            if i:
                for v in same_object.values(): verify(v["path"],v["sha256"])
            begin=time.monotonic()
            with out.open("wb") as so,err.open("wb") as se:
                proc=subprocess.Popen(s["argv"],cwd=s["cwd"],env=env,stdout=so,stderr=se,start_new_session=True)
                event["pid"]=proc.pid
                event["pgid"]=os.getpgid(proc.pid)
                event["monotonic_start"]=begin
                write(ROOT/("CHILD_"+str(i+1)+"_STARTED.json"),
                      {"stage":event,"plan":pin(ROOT/"PLAN.json"),
                       "claim":p["claim"],"before_wait":True},True)
                try:
                    code=proc.wait(timeout=max(0.001,cap-(time.monotonic()-begin)))
                    active=time.monotonic()-begin
                except subprocess.TimeoutExpired:
                    active=time.monotonic()-begin; timed_out=True
                    code,cleanup,cleanup_issues=cleanup_child_group(proc)
        except BaseException as exc:
            error=repr(exc)
            active=time.monotonic()-begin
            if proc is not None:
                code,cleanup,cleanup_issues=cleanup_child_group(proc)
        if cleanup_issues:
            error=(error or "")+" CLEANUP:"+repr(cleanup_issues)
        event["cleanup_issues"]=cleanup_issues
        event["cleanup_qualification"]="Managed cleanup only; no unconditional bound after host destruction or unobserved process termination."
'''
new=new[:start]+replacement+new[end:]
ast.parse(new)
with (r/'RUN.py').open('w') as f:f.write(new);f.flush();os.fsync(f.fileno())
inverse={'schema':'root370-P-native-runner-narrow-repair-v1','old_runner_git_blob':'375248b2a5ee572de2251a30bbadc6f698595e49','edits':[{'old':anchor,'new':helper+anchor},{'old':prior,'new':replacement}],'reason':'Durable child PID/PGID receipt before wait and unconditional group KILL during managed failure cleanup; preserve all original evidence.','source_or_audit_edits':0,'native_calls':0}
back=new
for e in reversed(inverse['edits']):
 assert back.count(e['new'])==1
 back=back.replace(e['new'],e['old'])
assert back==old
with (r/'RUNNER_REPAIR.json').open('x') as f:json.dump(inverse,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
(r/'PLAN.json').unlink()
def pin(p):
 b=pathlib.Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
print(json.dumps({'status':'PATCHED_NO_NATIVE','runner':pin(r/'RUN.py'),'inverse':pin(r/'RUNNER_REPAIR.json'),'prior_preserved':list(str(p) for p in hist.iterdir()),'source_audit_edits':0,'native_calls':0}))
