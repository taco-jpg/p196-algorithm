import pathlib,json,os,importlib.util,argparse,hashlib,sys
prefix_count=int(sys.argv[1]);assert 0<=prefix_count<=18
root=pathlib.Path('/workspace/scratch/ab208c869d0b')
diag=root/'research_cache/direct_thirteen_following_stack_diagnostic_v1'
packet=root/'research_cache/actual20_r2_local/build_v1/packet'
plan=json.loads((diag/'LITERAL_PREFIX_PLAN.json').read_bytes())
control=json.loads((packet/'control.json').read_bytes())
helper=packet/'successor_gate.py'
assert hashlib.sha256(helper.read_bytes()).hexdigest()==control['files']['successor_gate.py']['sha256']
spec=importlib.util.spec_from_file_location('unchanged_diag_stage_helper',helper);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
assert h.NATIVE_PROCESSES==0 and h.LIMITS=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
stage=plan['prefixes'][str(prefix_count)];source=pathlib.Path(stage['source']);obj=pathlib.Path(stage['output'])
assert h.digest(source)==stage['source_pin']['sha256'] and not obj.exists()
work=diag/'work';output=diag/('root-literal%02d-attempt1'%prefix_count);assert not output.exists()
(output/'evidence').mkdir(parents=True)
args=argparse.Namespace(output=output,compiler=root/'runtime_recovery/runtime36/lean4/bin/lean',checker=root/'runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker',runtime_receipt=root/'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json')
h.validate_runtime(args,control)
audit=diag/'original/ImportedAudit.lean.txt'
snapshots={str(source):h.digest(source),str(audit):h.digest(audit),str(helper):h.digest(helper),str(diag/'LITERAL_PREFIX_PLAN.json'):h.digest(diag/'LITERAL_PREFIX_PLAN.json')}
reuse={}
for p in (work/'P196/Foundations').iterdir():
 assert p.is_file() and not p.is_symlink()
 q=root/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-run/work/P196/Foundations'/p.name
 assert h.digest(p)==h.digest(q)
 snapshots[str(p)]=h.digest(p);reuse[p.name]={'bytes':p.stat().st_size,'sha256':h.digest(p)}
h.save(output/'evidence/dependency-reuse.json',{'old_native':0,'files':reuse,'scope':'Diagnostic prefix only; no acceptance credit'})
snapshots[str(output/'evidence/dependency-reuse.json')]=h.digest(output/'evidence/dependency-reuse.json')
env=dict(os.environ,PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_PATH=str(work),LEAN_NUM_THREADS='1')
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
error=None
try:
 h.run_stage('compile',[str(args.compiler),'-DwarningAsError=true','-j1','-o',str(obj),str(source)],work,args,env,source,obj,audit,snapshots)
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control)
receipt=json.loads((output/'evidence/compile.json').read_bytes())
result={'schema':'p196-root-declaration-prefix-diagnostic-result-v1','diagnostic':'literal%02d'%prefix_count,'source_packet':'021cca670f970757f8b2cf53e8faba8d14199e0e','receipt':receipt,'error':error,'native_processes':h.NATIVE_PROCESSES,'old_native':0,'acceptance_credit':0,'scope':'Diagnostic only; not an admitted theorem source'}
h.save(output/'ROOT_DIAGNOSTIC_RESULT.json',result)
print(json.dumps(result));print((output/'evidence/compile.log').read_text()[-10000:])
