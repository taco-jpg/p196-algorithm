function bindScalarR1Failure(d,p,hash){
 const checks=[],req=(v,s)=>{if(!v)throw new Error(s);checks.push(s);},f=d.files,base="r91-q5-nine-rows-r1-",run=base+"run/",ev=run+"modules/00-ElevenFiveFourFiveNextScalar/evidence/",parse=s=>JSON.parse(f[s].text);
 const control=parse(base+"prepare/packet/control.json"),result=parse(run+"result.json"),compile=parse(ev+"compile.json");
 req(d.checks===312&&Object.keys(f).length===27&&Object.keys(d.statuses).length===19,"complete312 frame checks/27exact/19absent");
 req(f[base+"prepare/packet/control.json"].sha256===p.expected_prepared_control.sha256,"exact reviewed prepared control");
 req(JSON.stringify(control)===JSON.stringify(parse(run+"control.json")),"whole run control values identical");
 req(result.status==="FAILED"&&result.native_processes===1&&result.accepted_modules.length===0,"one failed process/zero accepted prefix");
 req(result.source_commit==="ff046bcb165d6ea0e86ea4065ea77744e1473414"&&String(result.workflow_run)==="51903096082","exact original head/run");
 req(result.failed_module==="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","first scalar only");
 req(compile.status==="FAIL"&&compile.exit_code===1&&compile.seconds===359.35025857,"actual compile failure/timing");
 req(compile.source_sha256===p.files["sources/ElevenFiveFourFiveNextScalar.lean.txt"].sha256,"exact current source compiled");
 req(compile.audit_source_sha256===p.files["audits/ElevenFiveFourFiveNextScalar.lean.txt"].sha256,"exact unchanged full audit staged");
 req(JSON.stringify(compile.limits)===JSON.stringify({memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}),"original resource caps unchanged");
 req(compile.LEAN_NUM_THREADS==="1","one native thread");
 req(f[ev+"compile.log"].text==="INTERNAL PANIC: out of memory\n","literal OOM diagnostic; no source location inferred");
 req(hash(f[ev+"compile.log"].text)===compile.log_sha256,"diagnostic digest");
 for(const path of [run+"work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.olean",ev+"replay.json",ev+"audit.json",run+"modules/01-ElevenFiveFourFiveNextPhysical/evidence/compile.json"])req(d.statuses[path]?.status==="ABSENT","original absence "+path);
 for(const short of ["ElevenFiveFourFiveNextScalar","ElevenFiveFourFiveNextPhysical"]){
  req(f[base+"prepare/packet/work/P196/Direct196Nongrowth/"+short+".lean"].text===p.files["sources/"+short+".lean.txt"].content,"staged source "+short);
  req(f[base+"prepare/packet/audits/"+short+".lean.txt"].text===p.files["audits/"+short+".lean.txt"].content,"staged full audit "+short);
  req(f[run+"work/P196/Direct196Nongrowth/"+short+".lean"].text===p.files["sources/"+short+".lean.txt"].content,"run source "+short);
 }
 const job=parse(base+"job-outcomes.json");
 req(job.source_commit===result.source_commit&&String(job.workflow_run)===String(result.workflow_run)&&String(job.workflow_attempt)==="1","original job identity/a1");
 req(job.outcomes.PREPARE_OUTCOME==="success"&&job.outcomes.RUNTIME_OUTCOME==="success"&&job.outcomes.NATIVE_OUTCOME==="failure","actual step outcomes");
 const foundation=parse(base+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json");
 req(foundation.native_processes===0&&foundation.dependency_compilations===0&&foundation.dependency_replays===0,"zero old native in preparation");
 return {schema:"p196-r129-scalar-r1-original-failure-binding-v1",status:"PASS_EXACT_ORIGINAL_OOM_FAILURE_NO_ACCEPTANCE",check_count:checks.length,checks,decoder_checks:d.checks,run:51903096082,job:160470932308,attempt:1,source_commit:result.source_commit,compile,raw_error:f[ev+"compile.log"].text,accepted_groups_unchanged:157,accepted_prefix:[],original_log_acquisitions:1,original_archive_acquisitions:0,limitation:"Original complete ZIP not acquired. All27 required failure-projection files and explicit19 absent members preserved. The diagnostic has no declaration location. No repaired performance or proof acceptance claim."};
}