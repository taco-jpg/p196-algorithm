return function check(input,H){
const checks=[],r=input.refs,b=input.bodies;const ck=(name,ok)=>checks.push({name,ok:!!ok});const raw=k=>b[r[k].git_blob],obj=k=>JSON.parse(raw(k));
for(const[k,p]of Object.entries(r)){const q=H.pin(raw(k));ck("whole:"+k,q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob);}
for(const k of ["script","workflow"]){const delta=obj(k+"_delta");let forward=raw("donor_"+k);for(const e of delta.edits){ck(k+" exact forward occurrence "+checks.length,forward.split(e.before).length-1===e.count);forward=forward.split(e.before).join(e.after);}ck(k+" whole forward",forward===raw(k));let inverse=raw(k);for(const e of [...delta.edits].reverse()){ck(k+" exact inverse occurrence "+checks.length,inverse.split(e.after).length-1===e.count);inverse=inverse.split(e.after).join(e.before);}ck(k+" whole inverse",inverse===raw("donor_"+k));}
const p=obj("plan"),op=obj("donor_plan"),sel=obj("selection"),native=obj("native_plan"),done=obj("completion"),prep=obj("prepare"),out=obj("outcome");
const normalize=x=>Array.isArray(x)?x.map(normalize):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])])):x;const same=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
for(const k of ["schema","status","execution_authorized","repository","permissions","write_policy","limits","io_policy","original_preflights","terminal_projection","partial_outcome_policy"])ck("unchanged inherited:"+k,same(p[k],op[k]));
const tuple=sel.targets.map((t,i)=>Object.fromEntries([["index",i+1],...["source","module","full","imported","events","queue_dependencies","files","spec"].map(k=>[k,t[k]])]));
ck("exact original selected source specs",same(p.fixed_sources,tuple));
ck("original run/job/head",p.original_artifact.run===out.run&&p.original_artifact.job===out.job&&p.original_artifact.head===out.head);
ck("original artifact exact",p.original_artifact.artifact===out.original_artifact.id&&p.original_artifact.archive_bytes===out.original_artifact.size_in_bytes&&"sha256:"+p.original_artifact.archive_sha256===out.original_artifact.digest);
ck("original upload783",p.original_artifact.expected_file_count===783&&raw("original_log").includes("there will be 783 files uploaded"));
ck("native counts",done.native_processes===13&&done.provider_builds===0&&done.provider_replays===0&&done.final_shared_integrity_errors.length===0&&p.expected_native_processes===13);
ck("three accepted exact",same(p.expected_qualified_sources,done.accepted)&&done.accepted.length===3);
ck("source order exact",same(p.fixed_sources.map(t=>t.source.git_blob),done.source_order));
ck("failed consumed original",obj("failed").accepted===false&&p.source_expectations[2].recorded_state==="FAILED_CONSUMED"&&p.source_expectations[2].expected_consumption!==null);
ck("skipped unconsumed original",obj("skipped").status==="SKIPPED_DEPENDENCY"&&p.source_expectations[3].recorded_state==="SKIPPED_DEPENDENCY"&&p.source_expectations[3].expected_consumption===null&&obj("skipped").native_processes===0);
ck("skip real dependency",same(obj("skipped").blocked_by,p.fixed_sources[3].queue_dependencies));
ck("original shared89/193",prep.provider_count===89&&prep.context_files===193&&p.original_context.initial_providers===89&&p.original_context.initial_context_files===193);
ck("shared ready",same(p.aggregate_expectations.queue_ready,prep.ready));
ck("completion and result pins",same(p.aggregate_expectations.queue_completion,r.completion)&&same(p.aggregate_expectations.queue_result,done.result));
for(const[k,row]of Object.entries(p.native_controls))ck("frozen native:"+k,same(native.fresh[k],row.pin));
const originalPins=new Set([...out.diagnostics.map(d=>d.pin.git_blob),...out.fragments.map(d=>d.descriptor.original.git_blob)]);
for(const[k,pin]of Object.entries(p.observed_member_pins))ck("observed original:"+k,originalPins.has(pin.git_blob));
ck("45 selected observed roles",Object.keys(p.observed_member_pins).length===45);
ck("no extra original archive/log requests",p.io_policy.original_artifact_download_requests===1&&p.io_policy.job_log_requests===0&&p.io_policy.wrapper_artifact_download_requests===0);
ck("no original code execution",["compiler_calls","provider_calls","runtime_calls","test_calls","target_calls"].every(k=>p.io_policy[k]===0));
ck("same inherited skipped validation",raw("script").includes('all(raw("stage_"+k) is None for k in STAGES) and (skipped is None or skipped==state)'));
return {checks,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,qualification:"Static exact publisher review; no original artifact acquisition, payload execution or native action.",archive_requests:0,native_calls:0};
};