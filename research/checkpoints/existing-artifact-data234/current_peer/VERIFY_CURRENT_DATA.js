function reviewData234(input,H){
const {files:f,descriptor:d,carrier:c,readback:rb,raws,original233,original233Review,original234Runner,original234Hook}=input,rows=[];
const eq=(a,b)=>H.canon(a)===H.canon(b),pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
const check=(name,pass)=>rows.push({name,pass});const parse=p=>JSON.parse(f[p]);
check("complete carrier",pinEq(H.fingerprint(raws.carrier),d.custody.full_carrier));
check("whole readback",pinEq(H.fingerprint(raws.readback),d.custody.whole_readback));
check("complete24 unique bodies",Object.keys(f).length===24&&c.manifest.length===24&&rb.files.length===24&&new Set(c.manifest.map(x=>x.path)).size===24);
for(const p of c.manifest){const r=rb.files.find(x=>x.path===p.path);check("whole body:"+p.path,pinEq(H.fingerprint(f[p.path]),p)&&pinEq(r,p));}
check("genuine original DATA233 worker",f["reference/DATA233_EXPORTER.py"]===original233["DATA_EXPORTER.py"]);
check("genuine original DATA233 workflow",f["reference/DATA233_WORKFLOW.yml.txt"]===original233["WORKFLOW.yml.txt"]);
check("genuine original DATA233 disabled template",f["reference/DATA233_ACTIVATION.TEMPLATE.json"]===original233["ACTIVATION.TEMPLATE.json"]);
check("original genuine133/14 report exact",f["reference/DATA233_GENUINE_REVIEW.json"]===original233Review);
check("fbce helper exact",f["PUBLIC_EVIDENCE_EXPORT.py"]===original233["PUBLIC_EVIDENCE_EXPORT.py"]&&pinEq(H.fingerprint(f["PUBLIC_EVIDENCE_EXPORT.py"]),d.operative.unchanged_helper));
check("original actual234 runner exact",f["reference/ORIGINAL234_NATIVE_RUNNER.py.txt"]===original234Runner);
check("actual234 original hook exact",f["failure/ORIGINAL234_FAILURE_HOOK.json"]===original234Hook);
const delta=parse("EXACT_DATA_DELTA.json");
for(const [kind,current,base,n]of[["worker","DATA_EXPORTER.py","reference/DATA233_EXPORTER.py",5],["workflow","WORKFLOW.yml.txt","reference/DATA233_WORKFLOW.yml.txt",4]]){
 const groups=delta[kind+"_groups"];check(kind+" exact group count",groups.length===n);let s=f[base];
 for(const g of groups){check(kind+" forward:"+g.id,s.split(g.before).length-1===g.occurrences);s=s.split(g.before).join(g.after);}check(kind+" whole forward",s===f[current]);
 s=f[current];for(const g of groups.slice().reverse()){check(kind+" inverse:"+g.id,s.split(g.after).length-1===g.occurrences);s=s.split(g.after).join(g.before);}check(kind+" whole inverse",s===f[base]);
}
const template=parse("ACTIVATION.TEMPLATE.json"),base=parse("reference/DATA233_ACTIVATION.TEMPLATE.json"),ops=delta.template_operations;
check("exact five template operations",ops.length===5&&ops.every(x=>x.path.length===1));const forward=JSON.parse(JSON.stringify(base));
for(const op of ops){check("template prior:"+op.path[0],eq(forward[op.path[0]],op.before));forward[op.path[0]]=op.after;}
check("template whole forward",JSON.stringify(forward,null,2)+"\n"===f["ACTIVATION.TEMPLATE.json"]);const inverse=JSON.parse(JSON.stringify(template));
for(const op of ops.slice().reverse()){check("template current:"+op.path[0],eq(inverse[op.path[0]],op.after));inverse[op.path[0]]=op.before;}
check("template whole inverse",JSON.stringify(inverse,null,2)+"\n"===f["reference/DATA233_ACTIVATION.TEMPLATE.json"]);
const spec=JSON.parse(f["DATA_EXPORTER.py"].match(/SPECS = ([\s\S]*?)\nHELPER_SHA256/)[1]),s=spec["234"],hook=parse("failure/ORIGINAL234_FAILURE_HOOK.json");
check("worker and template sole identical234 spec",eq(Object.keys(spec),["234"])&&eq(spec,template.exact_original_specs));
for(const [key,value]of Object.entries({run_id:52552285774,job_id:162597471848,head:"14a82e808154f7a4eefaf9bf84fc33e9ce554107",artifact_id:18157971155,artifact_bytes:1474477,artifact_sha256:"34245b93399000713941c417b0bc8e6ad74ea28e11e3ec56980f048c87f95b73",runner_sha256:"c93d44f7bcd2c0406baa624ee7e0702d8ab44e7e35344276e271d8ec5a22bfbf",conclusion:"failure"}))check("exact original spec:"+key,s[key]===value);
check("one original failed module",eq(s.targets,["OneEightLow111FiveThirteenNineSuccessor"]));
check("actual2950 versus rendered2949 explicit",s.extra_public_log.expected_bytes===2950&&hook.source_log_bytes_read===2950&&H.utf8(s.extra_public_log.public_text_without_final_line_endings).length===2949&&s.extra_public_log.public_text_without_final_line_endings===hook.log_excerpt.replace(/[\r\n]+$/,""));
check("failed leaf not promoted",hook.stage_elapsed_seconds==="7.527931779"&&d.evidence_requirements.whole_original_cost===null);
for(const [file,pin]of[["DATA_EXPORTER.py",d.operative.worker],["WORKFLOW.yml.txt",d.operative.workflow],["ACTIVATION.TEMPLATE.json",d.operative.activation_template]])check("current operative pin:"+file,pinEq(H.fingerprint(f[file]),pin));
check("fresh disabled authority",template.enabled===false&&template.task===null&&template.approved_task_id===null&&template.activation_id===null&&template.approved_preparation_commit===null&&template.current_data_review_pin===null&&template.deduplication===null);
check("zero native/provider/git mutation",template.native_runs===0&&template.provider_runs===0&&template.git_writes===0);
check("fixed current actor",template.required_actual_actor.owner==="bowen"&&template.required_actual_actor.agentNumber===797);
check("rate-limit reset preserved",d.rate_limit_observation.reset===1798560993&&d.rate_limit_observation.artifact_API_retry_before_reset===false);
return{schema:"p196-root797-current-DATA234-independent-comparisons-v1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,prior133_suite_repeated:false,native_provider_helper_or_artifact_execution:false};
}