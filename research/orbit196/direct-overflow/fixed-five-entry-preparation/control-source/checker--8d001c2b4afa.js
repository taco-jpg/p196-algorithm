return function check(I,H){const out=[],ck=(name,ok)=>out.push({name,pass:!!ok}),stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b),p=I.plan.data,old=I.old_plan.data,delta=I.delta.data;
for(const k of Object.keys(I).filter(k=>k!=="diagnostics"))ck("whole "+k,eq(H.pin(I[k].body),I[k].pin));
function apply(body,edits,inverse){for(const e of inverse?[...edits].reverse():edits){const before=inverse?e.after:e.before,after=inverse?e.before:e.after;if(body.split(before).length-1!==e.count)return null;body=body.split(before).join(after);}return body;}
for(const k of ["script","workflow"]){ck("whole "+k+" forward",apply(I["old_"+k].body,delta[k],false)===I[k].body);ck("whole "+k+" inverse",apply(I[k].body,delta[k],true)===I["old_"+k].body);}
const constants=["PLAN_PIN","FIXED","KNOWN_NATIVE_CODE","NATIVE_PROFILE","ORIGINAL_PREFLIGHTS"];
for(const e of delta.script.filter(e=>!constants.some(k=>e.before.startsWith(k+"="))))ck("narrow delta "+e.before.slice(0,55),e.before.replaceAll("root972-fixed-five2-evidence-publish1","root972-fixed-five3-evidence-publish1").replaceAll("fixed_five_native_queue2_v1","fixed_five_native_queue3_v1").replaceAll("fixed_five2_v1","fixed_five3_v1").replaceAll("[14,8,16]","[14,8,18]").replaceAll("Original queue2","Original queue3").replaceAll("Original85","Original88").replace(/\b85\b/g,"88").replace(/\b185\b/g,"191")===e.after);
for(const k of ["schema","permissions","write_policy","limits","io_policy","partial_outcome_policy","terminal_projection","expected_aggregate_status","expected_native_processes","expected_provider_executions"])ck("original guard "+k,eq(p[k],old[k]));
ck("actual run/archive",p.original_artifact.run===53039924746&&p.original_artifact.job===164236622218&&p.original_artifact.artifact===18360551858&&p.original_artifact.archive_bytes===18122872&&p.original_artifact.expected_file_count===776&&p.original_artifact.archive_sha256==="d6773da30a72cf25d95cc378b2a12320b7aa028c28327f164bc1eebf375f787b");
for(let i=0;i<5;i++){const t=p.fixed_sources[i],s=I.selection.data.targets[i],e=p.source_expectations[i];
for(const k of ["source","module","full","imported","events","queue_dependencies","files","spec"])ck("literal target "+i+" "+k,eq(t[k],s[k]));
const marker=I.diagnostics.find(d=>d.path.endsWith("/local_first_entry_consumption/"+t.source.git_blob+".json")),completion=I.diagnostics.find(d=>d.path.endsWith("/"+t.source.git_blob+"/COMPLETION.json")),report=I.diagnostics.find(d=>d.path.endsWith("/"+t.source.git_blob+"/LEAN_VERIFICATION.json")),m=JSON.parse(marker.body),c=JSON.parse(completion.body);
ck("whole marker "+i,marker.complete&&eq(H.pin(marker.body),marker.original)&&eq(e.expected_consumption,marker.original));
ck("whole completion "+i,completion.complete&&eq(H.pin(completion.body),completion.original)&&eq(e.expected_completion,completion.original));
ck("full report pin "+i,eq(e.expected_report,c.result)&&eq(e.expected_report,report.original)&&!report.complete&&report.pin.bytes===8192);
ck("exact READY "+i,eq(e.expected_ready,m.ready)&&eq(m.ready,m.fixed_queue_ready));
ck("original outcome "+i,e.recorded_state===(c.accepted?"ACCEPTED_FOUR_GATES":"FAILED_CONSUMED")&&c.actual_stages===(c.accepted?4:1)&&m.automatic_reentry_allowed===false);
ck("original controls "+i,eq(m.adapter,p.native_controls.adapter.pin)&&eq(m.config,p.native_controls.config.pin)&&eq(m.fresh_authority,p.native_controls.guard.pin));
ck("object requires full qualification "+i,e.expected_object===null);}
ck("four original accepts",eq(p.expected_qualified_sources,I.original_outcome.data.completion.accepted)&&p.source_expectations[2].recorded_state==="FAILED_CONSUMED"&&p.expected_qualified_sources.length===4);
ck("exact native controls",Object.entries(p.native_controls).every(([k,v])=>eq(v.pin,I.hosted.data.fresh[k])));
ck("exact original reviews",eq(p.native_final_review,I.envelope_peer.pin)&&eq(p.native_adapter_review,I.adapter_peer.pin)&&eq(p.native_activation,I.activation.pin)&&eq(p.native_hosted_plan,I.hosted.pin));
ck("actual context",p.original_context.initial_providers===88&&p.original_context.initial_context_files===191&&p.original_context.runtime_files===1497&&I.selection.data.initial_provider_count===88);
ck("actual50 preflights",eq(p.original_preflights.map(x=>x.count),[14,8,18,10])&&eq(I.hosted.data.preflight.counts,[14,8,18]));
ck("all51 observed roles",Object.keys(p.observed_member_pins).length===51&&Object.values(p.observed_member_pins).every(v=>I.diagnostics.some(d=>eq(d.original,v))));
ck("no proof execution",["compiler_calls","provider_calls","target_calls","test_calls","job_log_requests"].every(k=>p.io_policy[k]===0));
ck("single original acquisition",p.io_policy.original_artifact_download_requests===1&&p.io_policy.wrapper_artifact_download_requests===0&&p.io_policy.automatic_retry===false);
ck("successful exact donor",p.donor.actual_publication_run===53035308135&&eq(p.donor.script,I.old_script.pin)&&eq(p.donor.plan,I.old_plan.pin)&&I.donor_review.data.failed===0);
return{schema:"P196_QUEUE3_ORIGINAL_PUBLISHER_AUTHOR_RESULT_V1",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,native_calls:0,archive_requests:0,job_log_requests:0,provider_replays:0};};