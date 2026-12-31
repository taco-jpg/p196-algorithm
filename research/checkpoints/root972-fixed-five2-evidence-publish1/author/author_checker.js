return (function(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
 const ok=(name,value,detail=null)=>checks.push({name,passed:!!value,...(!value&&detail!==null?{detail}: {})});
 const pinOK=(x)=>x&&typeof x.body==="string"&&eq(H.pin(x.body),x.pin);
 const parsed=(x)=>JSON.parse(x.body);
 const B=I.base,O=I.selected,P=parsed(O.plan),S=parsed(B.scaffold.plan),M=parsed(B.outcome_map),
       NP=parsed(B.native_plan),NA=parsed(B.native_activation),NR=parsed(B.native_final_review),AR=parsed(B.native_adapter_review),
       NS=parsed(I.native_controls.selection),NC=parsed(I.native_controls.config),NG=parsed(I.native_controls.guard),
       PP=parsed(I.native_controls.provider_plan),D=parsed(I.delta),F=P.fixed_sources;
 function wrappers(v,path="input"){if(v&&typeof v==="object"){if(typeof v.body==="string"&&v.pin){ok(path+" whole text identity",pinOK(v));return;}for(const [k,x]of Object.entries(v))if(k!=="hash_utility")wrappers(x,path+"."+k);}}
 wrappers(I);
 ok("Author native/archive/Python/source actions remain zero",Object.values(I.author_scope).every(v=>v===0||v===false));
 const reb=new Function(I.builder.body)()(B,H);
 for(const k of ["controller","plan","workflow","stage","activation"])ok("Reproducible builder exact "+k,reb[k].body===O[k].body&&eq(reb[k].pin,O[k].pin));
 function applyEdits(body,edits,reverse=false){const es=reverse?[...edits].reverse():edits;for(const e of es){const a=reverse?e.after:e.before,b=reverse?e.before:e.after;if(body.slice(e.at,e.at+a.length)!==a)throw Error("Exact edit "+e.label);body=body.slice(0,e.at)+b+body.slice(e.at+a.length);}return body;}
 ok("Controller only three constant bindings",D.controller_edits.length===3&&eq(D.controller_edits.map(x=>x.label),["PLAN_PIN","KNOWN_NATIVE_CODE","NATIVE_PROFILE"]));
 ok("Controller exact forward",applyEdits(B.scaffold.controller.body,D.controller_edits)===O.controller.body);
 ok("Controller exact inverse",applyEdits(O.controller.body,D.controller_edits,true)===B.scaffold.controller.body);
 ok("Workflow only two digest bindings",D.workflow_edits.length===2);
 ok("Workflow exact forward",applyEdits(B.scaffold.workflow.body,D.workflow_edits)===O.workflow.body);
 ok("Workflow exact inverse",applyEdits(O.workflow.body,D.workflow_edits,true)===B.scaffold.workflow.body);
 function applyJSON(obj,edits,reverse=false){const x=JSON.parse(JSON.stringify(obj));for(const e of reverse?[...edits].reverse():edits){let q=x;for(const k of e.path.slice(0,-1))q=q[k];const k=e.path[e.path.length-1],missing=reverse?e.after_missing:e.before_missing,v=reverse?e.after:e.before;if(missing){if(k in q)throw Error("Expected absent "+e.path.join("."));}else if(!eq(q[k],v))throw Error("JSON exact before "+e.path.join("."));const remove=reverse?e.before_missing:e.after_missing;if(remove)delete q[k];else q[k]=JSON.parse(JSON.stringify(reverse?e.before:e.after));}return x;}
 for(const k of ["plan","activation","stage"]){const es=D[k+"_edits"];ok(k+" whole JSON forward",JSON.stringify(applyJSON(parsed(B.scaffold[k]),es),null,2)+"\n"===O[k].body);ok(k+" whole JSON inverse",JSON.stringify(applyJSON(parsed(O[k]),es,true),null,2)+"\n"===B.scaffold[k].body);}
 const fns=s=>{const a=[...s.matchAll(/^(?:def|class) (\w+)[^\n]*/gm)].map(m=>({name:m[1],at:m.index}));return a.map((x,j)=>({name:x.name,body:s.slice(x.at,j+1<a.length?a[j+1].at:s.length)}));};
 const old=fns(B.scaffold.controller.body),now=fns(O.controller.body),donor=fns(I.donor.script.body);
 ok("All29 operational blocks remain literal",old.length===29&&now.length===29&&D.literal_operational_blocks.length===29);
 for(let j=0;j<now.length;j++)ok("Literal operational block "+now[j].name,old[j].name===now[j].name&&old[j].body===now[j].body&&eq(H.pin(now[j].body),D.literal_operational_blocks[j].pin));
 for(const name of ["request","api","file_at","read_blob","download","save_local","member_pin","validate_members","publish_one","main"]){const a=now.find(x=>x.name===name),b=donor.find(x=>x.name===name);ok("Successful donor literal transport/publication "+name,a&&b&&a.body===b.body);}
 const constant=name=>{const line=O.controller.body.split("\n").find(x=>x.startsWith(name+"=json.loads("));return JSON.parse(JSON.parse(line.slice((name+"=json.loads(").length,-1)));};
 ok("Controller exact selected PLAN_PIN",eq(constant("PLAN_PIN"),O.plan.pin));
 ok("Controller exact nine immutable native controls",eq(constant("KNOWN_NATIVE_CODE"),Object.fromEntries(Object.entries(P.native_controls).map(([k,x])=>[k,x.pin]))));
 ok("Controller exact observed native profile",eq(constant("NATIVE_PROFILE"),P.native_evidence_profile));
 for(const key of D.unchanged_contracts)ok("Literal scaffold contract "+key,eq(P[key],S[key]));
 ok("Plan remains disabled",P.execution_authorized===false&&P.status==="DISABLED_BOUND_ACTUAL_QUEUE2_PARTIAL_AWAITING_DISTINCT_REVIEW");
 ok("No unbound original controls",Object.values(P.native_controls).length===9&&Object.values(P.native_controls).every(x=>x.pin&&x.pin.bytes>0));
 for(const k of ["native_hosted_plan","native_activation","native_final_review","native_adapter_review"])ok("Original evidence pin bound "+k,P[k]&&P[k].git_blob?.length===40&&P[k].bytes>0);
 ok("Original exact run/head/job/artifact",eq([P.original_artifact.run,P.original_artifact.job,P.original_artifact.head,P.original_artifact.artifact],[M.run,M.job,M.head,M.artifact.id]));
 ok("Original archive bytes/SHA bound",P.original_artifact.archive_bytes===13860203&&P.original_artifact.archive_sha256===M.artifact.digest.slice(7));
 ok("Original failed job preserves partial successes",P.original_artifact.conclusion==="failure"&&P.expected_aggregate_status==="PARTIAL_OR_FAILED_QUEUE_PRESERVED");
 ok("Original upload count anchored, not new archive scan",P.original_artifact.expected_file_count===648&&B.saved_decoded_log.body.includes("With the provided path, there will be 648 files uploaded"));
 const run=parsed(B.native_run),jobs=parsed(B.native_jobs),artifacts=parsed(B.native_artifacts);
 ok("Original run metadata exact",run.id===M.run&&run.head_sha===M.head&&run.status==="completed"&&run.run_attempt===1&&run.conclusion==="failure");
 ok("Original job metadata exact",jobs.total_count===1&&jobs.jobs[0].id===M.job&&jobs.jobs[0].run_id===M.run&&jobs.jobs[0].head_sha===M.head&&jobs.jobs[0].conclusion==="failure");
 ok("Original artifact metadata exact",artifacts.total_count===1&&eq(artifacts.artifacts[0],M.artifact)&&M.artifact.workflow_run.head_sha===M.head&&!M.artifact.expired);
 ok("Published original log only; no endpoint re-fetch",M.original_job_log_requests===1&&M.archive_requests_by_root===0&&P.original_metadata.original_job_log_requests_by_root===1);
 ok("Exact corrected native workflow and route",P.native_evidence_profile.workflow===run.path&&P.native_evidence_profile.packet==="research/checkpoints/root972-fixed-five-queue2-preflight-repair"&&P.native_evidence_profile.output_prefix==="p196-root972-fixed-five-queue2-preflight-repair-");
 const W=O.workflow.body;
 ok("Explicit narrow GitHub permissions retained",W.includes("permissions:\n  contents: write\n  actions: read\n"));
 ok("No native/test subprocess runner in publisher",!/\b(subprocess|execv|Popen|os\.system)\b/.test(O.controller.body));
 ok("One hardcoded Git blob POST endpoint",O.controller.body.includes('POST_URL="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"')&&(O.controller.body.match(/method="POST"/g)||[]).length===1);
 ok("Original archive-only download unchanged",P.io_policy.original_artifact_download_requests===1&&P.io_policy.wrapper_artifact_download_requests===0&&P.io_policy.job_log_requests===0);
 ok("Original limits unchanged",eq(P.limits,S.limits)&&P.limits.archive_entries===1024&&P.limits.archive_total_raw_bytes===134217728&&P.limits.member_raw_bytes===16777216&&P.limits.total_selected_original_bytes===33554432&&P.limits.publication_manifest_bytes===1048576);
 ok("Manifest last and99 bounded attempts",P.write_policy.maximum_post_attempts_including_manifest===99&&P.write_policy.manifest_last&&P.write_policy.whole_git_blob_readback_after_each_post&&P.write_policy.automatic_retry===false);
 ok("Publisher does not modify other Git data",P.write_policy.other_git_writes===0&&P.io_policy.other_git_writes===0);
 ok("Activation template remains unbound to any stage",parsed(O.activation).expected_parent===null&&parsed(O.activation).independent_peer===null&&parsed(O.activation).status.startsWith("DISABLED"));
 const stage=parsed(O.stage),activation=parsed(O.activation);
 ok("Stage sole delta points to own packet",stage.activation_rule.sole_child_delta.length===1&&stage.activation_rule.sole_child_delta[0].path===stage.packet_path+"/ACTIVATE.json"&&stage.activation_rule.sole_child_delta[0].status==="added");
 ok("Stage contains exactthree control leaves",stage.stage_files.length===3&&eq(stage.stage_files.map(x=>x.pin),[O.controller.pin,O.plan.pin,O.workflow.pin]));
 ok("Activation binds exact disabledtuple",eq([activation.script,activation.plan,activation.workflow,activation.original_artifact],[O.controller.pin,O.plan.pin,O.workflow.pin,P.original_artifact]));
 ok("Original native activation binds controller/plan/workflow",eq([NA.controller,NA.plan,NA.workflow],[I.native_controller.pin,B.native_plan.pin,I.native_workflow.pin])&&NA.stage_commit===M.stage);
 ok("Original native sourceorder literal",eq(NA.source_order,F.map(x=>x.source.git_blob))&&eq(NP.sources,NA.source_order));
 ok("Original review exact source scopes",NR.status==="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW"&&NR.failed===0&&AR.status==="PASS_FIXED_FIVE_QUEUE_ADAPTER_SELECTION_REVIEW"&&AR.failed===0);
 ok("Original review DAG is acyclic and exact",eq(NA.independent_control_review,B.native_final_review.pin)&&eq(NP.fresh.independent_adapter_peer,B.native_adapter_review.pin)&&eq(NR.adapter_peer,B.native_adapter_review.pin));
 ok("Original hosted review controls exact",eq([NR.controller,NR.plan,NR.workflow],[I.native_controller.pin,B.native_plan.pin,I.native_workflow.pin]));
 for(const k of Object.keys(P.native_controls)){
   const want=P.native_controls[k].pin;
   ok("Original native control whole/"+k,eq(I.native_controls[k].pin,want));
   ok("Original native plan/"+k,eq(NP.fresh[k],want));
   ok("Original distinct review/"+k,eq(NR[k],want)&&eq(AR[k],want));
 }
 ok("Four original test-program pins bound by actual review",eq([NR.tests,NR.original_tests,NR.donor_tests,NR.transport_tests],[NP.preflight.queue_pin,NP.preflight.original_pin,NP.preflight.donor_pin,NP.preflight.transport_pin]));
 ok("Original repaired transport10 identity",NP.preflight.transport_pin.git_blob==="f0660e1f0cb20d9746094e3f39b30460cdebb808");
 ok("Original selected85providers185context",NP.fresh.initial_provider_count===85&&NP.fresh.initial_context_files===185&&PP.provider_count===85&&Object.keys(PP.providers).length===85&&PP.pending_provider_count===0);
 ok("Original selection/config authority",NC.execution_authorized===true&&NS.execution_authorized===true&&NG.execution_authorized===true&&NC.status==="ROOT_FROZEN_FIXED_FIVE_QUEUE"&&NS.status==="ROOT_FROZEN_FIXED_FIVE_QUEUE");
 ok("Original control references consistent",eq([NC.adapter_pin,NC.fresh_authority.pin,NC.selection.pin,NC.provider_plan.pin],[P.native_controls.adapter.pin,P.native_controls.guard.pin,P.native_controls.selection.pin,P.native_controls.provider_plan.pin]));
 ok("Original input map224 rows unchanged",parsed(I.native_controls.input_map).files?.length===224||parsed(I.native_controls.input_map).rows?.length===224);
 ok("Original fixed five contracts unmodified",eq(P.fixed_sources,S.fixed_sources)&&P.fixed_sources.length===5);
 for(let i=0;i<F.length;i++){
   const f=F[i],sel=NS.targets[i],expect=P.source_expectations[i],observed=M.per_source[i];
   for(const k of ["source","module","events","queue_dependencies","spec","files"])ok("Selected original target"+i+"/"+k,eq(f[k],sel[k]));
   ok("Fixed target outcome source"+i,expect.source===f.source.git_blob&&expect.module===f.module&&observed.source===expect.source&&observed.module===expect.module);
   ok("Original full report pin"+i,eq(expect.expected_report,observed.result));
   ok("Original marker pin"+i,eq(expect.expected_consumption,observed.source_consumption));
   ok("Original accepted/failure state"+i,expect.recorded_state===(i===2?"FAILED_CONSUMED":"ACCEPTED_FOUR_GATES")&&observed.accepted===(i!==2));
   ok("No guessed object pin"+i,expect.expected_object===null);
 }
 const diagnostics=B.complete_diagnostics,drows=M.diagnostics;
 const diagAt=suffix=>{const rows=drows.filter(x=>x.path.endsWith(suffix));if(rows.length!==1)throw Error("Diagnostic "+suffix);return rows[0];};
 const readDiag=suffix=>{const d=diagAt(suffix),r=diagnostics.find(r=>r.pin.git_blob===d.original_member.git_blob);if(!d.complete||!r)throw Error("Complete "+suffix);return{raw:r.body,value:JSON.parse(r.body),pin:r.pin};};
 const agg=readDiag("/evidence/QUEUE_COMPLETION.json"),prepare=readDiag("/queue_copy_prepare/STDOUT.txt");
 ok("Whole aggregate completion exactlymatchesmap",eq(agg.value,M.completion));
 ok("Whole aggregate pins bound",eq(P.aggregate_expectations.queue_result,agg.value.result)&&eq(P.aggregate_expectations.queue_completion,agg.pin));
 ok("Four original acceptedsources; failedmiddle retained",eq(P.expected_qualified_sources,F.filter((x,i)=>i!==2).map(x=>x.source.git_blob))&&eq(P.expected_qualified_sources,agg.value.accepted));
 ok("Seventeen original stages, zero provider calls",P.expected_native_processes===17&&P.expected_provider_executions===0&&agg.value.native_processes===17&&agg.value.provider_builds===0&&agg.value.provider_replays===0);
 ok("Original final sharedintegrity empty",eq(agg.value.final_shared_integrity_errors,[])&&agg.value.automatic_retry===false);
 ok("Whole preparation pins exact",prepare.value.context_files===185&&prepare.value.provider_count===85&&prepare.value.native_actions===0&&eq(prepare.value.ready,P.aggregate_expectations.queue_ready));
 let processTotal=0;
 for(let i=0;i<F.length;i++){
  const f=F[i],s=f.source.git_blob,e=P.source_expectations[i],marker=readDiag("/"+s+".json"),done=readDiag("/"+s+"/COMPLETION.json");
  ok("Original complete marker"+i,marker.value.source===s&&marker.value.module===f.module&&marker.value.automatic_reentry_allowed===false&&eq(marker.pin,e.expected_consumption));
  ok("Original marker controltuple"+i,eq([marker.value.adapter,marker.value.config,marker.value.fresh_authority],[P.native_controls.adapter.pin,P.native_controls.config.pin,P.native_controls.guard.pin]));
  ok("Original marker SAMEqueueclock"+i,marker.value.context===NC.context&&eq(marker.value.queue_started,P.aggregate_expectations.queue_started));
  ok("Exact original perleafREADY"+i,eq(marker.value.ready,e.expected_ready)&&eq(marker.value.ready,marker.value.fixed_queue_ready));
  ok("Exact original completion"+i,eq(done.pin,e.expected_completion)&&eq(done.value.result,e.expected_report)&&eq(done.value.source_consumption,e.expected_consumption));
  ok("Original completion equalsmap detail"+i,eq(done.value,M.per_source[i]));
  ok("Original source processscope"+i,done.value.provider_executions===0&&done.value.actual_stages===done.value.started_stages&&done.value.actual_stages===(i===2?1:4));
  if(i!==2)ok("Original fourpass and no skippedgates"+i,done.value.accepted===true&&done.value.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(done.value.not_run_stages,[]));
  else ok("Original compilefailure and three NOT_RUN",done.value.accepted===false&&done.value.status==="FAILED_OR_INCOMPLETE_PRESERVED"&&eq(done.value.not_run_stages,["default_replay","imported_axiom_audit","full_literal_audit"]));
  const logs=drows.filter(x=>x.path.includes("/"+s+"/logs/"));ok("Original exactstage logcount"+i,logs.length===(i===2?1:4)&&logs.every(x=>x.complete));
  for(const r of logs){const raw=diagnostics.find(x=>x.pin.git_blob===r.original_member.git_blob)?.body;ok("Complete original stage identity "+i+"/"+r.path.split("/").at(-1),typeof raw==="string"&&eq(H.pin(raw),r.original_member));if(i!==2)ok("Original accepted log no error/sorry "+i+"/"+r.path.split("/").at(-1),!/\bsorryAx\b|(^|\n).*error:/.test(raw));}
  processTotal+=done.value.actual_stages;
 }
 ok("Independent completion sum17",processTotal===17);
 const failLog=diagnostics.find(x=>x.pin.git_blob===P.original_current_failure.compile_log.git_blob).body;
 ok("Original precise failure remains evidence",failLog.includes("167:62: error: application type mismatch")&&failLog.includes("∈ []")&&failLog.includes("sorryAx"));
 for(const p of P.original_preflights){const r=readDiag("/"+p.directory+"/PROCESS_RESULT.json"),t=diagnostics.find(x=>x.paths.some(y=>y.endsWith("/"+p.directory+"/STDERR.txt")));
   ok("Original pure transcript count"+p.count,new RegExp("Ran "+p.count+" tests in ").test(t.body)&&t.body.trimEnd().endsWith("OK"));
   ok("Original pure process PASS"+p.count,r.value.exit_code===0&&r.value.processes_started===1&&r.value.reaped===true&&r.value.timed_out===false&&r.value.interrupted_or_failed===false);
 }
 const observation=readDiag("/QUEUE_OBSERVATION.json"),entry=readDiag("/fixed_queue_entry/PROCESS_RESULT.json");
 ok("Original envelope observed exact aggregates",eq(observation.value.result,P.aggregate_expectations.queue_result)&&eq(observation.value.completion,P.aggregate_expectations.queue_completion)&&eq(observation.value.process,entry.value));
 const ef=readDiag("/ENVELOPE_FAILURE.json");
 ok("All five originallyconsumed",Object.keys(ef.value.source_consumption_exists).length===5&&Object.values(ef.value.source_consumption_exists).every(x=>x===true));
 ok("Aggregate remains partial on publication success",P.expected_aggregate_status==="PARTIAL_OR_FAILED_QUEUE_PRESERVED"&&ef.value.owned_validation_message==="Fixed queue did not complete all five; original per-source outcomes preserved");
 ok("Exactly98 fixed selectorroles",reb.roles.length===98&&new Set(reb.roles.map(x=>x.role)).size===98);
 const outside=[];
 for(const r of drows){const found=reb.roles.filter(x=>r.path.endsWith("/"+x.suffix)||r.path===x.suffix);
  ok("Original diagnostic unambiguous "+r.path.split("/").slice(-2).join("/"),found.length<=1);
  if(found.length)ok("Known complete rawpin in selected allowlist "+found[0].role,eq(P.observed_member_pins[found[0].role],r.original_member));
  else outside.push(r);
  if(!r.complete)ok("Partial diagnostic never promoted to full bytes "+r.path.split("/").slice(-2).join("/"),r.diagnostic_payload.bytes===8192&&r.original_member.bytes>8192&&r.diagnostic_payload.git_blob!==r.original_member.git_blob);
 }
 ok("Fiftyone exact diagnostic originalpins",Object.keys(P.observed_member_pins).length===51);
 ok("Only four empty purestdout outside roles",outside.length===4&&outside.every(x=>x.original_member.bytes===0&&x.path.includes("/pure_")&&x.path.endsWith("/STDOUT.txt"))&&P.outside_allowlist_diagnostics_preserved_in_archive.length===4);
 ok("Every complete diagnostic fetched from immutable original text",drows.filter(x=>x.complete).every(r=>diagnostics.some(x=>eq(x.pin,r.original_member))));
 ok("Only whole report-derived objects eligible",O.controller.body.includes('object_identity={"bytes":objects[0]["bytes"],"sha256":objects[0]["sha256"]')&&O.controller.body.includes('raw("accepted_object")==raw("work_object")')&&O.controller.body.includes('if prefix+role in verified:verified[prefix+role]["publish"]=False'));
 ok("Prewrite gate still follows all verification",O.controller.body.indexOf('selected,copies,verified_archive,inventory,auxiliary,links=verified_original')<O.controller.body.indexOf('PREWRITE_AUTHORIZED=True')&&O.controller.body.indexOf('PREWRITE_AUTHORIZED=True')<O.controller.body.lastIndexOf('publish_one(index)'));
 const dm=parsed(I.donor.manifest);
 ok("Successful original donor authority retained",dm.publication_run===53024838554&&dm.original_run===53021313567&&eq(dm.script,I.donor.script.pin)&&eq(dm.plan,I.donor.plan.pin)&&eq(P.donor.actual_manifest,I.donor.manifest.pin));
 ok("Historical donor outcomes not substituted",!eq(dm.original_links.original_qualified_sources,P.expected_qualified_sources));
 const failed=checks.filter(x=>!x.passed);
 return{schema:"P196_FIXED_FIVE2_PARTIAL_PUBLISHER_STATIC_AUTHOR_CHECKS_V1",status:failed.length?"FAIL_STATIC_AUTHOR_CHECKS":"PASS_STATIC_AUTHOR_CHECKS_NO_PYTHON_OR_ARCHIVE_EXECUTION",passed:checks.length-failed.length,failed:failed.length,checks,qualification:"Pure JavaScript identity, exact-inverse and metadata/source checks only. Original tests/native logs are reused evidence; no Python tests, artifact acquisition, original job endpoint, native source or provider execution was repeated."};
});
