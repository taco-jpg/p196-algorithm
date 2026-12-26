function verifyFailureBinding(i,pin){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),r=JSON.parse(i.acceptance.content),err=i.errors.content,module="P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile",first="P196.Actual196NongrowthAdjacency.FourteenThirteenNineIncomingProfile";
 for(const key of ["errors","acceptance"]){const p=pin(i[key].content);for(const field of ["bytes","sha256","git_blob"])add("saved "+key+" exact "+field,p[field]===i[key][field]);add("saved "+key+" reported Git",i[key].api_git_blob===p.git_blob);add("saved "+key+" immutable origin",i[key].commit==="b725802bfcf245d75bee40c0d95508bb5c612a54");}
 add("actual parser schema retained",r.schema==="p196-root95-original-native-transcript-review-v1");
 add("actual partial status retained",r.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&r.partial_acceptance_verified===true&&r.full_cohort_native_acceptance===false);
 add("actual original run identity",r.identity.run_id===52002580912&&r.identity.job_id===160786071035&&r.identity.run_attempt===1&&r.identity.head==="5516874301f792bbc505349ecf2e1aed9a750829");
 add("actual saved parser result retained",r.checks_passed===199&&r.checks_failed===0&&r.blockers.length===0);
 add("single exact unused-binder diagnostic",err.trim().split("\n").length===1&&err.includes("OneSevenSixCarryPortIncomingProfile.lean:115:19: error: unused variable `hx`"));
 add("original line identifies retained private binder",i.old_source.content.split("\n")[113]==="private theorem one_seven_second_scalar"&&i.old_source.content.split("\n")[114].includes("(hx : x ≤ 18)"));
 add("repaired diagnosed binder only",i.new_source.content.split("\n")[114]===i.old_source.content.split("\n")[114].replace("(hx : x ≤ 18)","(_hx : x ≤ 18)"));
 add("Fourteen sole original accepted module",JSON.stringify(r.partition.accepted)===JSON.stringify([first])&&r.accepted_module_count===1&&r.accepted_endpoint_count===1);
 add("OneSeven sole original failed module",JSON.stringify(r.partition.failed)===JSON.stringify([module])&&r.partition.incomplete_unaccepted.length===0);
 add("four later targets unattempted",JSON.stringify(r.partition.unattempted)===JSON.stringify(["P196.Actual196NongrowthAdjacency.SixteenNineNineFivePredecessorProfile","P196.Actual196NongrowthAdjacency.TenSixFifteenIncomingProfile","P196.Actual196NongrowthAdjacency.FiveThreeSevenIncomingProfile","P196.Actual196NongrowthAdjacency.TwoElevenNineWrapObstruction"]));
 add("exact four original stage records",r.stages.length===4&&r.native_stage_count===4);
 const accepted=r.stages.filter(x=>x.module===first),failed=r.stages.find(x=>x.module===module);
 add("accepted Fourteen all three original stages",accepted.length===3&&JSON.stringify(accepted.map(x=>x.kind))===JSON.stringify(["compile","replay","audit"])&&accepted.every(x=>x.status==="PASS"&&x.returncode===0&&!x.timed_out&&!x.interrupted));
 add("OneSeven actual failed compile",failed?.name==="02-compile"&&failed.kind==="compile"&&failed.status==="FAILED"&&failed.returncode===1&&!failed.timed_out&&!failed.interrupted);
 add("original strict warning policy retained",failed.command.includes("-DwarningAsError=true")&&failed.command.includes("-DautoImplicit=false")&&failed.command.includes("-DElab.async=false"));
 add("failed exact old source hash",failed.source_hashes_before[module]===i.old_source.sha256&&failed.source_hashes_after[module]===i.old_source.sha256);
 add("failed object remains null",failed.object_hashes_before[module]===null&&failed.object_hashes_after[module]===null);
 add("failed axiom diagnostics never accepted",r.failed_stage_axiom_diagnostics.length===1&&r.failed_stage_axiom_diagnostics[0].stage==="02-compile"&&r.failed_stage_axiom_diagnostics[0].accepted===false);
 add("saved original terminal identity retained",r.terminal_log_bytes===50983&&r.terminal_log_sha256==="83613c5129cf8caf85b475b59b17b61dc1ebba301a6016dda3387abc0a0893b3");
 add("new repaired source differs from failed source",i.new_source.sha256!==i.old_source.sha256&&i.new_source.bytes===i.old_source.bytes+1);
 add("current paired source and audit origin",i.new_source.commit==="1b5edc0520ff46bbb78056f43a3601fc9b119048"&&i.new_audit.commit===i.new_source.commit);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,original_partition:r.partition,original_parser_checks_passed:r.checks_passed,original_parser_checks_failed:r.checks_failed,current_repair_native_acceptance:false,original_parser_reexecutions:0};
}
