function buildSole221Controls(baselineFiles,target,identityRaw,closure,hash){
 const old=baselineFiles["HOSTED_RUNNER.py"],workflowOld=baselineFiles["HOSTED_WORKFLOW.yml.txt"];
 const identity=hash.fingerprint(identityRaw);
 const targetRaw=JSON.stringify([target],null,2);
 if (/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,""))) throw Error("Non-Python token in TARGETS");
 const ops=[
  {label:"docstring_scope",before:'"""Sole generic217 core using46 original providers plus Root-admitted207; no provider replay, repository build, ref write, or credential use."""',after:'"""Sole generic221 core using33 original providers plus Root-admitted208; no provider replay, repository build, ref write, or credential use."""',count:1},
  {label:"dedicated_packet_and_result_schema",before:"fifteen-fifteen-small-return-core",after:"fifteen-six-reduction-core",count:2},
  {label:"dedicated_packet_version221",before:"hosted217",after:"hosted221",count:1},
  {label:"historical_identity50_pin",before:'PHYSICAL_CUSTODY = (47953, "2b0f96d9ce8b356c6a253eefef5d79dfbf49d7703a1f0572a1e4a777eeff0b65")\nPHYSICAL_CUSTODY_GIT = "53ea0733217b4f14eb1891692942cdbbd6f160c0"',after:'PHYSICAL_CUSTODY = ('+identity.bytes+', "'+identity.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+identity.git_blob_sha1+'"',count:1},
  {label:"exact_selected34_import_closure",before:old.slice(old.indexOf("SELECTED_PROVIDERS = "),old.indexOf("TARGETS = ")),after:"SELECTED_PROVIDERS = "+JSON.stringify(closure.topological_order,null,2)+"\n",count:1},
  {label:"sole221_target_and_complete_query_inventory",before:old.slice(old.indexOf("TARGETS = "),old.indexOf("STANDARD_PINS = ")),after:"TARGETS = "+targetRaw+"\n",count:1},
  {label:"recorded_identity_count50",before:'require(len(recorded) == 49 and len({row["module"] for row in recorded}) == 49,',after:'require(len(recorded) == 50 and len({row["module"] for row in recorded}) == 50,',count:1},
  {label:"selected_count34",before:'require(len(SELECTED_PROVIDERS) == 47 and len(set(SELECTED_PROVIDERS)) == 47 and',after:'require(len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34 and',count:1},
  {label:"carrier_count34",before:'require(len(carriers) == 47 and len({row["module"] for row in carriers}) == 47 and',after:'require(len(carriers) == 34 and len({row["module"] for row in carriers}) == 34 and',count:1},
  {label:"restored_count34",before:'require(len(self.provider_paths) == 47, "Selected accepted providers did not all restore")',after:'require(len(self.provider_paths) == 34, "Selected accepted providers did not all restore")',count:1},
  {label:"finalized_count34",before:'len(self.report["restored_accepted_objects"]) == 47)',after:'len(self.report["restored_accepted_objects"]) == 34)',count:1},
  {label:"authority_count34",before:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 47,',after:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 34,',count:1},
  {label:"sole221_result_and_authority_labels",before:"FIFTEEN_FIFTEEN_SMALL_RETURN_CORE",after:"FIFTEEN_SIX_REDUCTION_CORE",count:2},
  {label:"current_identity_file50",before:"ACCEPTED_OBJECT_IDENTITIES_49.json",after:"ACCEPTED_OBJECT_IDENTITIES_50.json",count:1},
  {label:"identity_custody_diagnostic_label",before:"Pinned original identities plus207 custody",after:"Pinned historical49 identities plus208 custody",count:1}
 ];
 function apply(s,operations,reverse=false){for(const x of reverse?[...operations].reverse():operations){const a=reverse?x.after:x.before,b=reverse?x.before:x.after;const actual=s.split(a).length-1;if(actual!==x.count)throw Error("Exact-span count "+x.label+": "+actual+" vs "+x.count);s=s.split(a).join(b);}return s;}
 const runner=apply(old,ops);
 if(apply(runner,ops,true)!==old)throw Error("Runner whole inverse mismatch");
 const rp=hash.fingerprint(runner);
 const wops=[
  {label:"workflow_user_label",before:"name: P196 sole fifteen-fifteen small-return core with admitted parent reuse",after:"name: P196 sole fifteen-six reduction core with admitted parent reuse",count:1},
  {label:"dedicated_workflow_scope_paths",before:"fifteen-fifteen-small-return-core",after:"fifteen-six-reduction-core",count:7},
  {label:"dedicated_workflow_packet_version221",before:"hosted217",after:"hosted221",count:2},
  {label:"workflow_step_label",before:"Verify the exact activated runner and the sole fifteen-fifteen core",after:"Verify the exact activated runner and the sole fifteen-six core",count:1},
  {label:"new_runner_sha_two_checks",before:"5029212f70585e76dcccb4c90e634007ff17bd39722ee2eebb6a6e57f760ae4b",after:rp.sha256,count:2},
  {label:"current_identity_file50",before:"ACCEPTED_OBJECT_IDENTITIES_49.json",after:"ACCEPTED_OBJECT_IDENTITIES_50.json",count:2},
  {label:"identity50_whole_bytes_and_sha",before:'assert len(custody)==47953 and hashlib.sha256(custody).hexdigest()=="2b0f96d9ce8b356c6a253eefef5d79dfbf49d7703a1f0572a1e4a777eeff0b65"',after:'assert len(custody)=='+identity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+identity.sha256+'"',count:1}
 ];
 const workflow=apply(workflowOld,wops);
 if(apply(workflow,wops,true)!==workflowOld)throw Error("Workflow whole inverse mismatch");
 return {runner,workflow,runner_ops:ops,workflow_ops:wops,runner_pin:rp,workflow_pin:hash.fingerprint(workflow),identity_pin:identity};
}