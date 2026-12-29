function build228Controls(base, setup, H) {
 const pin=H.fingerprint, runner_operations=[], workflow_operations=[];
 const identity=pin(setup.files["ACCEPTED_OBJECT_IDENTITIES_51.json"]);
 let runner=base["HOSTED_RUNNER.py"],workflow=base["HOSTED_WORKFLOW.yml.txt"];
 function replace(kind,label,before,after,count) {
  const raw=kind==="runner"?runner:workflow;
  if(raw.split(before).length-1!==count)throw Error("Unexpected preimage: "+label);
  const next=raw.split(before).join(after);
  (kind==="runner"?runner_operations:workflow_operations).push({label,before,after,count});
  if(kind==="runner")runner=next;else workflow=next;
 }
 replace("runner","sole228_docstring",runner.split("\n")[1],'"""Sole generic228 survivor successor using33 original providers plus Root-admitted208 and221; no provider replay, repository build, ref write, or credential use."""',1);
 replace("runner","scope_paths_and_schema","triple-nine-finite-run-core","small-low110-survivor-successor-core",2);
 replace("runner","packet228","hosted223","hosted228",1);
 replace("runner","recorded51_whole_pin",runner.match(/^PHYSICAL_CUSTODY = .*[\r\n]+PHYSICAL_CUSTODY_GIT = .*$/m)[0],'PHYSICAL_CUSTODY = ('+identity.bytes+', "'+identity.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+identity.git_blob_sha1+'"',1);
 replace("runner","selected35_exact_order",runner.slice(runner.indexOf("SELECTED_PROVIDERS = "),runner.indexOf("TARGETS = ")),"SELECTED_PROVIDERS = "+JSON.stringify(setup.selected)+"\n",1);
 const targetRaw=JSON.stringify([setup.target],null,2);
 replace("runner","sole228_source_and_literal",runner.slice(runner.indexOf("TARGETS = "),runner.indexOf("STANDARD_PINS = ")),"TARGETS = "+targetRaw+"\n",1);
 for(const [label,before,after] of [
  ["recorded51_guard",'len(recorded) == 50 and len({row["module"] for row in recorded}) == 50','len(recorded) == 51 and len({row["module"] for row in recorded}) == 51'],
  ["selected35_guard","len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34","len(SELECTED_PROVIDERS) == 35 and len(set(SELECTED_PROVIDERS)) == 35"],
  ["carriers35_guard",'len(carriers) == 34 and len({row["module"] for row in carriers}) == 34','len(carriers) == 35 and len({row["module"] for row in carriers}) == 35'],
  ["restored35_guard","len(self.provider_paths) == 34","len(self.provider_paths) == 35"],
  ["finalized35_guard",'len(self.report["restored_accepted_objects"]) == 34','len(self.report["restored_accepted_objects"]) == 35'],
  ["authority35_guard",'"accepted_modules": 34','"accepted_modules": 35']
 ])replace("runner",label,before,after,1);
 replace("runner","current_scope_status","TRIPLE_NINE_FINITE_RUN_CORE","SMALL_LOW110_SURVIVOR_SUCCESSOR_CORE",2);
 replace("runner","identity_filename51","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_51.json",1);
 replace("runner","historical_custody_label","Pinned historical49 identities plus208 custody","Pinned historical50 identities plus221 custody",1);
 replace("runner","exact_current_actor797",'task["owner"] == "bowen" and task["agentNumber"] == 516 and','task["owner"] == "bowen" and task["agentNumber"] == 797 and',1);
 const runner_pin=pin(runner),oldRunner=pin(base["HOSTED_RUNNER.py"]),oldIdentity=pin(base["ACCEPTED_OBJECT_IDENTITIES_50.json"]);
 replace("workflow","current_name",workflow.split("\n")[0],"name: P196 sole small low110 survivor successor with admitted parent reuse",1);
 replace("workflow","current_scope_paths","triple-nine-finite-run-core","small-low110-survivor-successor-core",7);
 replace("workflow","packet228","hosted223","hosted228",2);
 replace("workflow","current_step_label","the sole triple-nine finite-run core","the sole small low110 survivor successor core",1);
 replace("workflow","current_runner_sha",oldRunner.sha256,runner_pin.sha256,2);
 replace("workflow","current_identity_filename","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_51.json",2);
 replace("workflow","current_identity_pin",'len(custody)=='+oldIdentity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldIdentity.sha256+'"','len(custody)=='+identity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+identity.sha256+'"',1);
 function apply(raw,operations,inverse) {
  for(const op of inverse?[...operations].reverse():operations) {
   const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   if(raw.split(before).length-1!==op.count)throw Error("Whole inverse preimage: "+op.label);
   raw=raw.split(before).join(after);
  }return raw;
 }
 if(apply(runner,runner_operations,true)!==base["HOSTED_RUNNER.py"])throw Error("Runner inverse");
 if(apply(workflow,workflow_operations,true)!==base["HOSTED_WORKFLOW.yml.txt"])throw Error("Workflow inverse");
 if(/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,"")))throw Error("Invalid Python target token");
 return {runner,workflow,runner_operations,workflow_operations,runner_pin,workflow_pin:pin(workflow)};
}
