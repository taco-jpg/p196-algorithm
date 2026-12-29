function amend226Identity(oldFiles,identityText,fingerprint,makeMetadataInverse) {
 const files={...oldFiles},j=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const historyNames=["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","AUTHOR_CONTROL_CHECKER.js","AUTHOR_CONTROL_OBSERVATIONS.json","AUTHOR_CONTROL_REPORT.json","AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_OBSERVATION_HISTORY.json","README.md"];
 for(const name of historyNames)files["history/agent516/"+name]=oldFiles[name];
 const before='task["agentNumber"] == 516',after='task["agentNumber"] == 797';
 if(oldFiles["HOSTED_RUNNER.py"].split(before).length-1!==1)throw new Error("Expected one exact original516 guard");
 const runner=oldFiles["HOSTED_RUNNER.py"].replace(before,after);
 const oldRunnerPin=fingerprint(oldFiles["HOSTED_RUNNER.py"]),newRunnerPin=fingerprint(runner);
 const beforeSha=oldRunnerPin.sha256,afterSha=newRunnerPin.sha256;
 if(oldFiles["HOSTED_WORKFLOW.yml.txt"].split(beforeSha).length-1!==2)throw new Error("Expected two exact workflow runner pins");
 const workflow=oldFiles["HOSTED_WORKFLOW.yml.txt"].split(beforeSha).join(afterSha);
 files["HOSTED_RUNNER.py"]=runner;files["HOSTED_WORKFLOW.yml.txt"]=workflow;
 const t=JSON.parse(oldFiles["ACTIVATION.TEMPLATE.json"]);
 t.approved_runner_sha256=newRunnerPin.sha256;t.approved_workflow_sha256=fingerprint(workflow).sha256;
 files["ACTIVATION.TEMPLATE.json"]=j(t);
 const input=JSON.parse(oldFiles["INPUT_BINDINGS.json"]);
 for(const key of ["runner","workflow","activation_template"])input.pins[key]=fingerprint(files[input.pin_paths[key]]);
 files["INPUT_BINDINGS.json"]=j(input);
 files["CURRENT_IDENTITY_CONTINUITY.json"]=identityText;
 const positions=(text,needle)=>{const a=[];let at=0;while((at=text.indexOf(needle,at))>=0){a.push(at);at+=needle.length;}return a;};
 const rGroup={label:"actual_Root_identity_continuity_516_to_797",occurrences:1,before,after,offsets_before:positions(oldFiles["HOSTED_RUNNER.py"],before),whole_before:oldRunnerPin,whole_after:newRunnerPin};
 const wGroup={label:"current797_runner_pin",occurrences:2,before:beforeSha,after:afterSha,offsets_before:positions(oldFiles["HOSTED_WORKFLOW.yml.txt"],beforeSha),whole_before:fingerprint(oldFiles["HOSTED_WORKFLOW.yml.txt"]),whole_after:fingerprint(workflow)};
 const delta=JSON.parse(oldFiles["EXACT_CONTROLLER_DELTA.json"]);
 delta.current_runner=newRunnerPin;delta.current_workflow=fingerprint(workflow);
 delta.runner.push(rGroup);delta.workflow.push(wGroup);
 for(const path of ["ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"]){
   const preimage=files[delta.metadata[path].preimage_path],m=makeMetadataInverse(preimage,files[path],fingerprint);
   delta.metadata[path]={before:m.before,after:m.after,operations:m.operations,whole_forward_exact:true,whole_inverse_exact:true,preimage_path:delta.metadata[path].preimage_path};
 }
 delta.legitimate_identity_continuity={original_disabled226_descriptor:"55cbdfaf4696dace286537db2df4a0382a41a3f1",original_disabled226_carrier:"c924aaaba6bf4ffab0751f6a7cc04ae710455693",original_disabled226_readback:"9300dec19307e9b27801cb8975ee59e3352580c1",old_agent:516,current_agent:797,owner:"bowen",guard_removed_or_broadened:false,native_authority:false,root_instruction:fingerprint(identityText),only_new_executable_change:before+" -> "+after,whole_original231_observations_reused:true};
 delta.qualification="Original12runner/5workflow changes to actual221 are retained. The current legitimate Root identity adds exactly one guard substitution and one workflow pin group:13runner/6workflow groups compose back to the actual221 baseline. Sources, providers, resources, native stage/parser/helper/finalization behavior and all fresh-disabled authority fields remain unchanged.";
 files["EXACT_CONTROLLER_DELTA.json"]=j(delta);
 const narrow={schema:"p196-sole226-actual797-identity-control-amendment-v1",status:"DISABLED_GENUINE_CURRENT_CONTROL_REVIEW_REQUIRED",old_agent:516,current_agent:797,owner:"bowen",original_descriptor:"55cbdfaf4696dace286537db2df4a0382a41a3f1",original_carrier:"c924aaaba6bf4ffab0751f6a7cc04ae710455693",original_readback:"9300dec19307e9b27801cb8975ee59e3352580c1",runner_group:rGroup,workflow_group:wGroup,template:makeMetadataInverse(oldFiles["ACTIVATION.TEMPLATE.json"],files["ACTIVATION.TEMPLATE.json"],fingerprint),input:makeMetadataInverse(oldFiles["INPUT_BINDINGS.json"],files["INPUT_BINDINGS.json"],fingerprint),root_instruction:fingerprint(identityText),unaffected_author231_reused:true,source_edit:false,provider_edit:false,resources_edit:false,helper_edit:false,native_authority:false,execution:{native:0,provider:0,controller:0,helper:0,probe:0,ref:0}};
 delete narrow.template.before_key_order;delete narrow.template.after_key_order;delete narrow.input.before_key_order;delete narrow.input.after_key_order;
 files["EXACT_IDENTITY_AMENDMENT.json"]=j(narrow);
 return {files,runner_group:rGroup,workflow_group:wGroup,narrow,delta};
}