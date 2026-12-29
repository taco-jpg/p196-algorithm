"use strict";
function evaluate(text){const m={exports:{}};new Function("module",text)(m);return m.exports;}
function constant(text,name){const start=text.indexOf(name+"=")+name.length+1;if(start<name.length+1)throw Error("Missing "+name);let depth=0,str=false,esc=false;for(let i=start;i<text.length;i++){const c=text[i];if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;}else if(c==='"')str=true;else if(c==="["||c==="{")depth++;else if((c==="]"||c==="}")&&--depth===0)return JSON.parse(text.slice(start,i+1));}throw Error("Unclosed "+name);}
function run(manifest,inputs,artifacts){
 const H=evaluate(artifacts["hash_runtime.cjs"]).H,files={},pins=[];
 for(const e of manifest.inputs){const body=inputs[e.id];if(typeof body!=="string")throw Error("Missing complete "+e.id);const h=H(body),pass=h.bytes===e.bytes&&h.sha256===e.sha256&&h.git_blob===e.git_blob;pins.push({id:e.id,pass});if(!pass)throw Error("Input pin "+e.id);}
 for(const[alias,id]of Object.entries(manifest.aliases))files[alias]=inputs[id];
 const P=evaluate(files["helpers/source_helpers.cjs"]),base=files["baseline/prepare_next_history_gate.py"],controller=files["prepare_next_history_gate.py"],before=P.pythonBlocks(base),after=P.pythonBlocks(controller);
 const bm=P.pythonMethods(before.find(x=>x.name==="NativeGate").text),am=P.pythonMethods(after.find(x=>x.name==="NativeGate").text),stage=am.find(x=>x.name==="stage");
 const evidence=JSON.parse(files["binding/ACTUAL_GIT_EVIDENCE.json"]),delta=JSON.parse(files["PROGRAM_DELTA.json"]),plan=JSON.parse(files["EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json"]);
 const donor=P.pythonBlocks(files["baseline/restore_received_return_frontier_five.py"]),restorer=P.pythonBlocks(files["restore_received_task51_high_family.py"]),names=["require","sha","pins","no_duplicates","parse","relative","read_pinned","pair_pin","write_new"];
 const I={prefix:manifest.preparation_prefix,baselinePrefix:manifest.baseline_prefix,pair:plan.module_order,files,bodies:{},frames:delta.controller.frames,baselineController:base,stage:H(stage.text),literalTop:before.filter((x,i)=>x.name===after[i].name&&x.text===after[i].text).length,literalMethods:bm.filter((x,i)=>x.name===am[i].name&&x.text===am[i].text).length,inputPins:constant(controller,"INPUT_PINS"),tree:Object.fromEntries(evidence.current_prefix_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),controlFiles:constant(controller,"CONTROL_FILES"),executableFiles:constant(controller,"EXECUTABLE_INPUT_FILES"),installerUtilities:names.filter(n=>donor.find(x=>x.name===n).text===restorer.find(x=>x.name===n).text).length};
 const source=evaluate(artifacts["check_source.cjs"]).run(I,H),binding=evaluate(artifacts["check_binding.cjs"]).run({files},H);
 const expectedSource=JSON.parse(files["AUTHOR_CHECKS.json"]),expectedBinding=JSON.parse(files["binding/BINDING_CHECKS.json"]);
 const exact={source:JSON.stringify(source)===JSON.stringify(expectedSource),binding:JSON.stringify(binding)===JSON.stringify(expectedBinding)};
 if(source.checks_failed||binding.checks_failed||!exact.source||!exact.binding)throw Error("Returned check mismatch "+JSON.stringify({source:source.checks_failed,binding:binding.checks_failed,exact}));
 return{schema:"p196-six-returned-source-binding-reproduction-v1",source_checks:source.checks_passed,binding_checks:binding.checks_passed,input_pins:pins.length,checks_failed:0,complete_checks:source.checks_passed+binding.checks_passed+pins.length,exact_returned_results:exact,source_commit:manifest.source_commit,binding_commit:manifest.binding_commit,native_processes:0,controller_invocations:0,installer_invocations:0,parser_invocations:0,original_requests:0,archive_requests:0,opaque_body_reads:0};
}
module.exports={run};
