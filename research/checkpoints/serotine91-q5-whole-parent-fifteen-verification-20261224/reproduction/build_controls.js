function buildNative15Controls(H,base,gateParts,prepareParts,facts,sourceBindings,oldBinding,sourceHelper,oldHelper,prepareMain,bindingBlock){
 const P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}};
 const J=v=>JSON.stringify(v),pretty=v=>JSON.stringify(v,null,2)+"\n";
 const recipes=[];const files={};
 const modules=sourceBindings.rows.map(r=>r.module),counts=sourceBindings.rows.map(r=>r.endpoints.length),old=oldBinding.object.semantic_order;
 function change(path,text,before,after,label){
  const n=text.split(before).length-1;if(n!==1)throw Error(path+" "+label+" occurrence "+n);
  recipes.push({path,label,before,after,occurrences:1,before_pin:P(before),after_pin:P(after)});
  return text.replace(before,after);
 }
 const authorities=Object.fromEntries(sourceBindings.rows.map(r=>[r.module,{packet_blob:r.source_origin.packet_blob,review_blob:r.source_origin.review_blob,review_blobs:r.source_origin.review_blobs}]));
 const bindingPins={accepted_imports:oldBinding.pin,source_authorities:sourceBindings.pin};
 const foundationIdentity=oldBinding.object.dependencies["P196.Foundations.LychrelDigitSums"];
 const groups=modules.map((m,i)=>"whole_parent_fifteen_"+m.split(".").pop()+"_full"+counts[i]);
 const scopes=modules.map((m,i)=>"One new independently reviewed "+m.split(".").pop()+" full"+counts[i]+" target; accepted imports are copied and earlier new targets are reused only after their own three stages.");
 const header='#!/usr/bin/env python3\n"""Verify fifteen new whole-parent modules with nineteen full endpoints and forty-three exact accepted imports."""\n'+
 'from __future__ import annotations\nimport argparse\nimport hashlib\nimport importlib.util\nimport json\nimport os\nfrom pathlib import Path\nimport shutil\nimport sys\nsys.dont_write_bytecode = True\n'+
 'MODULES = '+J(modules)+'\nCOUNTS = '+J(counts)+'\nAUDIT_QUERY_ORDERS = '+J(modules.map(()=>"examples_then_queries"))+'\n'+
 'FOUNDATION = "P196.Foundations.LychrelDigitSums"\nFOUNDATION_IDENTITY = '+J(foundationIdentity)+'\nBRANCH = '+J(facts.branch)+'\n'+
 'OLD_MODULES = '+J(old)+'\nSOURCE_AUTHORITIES = '+J(authorities)+'\nBINDING_PINS = '+J(bindingPins)+'\nGROUPS = '+J(groups)+'\nSCOPES = '+J(scopes)+'\n\n';
 let gate=base["eight_six_incoming_gate.py"];
 gate=change(facts.driver,gate,gateParts.header,header,"retarget exact module/branch/authority constants");
 gate=change(facts.driver,gate,'control["files"]["eight_six_incoming_gate.py"]','control["files"]["'+facts.driver+'"]',"current driver self-identity");
 gate=change(facts.driver,gate,'"Exactly the one new actual E8/A6 incoming module required"','"Exactly the fifteen frozen whole-parent modules required"',"exact new module scope");
 gate=change(facts.driver,gate,'["batched"] * 1','["batched"] * 15',"all fifteen frozen full audits");
 gate=change(facts.driver,gate,'"p196-r91-eight-six-incoming-control-v1"','"p196-r91-q5-whole-parent-fifteen-control-v1"',"current control schema");
 const from=gate.indexOf('    h.require(set(control["dependencies"])');
 const until=gate.indexOf('    endpoints = [name for row in rows for name in row["endpoints"]]',from);
 if(from<0||until<0)throw Error("old binding region");
 gate=change(facts.driver,gate,gate.slice(from,until),bindingBlock,"validate complete original contexts and current source-review chains");
 gate=change(facts.driver,gate,'len(endpoints) == len(set(endpoints)) == 1, "Exactly one distinct endpoint required"','len(endpoints) == len(set(endpoints)) == 19, "Exactly nineteen distinct full endpoints required"',"full19 endpoint guard");
 gate=change(facts.driver,gate,'closure == set(sources) == set(MODULES) | {FOUNDATION, REPEAT_ZERO, INCOMING}\n              and len(closure) == 4, "Exact one-new/three-old reachable closure differs"','closure == set(sources) == set(MODULES) | set(OLD_MODULES)\n              and len(closure) == 58, "Exact fifteen-new/forty-three-old reachable closure differs"',"exact58 semantic closure");
 gate=change(facts.driver,gate,'                "independent_source_review_blob": row["source_origin"]["review_blob"],','                "independent_source_review_blob": row["source_origin"]["review_blob"],\n                "independent_source_review_blobs": row["source_origin"]["review_blobs"],',"record complete independent source review chain");
 gate=change(facts.driver,gate,'h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"','h.NATIVE_PROCESSES == 45, "Exactly forty-five new native proof stages required"',"final45 proof stages");
 gate=change(facts.driver,gate,'            "status": "ONE_MODULE_ONE_ENDPOINT_PASS",','            "status": "FIFTEEN_MODULES_NINETEEN_ENDPOINTS_PASS",',"final aggregate status");
 gate=change(facts.driver,gate,'            "scope": "One new reviewed E8/A6 incoming target, one complete endpoint audit and three new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Complete original import contexts and prior histories remain preserved; no accepted E17 or Following target is rerun.",','            "scope": "Fifteen new reviewed whole-parent modules, nineteen complete endpoint audits and forty-five new stages. Forty-three exact accepted imports are copied with zero old native. Seven original contexts and seven validation-only historical modules remain explicit.",',"current aggregate scope");
 gate=change(facts.driver,gate,'print(json.dumps({"status": "ONE_MODULE_ONE_ENDPOINT_PASS", "native_processes": 3}))','print(json.dumps({"status": "FIFTEEN_MODULES_NINETEEN_ENDPOINTS_PASS", "native_processes": 45}))',"final output status and count");
 files[facts.driver]=gate;
 let prep=base["prepare_eight_six.py"];
 const prepHead='#!/usr/bin/env python3\n"""Validate original accepted contexts and prepare fifteen reviewed modules without old proof execution."""\n'+
 "import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request\nfrom pathlib import Path, PurePosixPath\nsys.dont_write_bytecode=True\nREPOSITORY='taco-jpg/p196-algorithm'\n"+
 "DIRECTORY="+J(facts.directory)+"\nBRANCH="+J(facts.branch)+"\nFOUNDATION='P196.Foundations.LychrelDigitSums'\n"+
 "MODULES="+J(modules)+"\nCOUNTS="+J(counts)+"\nOLD_MODULES="+J(old)+"\n";
 prep=change(facts.preparer,prep,prepareParts.header,prepHead,"retarget fifteen-source constants");
 prep=change(facts.preparer,prep,prepareParts.functions.main,prepareMain,"exact complete source/original-copy preparation");
 files[facts.preparer]=prep;
 for(const path of["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])files[path]=base[path];
 files["accepted_context_binding.py"]=oldHelper;files["source_authority_binding.py"]=sourceHelper;
 files["save_job_outcomes.py"]=change("save_job_outcomes.py",base["save_job_outcomes.py"],"p196-eight-six-incoming-original-job-outcomes-v1","p196-q5-whole-parent-fifteen-original-job-outcomes-v1","cohort outcome schema only");
 const origin=sourceBindings.source_origins;
 const spec={
  schema:"p196-r91-q5-whole-parent-fifteen-input-v1",status:"READY_WITH_15_REVIEWED_SOURCES_AND_43_EXACT_ACCEPTED_IMPORTS",
  expected_branch:facts.branch,modules:sourceBindings.rows,dependencies:oldBinding.object.dependencies,
  accepted_imports:{spec_file:"ACCEPTED_CONTEXTS.json",spec:oldBinding.pin},
  source_authorities:{spec_file:"SOURCE_AUTHORITIES.json",spec:sourceBindings.pin},
  source_origins:origin,toolchain:oldBinding.object.toolchain,checker_commit:oldBinding.object.checker_commit,
  runtime:oldBinding.object.runtime,scope:{new_module_count:15,new_endpoint_count:19,new_native_processes:45,old_module_count:43,old_native_processes:0,project_import_closure_count:58}
 };
 files["input.json"]=pretty(spec);files["ACCEPTED_CONTEXTS.json"]=oldBinding.raw;
 Object.assign(files,sourceBindings.payload);
 return{files,input:spec,recipes,constants:{modules,counts,old,authorities,bindingPins,groups,scopes},new_helper_files:["accepted_context_binding.py","source_authority_binding.py"],native_executed:false};
}