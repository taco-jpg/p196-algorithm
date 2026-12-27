return function buildNewNegativePrograms(s,input,H) {
 "use strict";
 const c=input.config,seven=input.seven,c21=input.c21,J=x=>JSON.stringify(x,null,2)+"\n";
 const pin=H.pinText,short=c.target.short_name,ns=c.target.namespace,eps=c.target.endpoints,source=c.target.source;
 function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...pin(raw)};}
 function work(path,donor,run){
   if(s.program_derivations.some(x=>x.path===path))return;
   const old=(donor==="SevenCell"?seven:c21)[path];
   if(typeof old!=="string")throw new Error("missing donor program "+path);
   let text=old;const ops=[];
   function swap(before,after,label,expected){
    if(before===after)return;
    const positions=[];let p=0;
    while((p=text.indexOf(before,p))>=0){positions.push(p);p+=before.length;}
    if(expected!==undefined&&positions.length!==expected)throw new Error(path+" "+label+" expected "+expected+" got "+positions.length);
    if(!positions.length)throw new Error(path+" missing "+label);
    text=text.split(before).join(after);
    ops.push({label,before,after,count:positions.length,before_offsets:positions});
   }
   function maybe(before,after,label){if(text.includes(before))swap(before,after,label);}
   function rename(){
    if(donor==="SevenCell"){
     maybe("reproduction/actual196_candidate110_seven_cell_41ada/hosted_first_compile",c.new_prefix,"current package");
     maybe("reproduction/actual196_candidate110_seven_cell_41ada/source_0001",c.target.source_prefix,"current source prefix");
     maybe("Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction",ns,"qualified namespace");
     maybe("Candidate110SevenCellObstruction",short,"target module name");
     maybe("candidate110_seven_cell","candidate110_new_negative22","runtime and staging name");
     maybe("candidate110-seven-cell","candidate110-new-negative22","protocol and schema name");
     maybe("CANDIDATE110_SEVEN_CELL_OBSTRUCTION","CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","status names");
    } else {
     maybe("reproduction/actual196_candidate110_split21_41ada/hosted_concrete21_first_compile",c.new_prefix,"current package");
     maybe("Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint",ns,"qualified namespace");
     maybe("Candidate110Concrete21Checkpoint",short,"target module name");
     maybe("candidate110_concrete21_checkpoint","candidate110_new_negative22","runtime and staging name");
     maybe("candidate110-concrete21-checkpoint","candidate110-new-negative22","protocol and schema name");
     maybe("candidate110-concrete21","candidate110-new-negative22","workflow and artifact name");
     maybe("CANDIDATE110_CONCRETE21_CHECKPOINT","CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","status names");
    }
   }
   run({swap,maybe,rename,get:()=>text});
   let inv=text;
   for(const op of [...ops].reverse()){
    for(let i=op.before_offsets.length-1;i>=0;i--){
     const p=op.before_offsets[i]+i*(op.after.length-op.before.length);
     if(inv.slice(p,p+op.after.length)!==op.after)throw new Error("inverse offset "+path);
     inv=inv.slice(0,p)+op.before+inv.slice(p+op.after.length);
    }
   }
   if(inv!==old)throw new Error("inverse body "+path);
   put(path,text);s.program_derivations.push({path,donor,donor_commit:donor==="SevenCell"?c.donor.commit:c.combined_donor.commit,before:pin(old),after:pin(text),operations:ops,operation_count:ops.length,substitution_count:ops.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0});
 }

 const status="BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION";
 const desc=path=>{const r=s.files[path];if(!r)throw new Error("missing exact path "+path);return {path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};};
 const contract=JSON.parse(seven["compile_source/first_compile_contract.json"]);
 Object.assign(contract,{schema:"p196-candidate110-new-negative22-new-compile-contract-v1",status,
 source_boundary_commit:c.target.source_commit,module:c.target.module,source_sha256:source.sha256,source_bytes:source.bytes,
 source_review_sha256:c.independent_source_API.record.sha256,
 source_review_status:"PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API",
 harness_sha256:s.files["compile_source/harness/compile_new_module.py"].sha256,
 execution_inputs_sha256:s.files["compile_source/harness/execution_inputs.json"].sha256,
 inventory_sha256:s.files["compile_source/harness/import_inventory.json"].sha256,
 endpoint_plan_sha256:s.files["compile_source/harness/endpoint_plan.json"].sha256,
 requirements_sha256:s.files["requirements.json"].sha256,
 accepted_import_receipt_sha256:s.files["accepted_imports.json"].sha256,
 accepted_dependencies:13,target_closure:14,protected_paths:35,prospective_compile_protection_entries:36,
 prospective_official_protection_entries:58,module_count:1,endpoint_count:3,endpoints:eps,
 compiler_timeout_seconds:600,official_timeout_per_step:180,warning_as_error:true,
 Root_source_API_commit:c.current_Root_source_API.commit,
 Root_source_API_review_sha256:c.current_Root_source_API.record.sha256,
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,
 planned_fresh_endpoint_count:3,scheduled_proof_stage_budget_seconds:960,
 target_source_modified_for_audit:false,target_axiom_print_commands:3,new_target_axiom_print_commands_added:0,
 actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null});
 put("compile_source/first_compile_contract.json",J(contract));s.compile_contract=contract;
 work("install_new_source.py","SevenCell",({swap,rename})=>{
   rename();
   swap("46ce7622e990d7d08334706482ab0a42996e3f2017ac724223468500dd94b218",s.files["compile_source/first_compile_contract.json"].sha256,"current compile contract",1);
   swap("BOUND_SOURCE_API_FIRST_COMPILE_PENDING_ACTIVATION",status,"current compiled-and-official scope",1);
   swap("972893f07bf67fc9846dca6b96a08a574d4d6c98",c.target.source_commit,"current mathematical source boundary",1);
   swap("PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_SOURCE_API","PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API","current source API status",1);
   swap("dbfe322ea7f8a0b2fe11b7e9ef354cd9b4946ddbe5be53bf84008eff8027847b",source.sha256,"current source digest",1);
 });
 work("workflow.yml.draft","Concrete21",({swap,rename})=>{
   rename();
   swap("reproduction/actual196_candidate110_split21_41ada/concrete_search_checkpoint_0001_novelty_correction",c.target.source_prefix,"exact current source custody prefix",2);
   swap("            reproduction/actual196_candidate110_split21_41ada\n","            "+c.new_prefix+"\n","restrict checkout and upload to current package",2);
 });
 function currentStrings(value){
   if(typeof value==="string")return value
     .split("reproduction/actual196_candidate110_split21_41ada/hosted_concrete21_first_compile").join(c.new_prefix)
     .split("Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint").join(ns)
     .split("Candidate110Concrete21Checkpoint").join(short)
     .split("candidate110_concrete21_checkpoint").join("candidate110_new_negative22")
     .split("candidate110-concrete21-checkpoint").join("candidate110-new-negative22")
     .split("candidate110-concrete21").join("candidate110-new-negative22")
     .split("CANDIDATE110_CONCRETE21_CHECKPOINT").join("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS")
     .split("five-endpoint").join("three-endpoint");
   if(Array.isArray(value))return value.map(currentStrings);
   if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,currentStrings(v)]));
   return value;
 }
 const decoder=currentStrings(JSON.parse(c21["owned_decoder/binding_contract.json"]));
 decoder.decoder=desc("owned_decoder/decode_owned_original.js");decoder.producer=desc("print_retained_diagnostics.py");
 Object.assign(decoder.scope,{module:c.target.module,source,endpoint_count:3,endpoints:eps,
 accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0});
 decoder.accepted_donor={commit:c.combined_donor.commit,
 source:pin(c21["owned_decoder/decode_owned_original.js"]),
 source_review:desc("reference/accepted_Concrete21_decoder_peer.json"),
 source_review_commit:c.combined_donor.peer_commit,Root_adoption:c.combined_donor.Root_adoption,
 operations_review:desc("reference/accepted_Concrete21_operations_peer.json"),accepted_checks_replayed:0};
 put("owned_decoder/binding_contract.json",J(decoder));s.decoder_contract=decoder;
 const intake=currentStrings(JSON.parse(c21["original_intake_contract.json"]));
 Object.assign(intake,{decoder:decoder.decoder,producer:decoder.producer,module:c.target.module,source,endpoint_count:3,endpoints:eps});
 put("original_intake_contract.json",J(intake));s.intake_contract=intake;
 const exports=currentStrings(JSON.parse(c21["stdout_export_contract.json"]));
 Object.assign(exports,{producer:decoder.producer,source:{module:c.target.module,...source},endpoint_count:3,endpoints:eps,current_genuine_FULL_dependencies:13});
 exports.source_stages.endpoint_count=3;
 put("stdout_export_contract.json",J(exports));s.stdout_contract=exports;
 const shape=currentStrings(JSON.parse(c21["expected_official_protection_shape.json"]));
 Object.assign(shape,{schema:"p196-new-negative22-expected-official-protection-shape-v1",module:c.target.module,
 original_fixed_paths:s.fixture.protected_files,original_fixed_count:35,newly_bound_count:23,expected_complete_count:58});
 if(!Array.isArray(shape.original_fixed_paths)||shape.newly_bound_paths.length!==23)throw new Error("official shape structure");
 put("expected_official_protection_shape.json",J(shape));s.official_shape=shape;
 const scope={schema:"p196-new-negative22-source-scope-and-acceptance-v1",module:c.target.module,namespace:ns,
 source,source_commit:c.target.source_commit,source_API:c.independent_source_API,Root_source_API:c.current_Root_source_API,
 accepted_imports:13,total_closure:14,physical_import_paths:26,restored_paths:35,payload_locators:35,
 compile_protections:36,official_protections:58,endpoints:eps,endpoint_count:3,
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,
 planned_fresh_endpoint_count:3,compiler_timeout_seconds:600,official_timeout_per_step:180,
 scheduled_proof_stage_budget_seconds:960,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 source_only:true,execution_authorized:false,activation_owner:"Root",target_compiled:false,full_kernel_acceptance:false,
 required_gates:["Independent current operations and37-role decoder source review","Root source adoption and single original activation",
 "Actual metadata and whole-raw two-header predecode review","Exact strict compile, same-object kernel and ordered three-endpoint axiom evidence"],
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
 mathematical_scope:"The unchanged corrected source checks601 physical edges and derives22 finite negative-word rejections under the same supplied Closed and Safe DFA; it also proves nonbadness only for eight explicit bounded64-step prefixes. It does not construct a closed seed-accepting invariant, authenticate any native execution, prove an unbounded orbit property, or resolve P196.",
 known_source_correction:"Two Bool.and_eq_true_iff projection identifiers; all physical data, public statements and other proof bytes unchanged.",
 no_prior_target_execution:true,old_import_compiles:0,old_proof_replays:0,original_requests:0,decoder_invocations:0,P196:"UNRESOLVED"};
 put("scope_and_acceptance_contract.json",J(scope));s.scope=scope;
 return s;
};