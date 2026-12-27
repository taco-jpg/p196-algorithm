function bindTransportCore(input,H,R,receiptText){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),checks=[];
 const test=(name,pass)=>checks.push({name,pass:!!pass});
 const receipt=JSON.parse(receiptText),core=input.core;
 test("Whole core readback receipt pin",R.same(H(receiptText),input.readback_pin));
 test("Actual core metadata matches readback",R.same(core,receipt.actual_core));
 test("Exactly one real DATA-final parent",core.parents.length===1&&core.parents[0].sha===input.actual_parent);
 test("Actual DATA snapshot preserved",receipt.unchanged_cache_tree.entry.sha===input.actual_cache_tree);
 test("All 67 current packet versions complete",receipt.current_file_versions.length===67&&receipt.current_file_versions.every(x=>x.complete_text_read));
 test("Every current control role is actual-tree-bound",receipt.current_role_bindings.length===20&&receipt.current_role_bindings.every(x=>x.complete_body_verified&&x.actual_core===core.sha));
 test("Only prepared 55 additions and 12 modifications",receipt.actual_delta.length===67&&receipt.actual_delta.filter(x=>x.status==="added").length===55&&receipt.actual_delta.filter(x=>x.status==="modified").length===12);
 test("No active native workflow",receipt.inactive_workflow.absent===true);
 test("Whole returned author reproduction 500 with 20 outputs",receipt.returned_reproduction.checks_passed===500&&receipt.returned_reproduction.checks_failed===0&&receipt.returned_reproduction.generated_files===20);
 test("Scope remains unfrozen and inactive",input.scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>input.scope[k]===null));
 test("Scope remains exactly 9/9/91/27",input.scope.new_module_count===9&&input.scope.new_endpoint_count===9&&input.scope.old_module_count===91&&input.scope.new_native_stages===27&&input.scope.legacy_graft_count===111);
 const files={},frames=[];
 for(const [name,b]of Object.entries(input.before)){
  test("Full before pin "+name,R.same(H(b.text),b.pin)&&b.commit===core.sha&&b.path===input.prefix+"/"+name);
  const before=JSON.parse(b.text),after=clone(before);
  if(name==="CONTROL_REVIEW_CONTRACT.json"){after.reviewed_commit=core.sha;after.source_identity_binding_pending=false;}
  else if(name==="READINESS.json"){after.source_core=core.sha;after.pending=after.pending.filter(x=>x!=="actual runtime publication and binding");}
  else if(name==="transport_revision/CURRENT_TRANSPORT_FILE_PINS.json"){after.source_core=core.sha;after.status="ACTUAL_CORE_PUBLISHED_REVIEW_PENDING";}
  else throw Error("Unapproved binding file "+name);
  const text=J(after);files[name]=text;
  const inverse=clone(after);
  if(name==="CONTROL_REVIEW_CONTRACT.json"){inverse.reviewed_commit=before.reviewed_commit;inverse.source_identity_binding_pending=before.source_identity_binding_pending;}
  else if(name==="READINESS.json"){inverse.source_core=before.source_core;inverse.pending=before.pending;}
  else{inverse.source_core=before.source_core;inverse.status=before.status;}
  test("Complete documentary inverse "+name,J(inverse)===b.text);
  frames.push({path:name,before_pin:b.pin,after_pin:H(text),before_text:b.text,after_text:text,changed_json_leaves:R.leaves(before,after)});
 }
 const contract=JSON.parse(files["CONTROL_REVIEW_CONTRACT.json"]);
 for(const [role,p]of Object.entries(contract.roles)){
  const q=receipt.current_role_bindings.find(x=>x.role===role);
  test("Exact current role "+role,!!q&&p.path===q.path&&p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===q.git_blob);
 }
 test("Control review bindings remain approval-free",contract.current_approval===false&&contract.controls_required.join(",")==="root,independent"&&contract.distinct_reviewer_strings_required===true);
 test("Runtime/source files are outside binding output",Object.keys(files).length===3&&!Object.keys(files).some(x=>x.endsWith(".py")||x.startsWith("sources/")||x.startsWith("reviews/")));
 test("No execution or original/ref actions",Object.values(receipt.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 if(failed.length)throw Error("Binding blockers: "+failed.map(x=>x.name).join(", "));
 files["transport_revision/BINDING_DELTA.json"]=J({schema:"p196-nine-origin-cache-binding-delta-v1",actual_core:core.sha,frames,complete_inverses_verified:true,runtime_file_changes:0,source_audit_changes:0,scope_freeze_changes:0});
 files["transport_revision/CORE_BINDING.json"]=J({schema:"p196-nine-origin-cache-actual-core-binding-v1",status:"ACTUAL_CORE_BOUND_CURRENT_CONTROLS_PENDING",actual_core:core,actual_parent:input.actual_parent,actual_data_snapshot:input.actual_data_snapshot,actual_cache_tree:input.actual_cache_tree,current_contract:{path:input.prefix+"/CONTROL_REVIEW_CONTRACT.json",...H(files["CONTROL_REVIEW_CONTRACT.json"])},current_roles:contract.roles,core_readback:{path:input.prefix+"/transport_revision/CORE_READBACK_RECEIPT.json",...input.readback_pin},reproducible_binding_program:input.program_pin,private_recovery:input.private_recovery,binding_commit:null,qualification:"The original core generation records remain unchanged historical preparation versions. The current contract/readiness/core inventory now bind the actual core. The inventory file list describes immutable core versions. Binding self identity is supplied by the later publication readback.",fresh_controls_required:["Root","R126"],previous_controls_historical_only:true,activation_base:null,root_control:null,independent_control:null,native_execution:false});
 files["transport_revision/BINDING_CHECKS.json"]=J({schema:"p196-nine-origin-cache-binding-checks-v1",status:"DOCUMENTARY_BINDING_PASS",source_core:core.sha,checks_passed:checks.length,checks_failed:0,checks,qualification:"Author documentary checks only; no current reviewer or native approval."});
 return{files,checks_passed:checks.length,checks_failed:0};
}
