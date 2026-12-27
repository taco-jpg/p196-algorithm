"use strict";
function buildNamespaceRevision(input,H,R) {
 const J=x=>JSON.stringify(x,null,2)+"\n",out={},checks=[],models=[];
 const check=(id,p)=>checks.push({id,pass:!!p}),same=(a,b)=>R.stable(a)===R.stable(b);
 const f=input.frame,old=input.before_files[f.file];
 check("actual-receiving-parent",input.actual_parent.sha==="be9312192aa22d8d585fcb2799b84fcbc2405632"&&input.actual_parent.parents.length===1&&input.actual_parent.parents[0].sha===input.actual_retirement.sha);
 check("actual-retirement",input.actual_retirement.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10");
 check("unique-preflight-frame",old.split(f.before).length===2);
 const current=old.replace(f.before,f.after);
 check("whole-inverse",current.split(f.after).length===2&&current.replace(f.after,f.before)===old);
 check("exact53byte-runtime-delta",H(current).bytes-H(old).bytes===53);
 out[f.file]=current;
 const ob=R.blocks(old),nb=R.blocks(current);
 check("same-callables",same(ob.list.map(x=>x.name),nb.list.map(x=>x.name)));
 for(const b of ob.list)if(b.name!=="preflight")check("unchanged-callable:"+b.name,b.body===nb.list.find(x=>x.name===b.name).body);
 const oldPre=ob.list.find(x=>x.name==="preflight").body,newPre=nb.list.find(x=>x.name==="preflight").body;
 check("preflight-exact-frame",oldPre.replace(f.before,f.after)===newPre);
 check("all-global-values-unchanged",ob.preamble===nb.preamble);
 const scope=JSON.parse(input.scope),partial=JSON.parse(input.partial_result.text);
 check("scope8-8-24-93",scope.targets.length===8&&scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.provider_union_count===93);
 check("scope-inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("actual-partial-three",partial.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&partial.partition.accepted.length===3&&partial.checks_passed===414&&partial.checks_failed===0);
 check("new-three-excluded",partial.partition.accepted.every(m=>!scope.targets.some(t=>t.module===m)));
 function resolve(command,position,start,end,module,endpoints,oldMode=false) {
  if(oldMode&&!(start<position&&position<end))return null;
  if(endpoints.includes(command))return command;
  if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(command)||!(start<position&&position<end))return null;
  const resolved=module+"."+command;return endpoints.includes(resolved)?resolved:null;
 }
 let oldFails=0;
 for(const[index,t]of scope.targets.entries()){
  const name=t.source_path.slice(input.prefix.length+1),body=input.selected_sources[name],pin=H(body);
  check("unchanged-selected-source:"+index,pin.bytes===t.source_bytes&&pin.sha256===t.source_sha256&&pin.git_blob===t.source_git_blob);
  const start=body.indexOf("namespace "+t.module+"\n"),end=body.lastIndexOf("end "+t.module);
  const commands=[...body.matchAll(/^#print axioms (.+)$/gm)];
  const oldResolved=commands.map(m=>resolve(m[1],m.index,start,end,t.module,t.endpoints,true));
  const newResolved=commands.map(m=>resolve(m[1],m.index,start,end,t.module,t.endpoints,false));
  if(!same(oldResolved,t.endpoints))oldFails++;
  check("current-source-print-resolves:"+index,same(newResolved,t.endpoints));
  if(index===1)check("specific-reviewed-counterexample",start===input.finding.namespace_start&&end===input.finding.namespace_end&&commands[0].index===input.finding.print_position&&oldResolved[0]===null&&newResolved[0]===t.endpoints[0]);
 }
 check("exact-one-previous-location-failure",oldFails===1);
 const module=scope.targets[1].module,endpoint=scope.targets[1].endpoints[0],bare=endpoint.slice(module.length+1),endpoints=[endpoint];
 const cases=[
 ["fully-qualified-inside",endpoint,50,true],["fully-qualified-after-end",endpoint,110,true],["fully-qualified-before-start",endpoint,1,true],
 ["bare-inside",bare,50,true],["bare-after-end",bare,110,false],["bare-before-start",bare,1,false],["bare-at-start",bare,10,false],["bare-at-end",bare,100,false],
 ["foreign-qualified-inside","Foreign."+bare,50,false],["foreign-qualified-outside","Foreign."+bare,110,false],
 ["wrong-bare-inside","other_endpoint",50,false],["qualified-suffix",endpoint+"_extra",110,false],
 ["leading-space"," "+endpoint,110,false],["trailing-space",endpoint+" ",110,false],["empty","",50,false],["numeric-bare","1bad",50,false]
 ];
 for(const[id,command,pos,want]of cases){const got=resolve(command,pos,10,100,module,endpoints)!==null;models.push({id,command,position:pos,expected_accept:want,actual_accept:got,pass:got===want});check("namespace-boundary:"+id,got===want);}
 const functionBindings=JSON.parse(input.before_files["FUNCTION_BINDINGS.json"]);
 functionBindings.current_controller=H(current);
 const row=functionBindings.callables.find(x=>x.name==="preflight");row.after=H(newPre);
 functionBindings.namespace_revision={baseline_parent:input.actual_parent.sha,source_finding:input.finding,only_changed_callable:"preflight",full_inverse:true};
 out["FUNCTION_BINDINGS.json"]=J(functionBindings);
 const delta=JSON.parse(input.before_files["CONTROL_DELTA.json"]);
 const whole=delta.frames.find(x=>x.id==="callable:preflight");check("old-whole-frame-bound",whole.after===oldPre);whole.after=newPre;
 delta.controller_after=H(current);
 delta.qualified_print_revision={finding:input.finding,actual_parent:input.actual_parent.sha,frame:f,source_audit_changes:0};
 out["CONTROL_DELTA.json"]=J(delta);
 let forward=input.before_files["prepare_eight_union93_gate.py"].replace(f.before,f.after);
 check("current-controller-defined",forward===current);
 const contract=JSON.parse(input.before_files["CONTROL_REVIEW_CONTRACT.json"]);
 const priorRoles=JSON.parse(JSON.stringify(contract.roles));
 contract.reviewed_commit=null;contract.source_identity_binding_pending=true;
 contract.roles.controller={path:input.prefix+"/"+f.file,...H(current)};
 contract.actual_retirement_base=input.actual_retirement.sha;
 contract.actual_preceding_nine_result={commit:input.partial_result.commit,path:input.partial_result.path,...H(input.partial_result.text),status:partial.status,identity:partial.identity,partition:partial.partition};
 contract.runtime_namespace_revision={finding:input.finding,actual_receiving_parent:input.actual_parent.sha,source_audit_changes:0};
 contract.review_requirements=contract.review_requirements.filter(x=>!x.startsWith("Keep future NINE outcome/base"));
 contract.review_requirements.push("Check the exact qualified-print frame: fully qualified commands must equal selected endpoints; only bare names require the matching namespace bounds. Preserve every other type/axiom/source guard.");
 contract.review_requirements.push("Bind the actual preceding partial-NINE result and retirement5a2b, preserve the fixed EIGHT selection, and leave activation and both current controls to Root.");
 out["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
 for(const[role,pin]of Object.entries(priorRoles))if(role!=="controller")check("unchanged-role:"+role,same(contract.roles[role],pin));
 check("24-current-roles",Object.keys(contract.roles).length===24);
 check("current-contract-unbound",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false);
 const ready=JSON.parse(input.before_files["READINESS.json"]);
 ready.status="PREPARED_INACTIVE_RUNTIME_SOURCE_COMPLETE_PENDING_CONTROLS";
 ready.source_commit=null;ready.source_identity_binding_pending=true;ready.retirement_commit=input.actual_retirement.sha;
 ready.actual_preceding_nine_result=contract.actual_preceding_nine_result;
 ready.runtime_receiving_parent=input.actual_parent.sha;
 ready.namespace_guard_revision="Exact fully qualified selected endpoint or in-namespace bare name";
 ready.blockers=["Fresh Root and independent current controls must bind this corrected actual core.","Root alone must choose the actual activation base and freeze the inactive scope."];
 out["READINESS.json"]=J(ready);
 check("activation-remains-null",ready.activation_base===null&&ready.current_root_control===null&&ready.current_independent_control===null);
 check("no-whole-nine-acceptance",ready.accepted_nine_result===null&&partial.partition.failed.length===1&&partial.partition.unattempted.length===5);
 check("operations-zero",Object.values(input.operations).every(x=>x===0));
 const report={schema:"p196-eight-qualified-print-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",
  checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,boundary_models:models,
  previous_author_checks:{runtime:624,binding:38,historical_and_reconstructed_only:true,coverage_gap:"The original624 checks did not model the namespace-location condition for the fully qualified selected310 print."},
  no_native_failure_of_EIGHT_claimed:true,source_audit_changes:0,python_executions:0,lean_executions:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0};
 if(report.checks_failed)throw Error(JSON.stringify(checks.filter(x=>!x.pass)));
 out["AUTHOR_CHECKS.json"]=J(report);
 out["runtime_namespace_revision/PREPUBLICATION_FINDING.json"]=J({schema:"p196-eight-qualified-print-finding-v1",finding:input.finding,
  all_eight_source_and_audit_identities_unchanged:true,source_rewrite_required:false,native_execution_performed:false,
  qualification:"A genuine static review found an overly restrictive controller preflight, not an invalid source theorem or a measured EIGHT native failure."});
 out["runtime_namespace_revision/REVISION_DELTA.json"]=J({schema:"p196-eight-qualified-print-delta-v1",
  actual_parent:input.actual_parent,actual_retirement:input.actual_retirement,
  runtime_frame:f,runtime_before:H(old),runtime_after:H(current),
  modified_files:Object.keys(out).filter(n=>n in input.before_files).map(path=>({path,before:input.before_files[path],after:out[path]})),
  mathematical_source_changes:0,audit_changes:0,restorer_changes:0,workflow_changes:0,provider_changes:0,cache_changes:0});
 out["runtime_namespace_revision/REPRODUCTION.json"]=J({schema:"p196-eight-qualified-print-reproduction-v1",status:"PASS",
  current_checks:report.checks_passed,current_failed:0,current_namespace_models:models.length,
  historical_runtime_checks:624,historical_binding_checks:38,
  qualification:"The current namespace checks are fresh. Earlier source/control generation is reproduced only after the exact inverse restores its historical files.",
  python_executions:0,lean_executions:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0});
 return out;
}
