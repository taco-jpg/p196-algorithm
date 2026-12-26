function reviewRepairBase(I,U,P){
 const checks=[],C=(id,ok,detail={})=>{checks.push({id,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(id);};
 const bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s));
 const pin=(s,p,id)=>C(id,bytes(s).length===p.bytes&&hash(s)===p.sha256,{bytes:bytes(s).length,sha256:hash(s)});
 pin(I.old,I.delta.baseline.controller_pin,"actual_original_controller");
 pin(I.current,I.delta.controller.after,"actual_repaired_controller");
 pin(I.oldWorkflow,I.delta.baseline.workflow_pin,"actual_original_workflow");
 pin(I.workflow,I.delta.workflow.after,"actual_repaired_workflow");
 function transform(old,actual,patches,label){
  let cur=old;
  for(const p of patches){const n=cur.split(p.before).length-1;C(label+"_forward_"+p.id,n===p.occurrences,{occurrences:n});cur=cur.split(p.before).join(p.after);}
  C(label+"_whole_forward",cur===actual);
  for(const p of [...patches].reverse()){const n=cur.split(p.after).length-1;C(label+"_inverse_"+p.id,n===p.occurrences,{occurrences:n});cur=cur.split(p.after).join(p.before);}
  C(label+"_whole_inverse",cur===old);
 }
 C("exact_patch_counts",I.delta.controller.patches.length===31&&I.delta.workflow.patches.length===3);
 transform(I.old,I.current,I.delta.controller.patches,"controller");
 transform(I.oldWorkflow,I.workflow,I.delta.workflow.patches,"workflow");
 const old=P(I.old),current=P(I.current),oldBy=Object.fromEntries(old.map(x=>[x.name,x])),curBy=Object.fromEntries(current.map(x=>[x.name,x]));
 C("all_old_regions_retained",old.every(x=>!!curBy[x.name]));
 C("only_new_restorer",current.filter(x=>!oldBy[x.name]).length===1&&!!curBy.restore_accepted_six_zero);
 for(const b of I.functions.regions){
  const before=oldBy[b.name],after=curBy[b.name];
  if(b.before)pin(before.body,b.before,"whole_region_before_"+b.name);
  pin(after.body,b.after,"whole_region_after_"+b.name);
  if(b.byte_identical)C("region_byte_identity_"+b.name,before.body===after.body);
 }
 for(const name of ["native_stage","restore_foundation","observed_axioms","safe_tar","relative"]){
  if(oldBy[name])C("protected_"+name,oldBy[name].body===curBy[name].body);
 }
 const helper=curBy.restore_accepted_six_zero.body;
 C("exact_current_restorer_body",helper.trim()===I.delta.new_helper.body.trim());
 C("original_failure_retained",helper.includes('root["rejected_second_module"]["native_acceptance"] is False')&&helper.includes('review["full_cohort_native_acceptance"] is False'));
 C("one_accepted_module_and_three_receipts",helper.includes('len(custody["modules"])==1')&&helper.includes('["01-compile","01-replay","01-audit"]'));
 C("original_object_exact",helper.includes('"bytes":548056')&&helper.includes("f933748b593ae883d86da02221c6b1e20146ad6ef04d63147ffb4ca76e62c7d5"));
 C("same_original_source_exact",helper.includes('"bytes":9035')&&helper.includes("68e9c2e6c73b6c2018e6eee6eba69ce66641a46d5da573da24b1622ffd93300f"));
 C("all_original_manifest_members_authenticated",helper.includes('set(manifest["files"])==set(bodies)-{"artifact-bindings.json"}')&&helper.includes('sha(bodies[name])==pin["sha256"]'));
 C("real_intake_cross_bound",helper.includes('custody["checks_failed"]==0')&&helper.includes('custody["blockers"]==[]')&&helper.includes('archived=custody["archive"]')&&helper.includes('archived["computed_git_blob"]==arc["git_blob"]'));
 C("trace_and_key_remain_null",helper.includes('spec["trace"] is None')&&helper.includes('spec["canonical_replay_key"] is None'));
 C("read_only_original_objects",helper.includes('dest.chmod(0o444)'));
 C("helper_has_no_native_operation",!/subprocess|native_stage\(|lean4checker|lake build|os\.system/.test(helper));
 C("strict_resource_constants",I.current.includes("CAP=8*1024**3")&&I.current.includes("BUDGET=1200")&&I.current.includes('-DwarningAsError=true'));
 C("one_new_target",I.current.includes('EXPECTED_MODULES=[\n  "P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero"\n]'));
 C("two_old_imports",I.current.includes("EXPECTED_OLD_MODULES=[FOUNDATION,SIX_ZERO]"));
 return {schema:"p196-root-parent-bit-zero-repair-base-control-review-v1",status:"BASE_CONTROL_PASS_ACTUAL_CUSTODY_BINDING_PENDING",checks_passed:checks.length,checks_failed:0,checks,original_controller:I.delta.baseline.controller_pin,repaired_controller:I.delta.controller.after,native_invocations:0,activation_approval:false};
}
