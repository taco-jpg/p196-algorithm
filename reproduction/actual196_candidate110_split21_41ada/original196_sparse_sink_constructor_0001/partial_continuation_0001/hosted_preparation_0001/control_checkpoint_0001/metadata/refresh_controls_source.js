function refreshControls(S,H){
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const p=load(S+":plan"),cp=load(S+":custody_pin");
 const update=(x)=>Object.assign(x,{bytes:cp.bytes,sha256:cp.sha256,git_blob:cp.git_blob});
 for(const key of ["frozen_programs","frozen_files"]){for(const x of p[key])if(x.path==="transport/run_custody.py")update(x);}
 update(p.snapshot_bridge);update(p.publication_adapter);
 const f=p.required_runtime_review_fields;
 f.custody_bytes=cp.bytes;f.custody_git_blob=cp.git_blob;f.custody_sha256=cp.sha256;
 f.frozen_static_file_bytes=p.frozen_files.reduce((n,x)=>n+x.bytes,0);
 f.predecessor_whole_byte_adoption=p.predecessor.whole_byte_adoption;
 f.predecessor_PARTIAL_status_adoption=p.predecessor.PARTIAL_status_adoption;
 f.predecessor_status_from_complete_result=p.predecessor.observed_status;
 f.predecessor_limits=p.predecessor.limits;f.predecessor_counts=p.predecessor.counts;
 f.predecessor_cursors=p.predecessor.cursors;f.predecessor_array_lengths=p.predecessor.array_lengths;
 f.predecessor_seed_slot=p.predecessor.seedSlot;f.predecessor_elapsed_milliseconds=p.predecessor.elapsedMilliseconds;
 f.next_cumulative_limits=p.cumulative_limits;
 store(S+":frozen_programs",p.frozen_programs);store(S+":runtime_fields",f);store(S+":plan",p);store(S+":plan_raw",J(p));
 const pub=load(S+":publication");pub.current_derivative_needed.current_adapter_pin=cp;
 pub.author_metadata_guard_correction="HOSTED-CONTINUATION-A01";
 store(S+":publication",pub);store(S+":publication_raw",J(pub));
 const a=load(S+":activation");a.preparation_plan={path:"continuation_plan.json",...H.describe(J(p))};
 a.gates[4].current.custody=cp;
 store(S+":activation",a);store(S+":activation_raw",J(a));
 const root=load(S+":hosted_reservation_template");root.plan_sha256=H.describe(J(p)).sha256;
 root.continuation_authority.limits=p.cumulative_limits;
 store(S+":hosted_reservation_template",root);store(S+":hosted_reservation_template_raw",J(root));
 store(S+":current_entry_template",root.continuation_authority);store(S+":current_entry_template_raw",J(root.continuation_authority));
 const wf=load(S+":workflow_template_raw").replace("__CONTINUATION_PLAN_SHA256__",root.plan_sha256);
 store(S+":workflow_raw",wf);store(S+":workflow_pin",H.describe(wf));
 const d={plan:{path:"continuation_plan.json",...H.describe(J(p))},
  activation:{path:"activation_contract.json",...H.describe(J(a))},
  publication:{path:"complete_part_publication_contract.json",...H.describe(J(pub))},
  workflow:{path:"workflow.template.yml",...H.describe(wf)},
  Root_template:{path:"templates/Root_continuation_reservation.json",...H.describe(J(root))},
  entry_template:{path:"templates/Root_continuation_binding.json",...H.describe(J(root.continuation_authority))}};
 const r=load(S+":prepared_request");r.programs=p.frozen_programs;r.descriptors=d;
 r.plan_runtime_fields=f;
 r.required_review_fields={...f,continuation_plan_sha256:d.plan.sha256,continuation_plan_bytes:d.plan.bytes,
 continuation_plan_git_blob:d.plan.git_blob,workflow_template_bytes:d.workflow.bytes,
 workflow_template_sha256:d.workflow.sha256,workflow_template_git_blob:d.workflow.git_blob,
 activation_contract_sha256:d.activation.sha256,publication_contract_sha256:d.publication.sha256,
 Root_template_sha256:d.Root_template.sha256,entry_template_sha256:d.entry_template.sha256,
 final_predecessor_binding_pending:p.final_authority_pending,final_cumulative_caps_pending:Object.values(p.cumulative_limits).some(x=>x===null),
 actual_execution_authorized:false};
 r.author_corrections=[load(S+":custody_typed_guard_correction")];
 store(S+":prepared_request",r);store(S+":prepared_request_raw",J(r));store(S+":prepared_descriptors",d);
 return {plan:d.plan,request:H.describe(J(r)),program:cp};
}
