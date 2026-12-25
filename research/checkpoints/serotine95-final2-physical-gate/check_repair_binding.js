function checkFinal2PhysicalRepairBinding(I,U,gitBlob) {
 const rows=[], ck=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)}};
 const old=I.old_controller, cur=I.controller, os=I.old_scope, ns=I.scope, om=I.old_manifest, nm=I.manifest;
 const before='SOURCE_PACKET_COMMIT="'+os.source_commit+'"',after='SOURCE_PACKET_COMMIT="'+ns.source_commit+'"';
 ck("controller.baseline_identity",eq(pin(old),{bytes:76432,sha256:"800c0da5526e8f63e7c5466fd62ce14450853de99107761cc149b6b98fa9ef89",git_blob_sha1:"34cdceebdd6d197cb89e0403fa5e65b1cfda4f48"}));
 ck("controller.single_forward",old.split(before).length===2&&old.replace(before,after)===cur);
 ck("controller.single_inverse",cur.split(after).length===2&&cur.replace(after,before)===old);
 ck("controller.constant_only",cur.replace(after,before)===old&&pin(cur).bytes===pin(old).bytes);
 const spans=t=>{const matches=[...t.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(matches.map((m,i)=>[m[1],t.slice(m.index,matches[i+1]?.index??t.length)]));};
 const a=spans(old),b=spans(cur);
 ck("controller.top_level_inventory",eq(Object.keys(a),Object.keys(b)));
 for(const name of Object.keys(a))ck("controller.body."+name,a[name]===b[name],pin(b[name]));
 const methods=t=>{const ms=[...t.matchAll(/^    def ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,ms[i+1]?.index??t.length)]));};
 const ma=methods(a.NativeGate),mb=methods(b.NativeGate);
 ck("native.method_inventory",eq(Object.keys(ma),["__init__","sources","objects","require_integrity","direct_dependencies","stage","execute"]));
 for(const name of Object.keys(ma))ck("native.method."+name,ma[name]===mb[name]);
 ck("native.final_old_file_count",mb.execute.includes('"old_source_object_files_unchanged":14')&&!mb.execute.includes('"old_source_object_files_unchanged":16'));
 ck("workflow.byte_identity",I.workflow===I.old_workflow);
 ck("scope.fixed_counts",eq([ns.new_module_count,ns.new_endpoint_count,ns.new_native_stage_count,ns.old_module_count],[2,2,6,7]));
 ck("scope.unfrozen",ns.status==="UNFROZEN"&&ns.activation_base===null&&ns.root_control_review===null);
 ck("scope.no_acceptance",ns.native_acceptance===null&&ns.produced_objects===null);
 ck("scope.no_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>ns[k]===0)&&ns.original_dependency_native_calls===0);
 ck("scope.original_branch",ns.activation_branch==="research/serotine95-mixed-prefix-20261224"&&ns.activation_branch===os.activation_branch);
 ck("scope.snapshot",ns.source_commit===I.source_snapshot&&ns.source_snapshot_commit===I.source_snapshot);
 ck("scope.same_old_modules",eq(ns.selected_old_modules,os.selected_old_modules));
 for(const key of ["alignment_intake_sha256","additional_intakes_sha256","original_two_intake_sha256","full_closure_sha256","final2_original_byte_intake","raw_original_alignment_acceptance_ready","raw_additional_acceptance_ready","local_original_archive_blob_copies_complete","existing_four_archive_blob_copies_complete"])
  ck("scope.old_input."+key,eq(ns[key],os[key]));
 ck("scope.small45_exact",eq(ns.targets[1],os.targets[1]));
 ck("manifest.target_equality",eq(ns.targets,nm.targets));
 ck("manifest.small45_exact",eq(nm.targets[1],om.targets[1]));
 ck("scope.public_type_unchanged",ns.targets[0].public_source_type===os.targets[0].public_source_type);
 ck("scope.imports_unchanged",eq(ns.targets[0].source_imports,os.targets[0].source_imports)&&eq(ns.targets[0].imports,os.targets[0].imports));
 ck("scope.endpoint_unchanged",eq(ns.targets[0].endpoints,os.targets[0].endpoints));
 ck("scope.audit_unchanged",["bytes","sha256","git_blob"].every(k=>ns.targets[0]["audit_"+k]===os.targets[0]["audit_"+k]));
 let forward=I.ready3_controller;
 for(const [i,x]of I.delta.controller_patches.entries()){ck("cumulative.controller.unique."+i,forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}
 ck("cumulative.controller_forward",forward===cur);
 let reverse=cur;for(const x of [...I.delta.controller_patches].reverse())reverse=reverse.split(x.after).join(x.before);
 ck("cumulative.controller_inverse",reverse===I.ready3_controller);
 ck("cumulative.controller_count",I.delta.controller_patch_count===24&&I.delta.controller_patches.length===24);
 let wf=I.ready3_workflow;
 for(const [i,x]of I.delta.workflow_patches.entries()){ck("cumulative.workflow.unique."+i,wf.split(x.before).length-1===x.count);wf=wf.split(x.before).join(x.after);}
 ck("cumulative.workflow_forward",wf===I.workflow);
 let wi=I.workflow;for(const x of [...I.delta.workflow_patches].reverse())wi=wi.split(x.after).join(x.before);
 ck("cumulative.workflow_inverse",wi===I.ready3_workflow);
 ck("cumulative.workflow_count",I.delta.workflow_patch_count===6&&I.delta.workflow_patches.length===6);
 for(let n=0;n<2;n++){
  const t=ns.targets[n],s=I.targets[n].source,audit=I.targets[n].audit,r=I.targets[n].review;
  for(const role of ["source","audit"]){const data=role==="source"?s:audit,pp=pin(data),item=r[role];
   ck("target."+n+"."+role+"_pin",pp.bytes===t[role+"_bytes"]&&pp.sha256===t[role+"_sha256"]&&pp.git_blob_sha1===t[role+"_git_blob"]);
   ck("target."+n+"."+role+"_review_pin",item.bytes===pp.bytes&&item.sha256===pp.sha256&&item.git_blob_sha1===pp.git_blob_sha1);
   ck("target."+n+"."+role+"_review_path",item.path===t[role+"_origin_path"]);
  }
  const declaration="theorem "+t.endpoints[0].split(".").at(-1)+"\n",begin=s.indexOf(declaration)+declaration.length;
  const type=s.slice(begin,s.indexOf(" := by",begin)),ab=audit.indexOf("example\n")+8,at=audit.slice(ab,audit.indexOf(" :=",ab));
  ck("target."+n+".full_type_audit",type.trim()===at.trim());
  ck("target."+n+".status",r.status===t.review.status&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  ck("target."+n+".review_commit",r.reviewed_commit===t.source_origin_commit);
  ck("target."+n+".imports",eq(s.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),t.source_imports));
  ck("target."+n+".queries",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
  if(n===0){
   ck("review.existing_schema",r.schema==="p196-independent-physical-source-api-review-v1"&&t.review.format==="four-eight-physical-reviewed-commit");
   ck("review.no_blocker",eq(r.source_blockers,[])&&r.source_blocker_count===0);
   ck("review.complete_reads",r.source_full_read===true&&r.expanded_audit_full_read===true);
   const tp=pin("\n"+type);
   ck("review.exact_existing_type_digest",r.full_expanded_type.bytes===tp.bytes&&r.full_expanded_type.sha256===tp.sha256&&r.full_expanded_type.equal_to_imported_example===true);
   ck("review.unchanged_original_type",("\n"+type)===I.original_type);
   ck("review.actual_review_bytes",eq(pin(I.targets[n].review_text),{bytes:t.review.bytes,sha256:t.review.sha256,git_blob_sha1:t.review.git_blob}));
  } else {
   ck("review.small45_schema",r.schema==="p196-independent-source-api-review-v1"&&t.review.format==="expanded-reviewed-commit");
   ck("review.small45_full_type",r.full_public_type.trim()===type.trim()&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
   ck("review.small45_pass",eq(r.blockers,[])&&r.checks_failed===0);
  }
 }
 const f=I.failure;
 ck("failure.actual_run",f.run_id===51786566737&&f.job_id===160097955020&&f.head==="765910a742a54eee381c1146457a0306bd2ed3cd");
 ck("failure.no_accepted_objects",f.target_objects&&Object.values(f.target_objects).every(x=>x===null)&&eq(f.accepted_new_targets,[]));
 ck("failure.small45_unattempted",f.second_target_status==="UNATTEMPTED");
 ck("failure.not_resolved_by_source",ns.source_repair.heartbeat_resolution_verified===false&&I.readiness.heartbeat_resolution_verified===false);
 ck("preparation.no_native",I.readiness.new_native_calls===0&&I.readiness.old_native_calls===0&&I.readiness.original_payload_downloads===0);
 ck("preparation.archives_preserved",I.original_archives.length===5&&I.original_archives.every(x=>/^[0-9a-f]{40}$/.test(x.sha)&&x.size>0));
 const failed=rows.filter(x=>x.status!=="PASS");
 return {schema:"p196-final2-physical-repair-binding-static-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:rows.length-failed.length,checks_failed:failed.length,checks:rows,protected_top_level:Object.keys(a),native_methods:Object.keys(ma),native_executions:0,artifact_payload_downloads:0,original_validator_invocations:0};
}
