function verifySeamHeadsNative(x,H,G){
 const checks=[],C=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});},canon=v=>JSON.stringify(H.canon(v)),eq=(id,a,b)=>C(id,canon(a)===canon(b)),json=k=>JSON.parse(x[k].text);
 for(const [k,v]of Object.entries(x)){if(v&&typeof v.text==="string"&&v.pin){const p=G.textPin(v.text);for(const f of ["git_blob","sha256","bytes"])eq("full_identity."+k+"."+f,p[f],v.pin[f]);}}
 const cfg=json("config_file"),o=json("outer_file"),old=json("baseline_outer"),fp=json("frozen_plan"),fr=json("freeze"),ad=json("actual_admission"),ia=json("input_admission"),map=json("input_map"),req=json("required101"),ip=json("input_plan"),ir=json("input_receipt"),part=json("parts"),pack=json("pack_receipt"),api=json("api_file"),inv=json("inverse_file"),srcapi=json("source_API"),runtime=json("runtime_bindings_file"),changed=json("source_changed"),stage=json("staging"),baseparts=json("base_parts");
 const inputContract={pairs:624,source_plan_sha256:x.input_plan.pin.sha256,intake_receipt_sha256:x.input_receipt.pin.sha256,modules_sha256:x.input_map.pin.sha256};
 const expected=["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"];
 eq("scope.target_order",o.proof.target_order,expected);eq("scope.source_order",fp.target_order,expected);eq("scope.endpoint_counts",o.proof.endpoint_counts,[3,3]);eq("scope.source_endpoint_counts",Object.values(fp.modules).map(m=>m.endpoints.length),[3,3]);
 eq("scope.new_targets",o.proof.target_count,2);eq("scope.new_endpoints",o.proof.endpoint_count,6);eq("scope.accepted_input",o.accepted_input,inputContract);eq("scope.frozen_input",fp.native_input,inputContract);eq("scope.freeze_input",fr.actual_input,inputContract);
 eq("scope.source_root",o.scope.actual_source_semantic_review,x.actual_admission.pin);eq("scope.input_root",o.scope.actual_input_root_acceptance,x.input_admission.pin);eq("scope.source_plan",o.proof.plan_sha256,x.frozen_plan.pin.sha256);eq("scope.source_plan_bytes",o.proof.plan_bytes,x.frozen_plan.pin.bytes);eq("scope.source_commit",o.proof.source_commit,fr.source_commit);eq("scope.source_tree",o.proof.source_tree,fr.source_tree);
 eq("scope.source_bundle_sha",o.proof.source_bundle.sha256,fr.bundle.sha256);eq("scope.source_bundle_bytes",o.proof.source_bundle.bytes,fr.bundle.bytes);eq("scope.source_bundle_git",o.scope.source_bundle_only.git_blob,ad.bundle.git_blob_sha);eq("scope.bundle_base",o.proof.base_commit,fr.bundle_base);
 C("scope.no_new_result",o.scope.native_context===null&&o.scope.actual_native_result===null&&o.scope.new_targets_verified===0&&o.scope.new_gate_invoked===false);
 C("scope.no_accepted_reproof",o.scope.accepted_sources_recompiled===false&&o.scope.accepted_objects_replayed===false&&o.scope.no_source_proof_replay_or_companion_targets===true);
 C("scope.root_source_only",/SOURCE_ONLY/.test(ad.status)&&ad.custody.source_only===true&&ad.custody.native_result===null);
 eq("scope.fixed_parent",cfg.parent,"ef0f87bb91743cce48b4d7b63d004c5af29498aa");
 eq("scope.actual_input_count",Object.keys(map).length,624);eq("scope.admitted_map",ia.actual.map,x.input_map.pin);eq("scope.admitted_receipt",ia.actual.receipt,x.input_receipt.pin);eq("scope.admitted_input_plan",ia.actual.plan,x.input_plan.pin);
 C("scope.Crop_context_only",o.scope.Crop_context_only===true&&!("P196.NeutralNineCap.EightBulkLeftBoundaryCropClock" in req.records)&&("P196.NeutralNineCap.EightBulkLeftBoundaryCropClock" in map));
 eq("scope.required_count",Object.keys(req.records).length,101);eq("scope.required_declared",req.record_count,101);eq("scope.logical_closure",o.scope.logical_closure_including_targets,103);
 eq("scope.required_plan_names",[...fp.seam_heads_left624_staging.accepted_dependency_names].sort(),Object.keys(req.records).sort());
 for(const n of expected)C("input.target_absent."+n,!(n in map));
 for(const [n,r]of Object.entries(map)){C("input.record_source_object."+n,typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256));C("input.record_imports."+n,Array.isArray(r.imports));}
 for(const [n,r]of Object.entries(req.records)){eq("required.complete_record."+n,r,map[n]);for(const dep of r.imports.filter(z=>z.startsWith("P196.")))C("required.import_closed."+n+"."+dep,dep in req.records);}
 const visiting=new Set(),closed=new Set();function dfs(n){if(closed.has(n))return;if(visiting.has(n))throw Error("cyclic source dependency "+n);visiting.add(n);const r=fp.modules[n]||map[n];if(!r)throw Error("missing source dependency "+n);for(const d of r.imports.filter(z=>z.startsWith("P196.")))dfs(d);visiting.delete(n);closed.add(n);}
 expected.forEach(dfs);eq("required.independent_complete_cone",[...closed].filter(n=>!expected.includes(n)).sort(),Object.keys(req.records).sort());
 const left="P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts";eq("input.LEFT_full_admitted_record",map[left],ia.actual.added_record);eq("input.LEFT_root",ia.actual.accepted_theorem_root,x.left_acceptance.pin);
 eq("input.LEFT_dependency",req.records[left],map[left]);eq("input.passed_prefix_status",ip.status,"ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN");
 eq("input.plan_validator_path",fp.intake_path,ip.intake_path);eq("input.plan_validator_digest",fp.intake_sha256,x.input_validator.pin.sha256);
 for(const k of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])eq("input.exact_parent_interface."+k,fp[k],ip[k]);
 const sourceBodies=[x.source_first,x.source_second];
 for(let i=0;i<2;i++){
  const src=sourceBodies[i],m=fp.modules[expected[i]],a=srcapi.modules[i];
  eq("source.module."+i,a.module,m.module);eq("source.hash."+i,src.pin.sha256,m.sha256);eq("source.length."+i,src.pin.bytes,m.bytes);eq("source.imports."+i,a.imports,m.imports);eq("source.options."+i,a.options,m.options);eq("source.endpoint_order."+i,a.printed_endpoints,m.endpoints);
  C("source.no_forbidden_token."+i,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src.text));
  eq("source.public_types."+i,a.public_types.length,3);
  for(const d of a.declarations){eq("source.decl_header."+i+"."+d.name,src.text.slice(d.start_utf16,d.type_end_utf16),d.header);eq("source.decl_body."+i+"."+d.name,src.text.slice(d.start_utf16,d.end_utf16),d.definition);eq("source.decl_header_pin."+i+"."+d.name,G.textPin(d.header),d.header_pin);eq("source.decl_body_pin."+i+"."+d.name,G.textPin(d.definition),d.definition_pin);}
  for(const t of a.public_types){C("source.type_complete."+i+"."+t.name,a.printed_endpoints.includes(t.name)&&t.start_utf16<=t.type_end_utf16&&t.type_end_utf16<=t.end_utf16);eq("source.exact_public_type."+i+"."+t.name,src.text.slice(t.start_utf16,t.type_end_utf16),t.type);}
 }
 eq("source.same_cohort_edge",fp.modules[expected[1]].imports,[expected[0]]);eq("source.first_input_import",fp.modules[expected[0]].imports,[left]);
 for(const [name,record] of Object.entries(req.records))eq("source.staging_full_dependency."+name,stage.accepted_dependency_bindings[name],record);
 eq("source.staging_required_count",stage.accepted_dependency_count,101);eq("source.staging_map",fp.seam_heads_left624_staging.accepted_dependency_modules_sha256,x.input_map.pin.sha256);
 for(const [name,pin]of [["intake_after_scalar_moving622_v1.py",x.input_validator.pin],["intake_after_scalar_moving622_c458_history.py",x.c458.pin]]){
  const path="research/ci/e8_prefix_certificate_recovery/"+name;
  const c=changed.files.find(z=>z.path===path),s=fp.support_files.find(z=>z.path===path);
  C("source.validator_changed_record."+name,!!c);if(c){eq("source.validator_changed_sha."+name,c.sha256,pin.sha256);eq("source.validator_changed_bytes."+name,c.bytes,pin.bytes);}
  C("source.validator_support_record."+name,!!s);if(s){eq("source.validator_support_sha."+name,s.sha256,pin.sha256);eq("source.validator_support_bytes."+name,s.bytes,pin.bytes);}
 }
 C("source.adjacent_loader_preserved",x.input_validator.text.includes("intake_after_scalar_moving622_c458_history.py")&&x.input_validator.text.includes(x.c458.pin.sha256));
 eq("source.gate_bytes",fp.runner_sha256,x.gate.pin.sha256);eq("source.utility_bytes",fp.utility_sha256,x.utility.pin.sha256);
 eq("resource.complete_limits",o.limits,old.limits);eq("resource.runtime_artifact",o.runtime_artifact,old.runtime_artifact);
 for(const k of ["base_commit","checker_sha256","checker_source_commit","compiler_sha256","controller_sha256","utility_sha256"])eq("resource.fixed_proof."+k,o.proof[k],old.proof[k]);
 for(const role of ["wrapper","packer","assembler","transport","workflow"]){
  const oldKey={wrapper:"baseline_wrapper",packer:"packer",assembler:"assembler",transport:"baseline_transport",workflow:"baseline_workflow"}[role],newKey={wrapper:"wrapper_file",packer:"packer_file",assembler:"assembler_file",transport:"transport",workflow:"workflow_file"}[role];
  eq("inverse.before_pin."+role,inv[role].before,x[oldKey].pin);eq("inverse.after_pin."+role,inv[role].after,x[newKey].pin);
  let text=x[oldKey].text;
  for(const g of inv[role].groups){eq("inverse.forward_occurrences."+role+"."+g.name,text.split(g.before).length-1,g.occurrences);text=text.split(g.before).join(g.after);}
  eq("inverse.whole_forward."+role,text,x[newKey].text);
  for(const g of [...inv[role].groups].reverse()){eq("inverse.reverse_occurrences."+role+"."+g.name,text.split(g.after).length-1,g.occurrences);text=text.split(g.after).join(g.before);}
  eq("inverse.whole_reverse."+role,text,x[oldKey].text);
 }
 function at(v,path){return path.split(".").reduce((o,k)=>o?.[k],v);}
 function set(v,path,val,exist=true){const p=path.split("."),key=p.pop(),obj=p.reduce((o,k)=>o[k],v);if(exist)obj[key]=val;else delete obj[key];}
 let j=JSON.parse(x.baseline_outer.text);
 for(const g of inv.outer.groups){eq("inverse.JSON.before."+g.path,at(j,g.path),g.before);set(j,g.path,g.after);}
 eq("inverse.JSON.complete_forward",j,o);eq("inverse.JSON.forward_bytes",JSON.stringify(j,null,2)+"\n",x.outer_file.text);
 for(const g of [...inv.outer.groups].reverse()){eq("inverse.JSON.after."+g.path,at(j,g.path),g.after);set(j,g.path,g.before,g.before_exists);}
 eq("inverse.JSON.complete_reverse",j,old);eq("inverse.JSON.reverse_bytes",JSON.stringify(j,null,2)+"\n",x.baseline_outer.text);
 let top=0,unchanged=0;
 const roleSources={wrapper:[x.baseline_wrapper,x.wrapper_file],packer:[x.packer,x.packer_file],assembler:[x.assembler,x.assembler_file],transport:[x.baseline_transport,x.transport],diagnostic:[x.diagnostic,x.diagnostic]};
 for(const c of api.controls){for(const d of c.definitions){
  if(d.indent===0){top++;if(d.body_unchanged)unchanged++;}
  eq("API.header_unchanged."+c.role+"."+d.name,d.before.header,d.after.header);
  for(const [side,src]of [["before",roleSources[c.role][0]],["after",roleSources[c.role][1]]]){
   const v=d[side];C("API.span_containment."+c.role+"."+side+"."+d.name,Number.isInteger(v.start_utf16)&&v.start_utf16<=v.header_end_utf16&&v.header_end_utf16<=v.definition_end_utf16);
   eq("API.header_slice."+c.role+"."+side+"."+d.name,src.text.slice(v.start_utf16,v.header_end_utf16),v.header);
   eq("API.definition_slice."+c.role+"."+side+"."+d.name,src.text.slice(v.start_utf16,v.definition_end_utf16),v.definition);
   eq("API.header_pin."+c.role+"."+side+"."+d.name,G.textPin(v.header),v.header_pin);eq("API.definition_pin."+c.role+"."+side+"."+d.name,G.textPin(v.definition),v.definition_pin);
   C("API.signature_colon."+c.role+"."+side+"."+d.name,v.header.endsWith(":")&&v.definition.startsWith(v.header));
  }
  eq("API.body_status."+c.role+"."+d.name,d.body_unchanged,d.before.definition===d.after.definition);
 }}
 eq("API.top_level_count",top,65);eq("API.complete_unchanged_count",unchanged,61);eq("API.changed_functions",api.top_level_function_changes,["wrapper.common","wrapper.restore","wrapper.package","assembler.main"]);
 eq("API.inline_alarm_signature",api.controls.find(z=>z.role==="wrapper").definitions.find(z=>z.name==="alarm").after.header,'def alarm(signum, frame):');
 C("wrapper.exact_current_transport_pin",x.wrapper_file.text.includes('assert b["sha256"] == "'+x.transport.pin.sha256+'"'));
 C("packer.exact_frozen_result_validator",x.packer_file.text.includes('RESULT_INTAKE = "'+fp.required_result_intake.sha256+'"'));
 eq("packer.outer_digest",o.helpers.packer.sha256,x.packer_file.pin.sha256);
 C("wrapper.exact_current_packer_pin",x.wrapper_file.text.includes('assert helper["sha256"] == "'+x.packer_file.pin.sha256+'"'));
 C("workflow.exact_current_packer_pin",x.workflow_file.text.includes(x.packer_file.pin.sha256));
 eq("wrapper.transport_outer_pin",o.helpers.content_transport.sha256,x.transport.pin.sha256);eq("wrapper.selected_validator",o.proof.intake_sha256,x.input_validator.pin.sha256);
 for(const exact of ['os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert not out.exists()','master["completed_targets"] == proof["target_order"]','recovered = helper.recovered(accepted,input_plan,utility)','set(recovered["modules"]).isdisjoint(proof_plan["modules"])'])C("wrapper.guard."+exact,x.wrapper_file.text.includes(exact));
 for(const forbidden of ["484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2","EightCarry08AfterTail623Intake01","17990293410"])C("current.no_stale_binding."+forbidden,!x.wrapper_file.text.includes(forbidden)&&!x.workflow_file.text.includes(forbidden)&&!x.assembler_file.text.includes(forbidden));
 C("transport.exact_validator",x.transport.text.includes(x.input_validator.pin.sha256));eq("transport.selected_existing_helper",x.transport.pin.git_blob,"6c2687255db826d7738b0284360124805c1c6b29");
 eq("parts.count",part.parts.length,66);C("parts.no_created_whole",part.original_member_git_blob_created===false);eq("parts.archive_sha",part.original_member_sha256,o.intake_transport.delta_archive.sha256);eq("parts.archive_size",part.original_member_bytes,o.intake_transport.delta_archive.bytes);eq("parts.pack_sha",pack.delta_archive_sha256,part.original_member_sha256);
 let offset=0;for(let i=0;i<part.parts.length;i++){const p=part.parts[i];eq("parts.offset."+i,p.offset,offset);C("parts.identity."+i,/^[0-9a-f]{40}$/.test(p.git_blob_sha)&&/^[0-9a-f]{64}$/.test(p.sha256));C("parts.safe_fixed_path."+i,p.path.endsWith("/part-"+String(i).padStart(3,"0")+".bin")&&!p.path.includes(".."));offset+=p.bytes;}eq("parts.total",offset,part.original_member_bytes);
 eq("base_parts.count",baseparts.parts.length,13);eq("base_parts.total",baseparts.parts.reduce((s,p)=>s+p.bytes,0),baseparts.archive_bytes);eq("base_parts.archive_sha",baseparts.archive_sha256,o.intake_transport.archive.sha256);
 eq("workflow.runtime_count",runtime.rows.length,96);eq("workflow.unique_paths",new Set(runtime.rows.map(r=>r.path)).size,96);
 for(const row of runtime.rows){C("workflow.sparse_consumer."+row.path,x.workflow_file.text.includes("            /"+row.path+"\n"));C("workflow.runtime_pin."+row.path,/^[0-9a-f]{40}$/.test(row.pin.git_blob)&&/^[0-9a-f]{64}$/.test(row.pin.sha256)&&Number.isSafeInteger(row.pin.bytes));}
 C("workflow.first_branch",x.workflow_file.text.includes("branches: ["+cfg.branch+"]"));C("workflow.wrapper_exact_guard",x.workflow_file.text.includes(x.wrapper_file.pin.sha256)&&x.workflow_file.text.includes(String(x.wrapper_file.pin.bytes)));C("workflow.outer_exact_guard",x.workflow_file.text.includes(x.outer_file.pin.sha256));
 C("workflow.no_uncreated_zip_checkout",!runtime.rows.some(r=>r.path===part.original_member_path));C("workflow.direct_bundle_alias",runtime.rows.some(r=>r.path===o.proof.source_bundle.path&&r.pin.git_blob===ad.bundle.git_blob_sha));
 C("baseline.actual_head_in_saved_log",x.baseline_saved_log.text.includes(cfg.executed_baseline.commit));C("baseline.actual_strict_failure",x.baseline_saved_log.text.includes('"stage": "strict-build-0"')&&x.baseline_saved_log.text.includes('"exit_code": 1'));
 eq("baseline.current_commit_tree",x.baseline_commit_value.tree.sha,cfg.executed_baseline.tree);
 for(const [prefix,b]of [["baseline",x.baseline_bindings_value],["base_root153",x.base_bindings_value]]){for(const [path,n]of Object.entries(b.nodes)){C("canonical."+prefix+"."+path,n.complete_metadata.truncated===false);eq("canonical.hash."+prefix+"."+path,G.treeHash(n.complete_metadata.tree),n.sha);}}
 C("root.source_original_whole_closed",json("source_whole").failures.length===0&&json("source_whole").entries.length===380);
 C("root.input_original_whole_closed",json("input_whole").failures.length===0&&json("input_whole").entries.length===150);
 const failed=checks.filter(c=>!c.pass);return{schema:"p196.e8-seam-heads-left624-native01-author-static-checks.v1",status:failed.length?"BLOCKED":"PASS",checks,check_count:checks.length,passed:checks.length-failed.length,failed,compiler_calls:0,checker_calls:0,runtime_actions:0,original_acquisitions:0,opaque_body_reads:0,ref_writes:0};
}
