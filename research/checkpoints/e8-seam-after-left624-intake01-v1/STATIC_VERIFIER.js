function VerifySeamIntake(V,B,H,G,decls){
  const results=[],canon=x=>JSON.stringify(H.canon(x)),check=(id,ok,details)=>{results.push({id,pass:!!ok,...(details===undefined?{}:{details})});},eq=(id,a,b)=>check(id,canon(a)===canon(b));
  const raw=role=>B[V.files[role].git_blob].text,js=role=>JSON.parse(raw(role));
  for(const [role,p]of Object.entries(V.files)){const q=G.textPin(raw(role));eq("identity."+role,{git_blob:q.git_blob,sha256:q.sha256,bytes:q.bytes},{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});}
  const I=js("build_input"),inv=js("inverse"),api=js("api"),runtime=js("runtime_evidence"),baseline=js("baseline_evidence"),scope=js("scope");
  const w=raw("wrapper"),wf=raw("workflow"),out=js("outer_plan"),rp=js("result_plan"),oldout=js("baseline_outer"),oldrp=js("baseline_result");
  for(const d of inv.text_derivations){
    let s=B[d.before.git_blob].text;
    eq("inverse."+d.role+".start",G.textPin(s),d.before);
    for(let gi=0;gi<d.groups.length;gi++){
      const g=d.groups[gi],count=s.split(g.old).length-1;
      check("inverse."+d.role+"."+gi+".occurrences",count===g.occurrences&&g.positions.length===count);
      for(let j=0;j<g.positions.length;j++){const p=g.positions[j];check("inverse."+d.role+"."+gi+".span."+j,s.slice(p.old_start_utf16,p.old_start_utf16+g.old.length)===g.old);}
      s=s.split(g.old).join(g.new);
    }
    eq("inverse."+d.role+".forward",G.textPin(s),d.after);
    for(const g of d.groups.slice().reverse())for(const p of g.positions.slice().reverse()){
      check("inverse."+d.role+".reverse."+g.label+"."+p.new_start_utf16,s.slice(p.new_start_utf16,p.new_start_utf16+g.new.length)===g.new);
      s=s.slice(0,p.new_start_utf16)+g.old+s.slice(p.new_start_utf16+g.new.length);
    }
    check("inverse."+d.role+".whole_reverse",s===B[d.before.git_blob].text);
  }
  for(const d of inv.json_derivations){
    const before=JSON.parse(B[d.before.git_blob].text),after=JSON.parse(B[d.after.git_blob].text),f=JSON.parse(JSON.stringify(before)),r=JSON.parse(JSON.stringify(after));
    for(const g of d.groups){eq("json."+d.role+"."+g.root+".old",f[g.root],g.old);f[g.root]=g.new;eq("json."+d.role+"."+g.root+".new",r[g.root],g.new);r[g.root]=g.old;}
    eq("json."+d.role+".whole_forward",f,after);eq("json."+d.role+".whole_reverse",r,before);
  }
  const parseConst=name=>{
    const line=w.split("\n").filter(l=>l.startsWith(name+" = "));
    if(line.length!==1)throw Error("constant unavailable "+name);
    let s=line[0].slice(name.length+3),t="",q=null,esc=false;
    for(let i=0;i<s.length;i++){
      const c=s[i];if(q){t+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;continue;}
      if(c==='"'||c==="'"){q=c;t+=c;continue;}
      const m=/^(True|False|None)\b/.exec(s.slice(i));if(m){t+=({True:"true",False:"false",None:"null"})[m[1]];i+=m[1].length-1;}else t+=c;
    }
    return JSON.parse(t);
  };
  const root=js("root_seam"),left=js("root_left"),source=js("source_plan"),master=js("original_master"),map=js("left_map"),receipt=js("left_receipt"),required=js("required101"),native=js("original_transport");
  const constants={REPO:I.repository,BRANCH:I.branch,WORKFLOW:I.workflow,SCHEMA:out.schema,SOURCE:I.current_source.commit,SOURCE_TREE:I.current_source.tree,SOURCE_PLAN_PATH:I.current_source.plan_path,SOURCE_PLAN_SHA:I.files.source_plan.sha256,SOURCE_PLAN_BYTES:I.files.source_plan.bytes,BUNDLE_SHA:I.current_source.bundle.sha256,BUNDLE_BYTES:I.current_source.bundle.bytes,PARENT:source.native_input,PARENT_INTAKE:I.files.current_intake.sha256,RESULT_INTAKE:I.files.current_intake.sha256,CURRENT_RESULT_INTAKE:I.files.current_intake.sha256,INPUT_TRANSPORT:I.files.transport.sha256,OUTPUT_TRANSPORT:I.files.transport.sha256,HELPERS:out.helpers,APPROVALS:out.approvals,SOURCE_BINDING:out.source,ORIGINAL_INTAKE:out.original_intake,EXPECTED_RESULT:out.expected_result,RESULT_ARTIFACT:out.artifacts.original_result,ARTIFACTS:{base:out.artifacts.base,delta:out.artifacts.delta},TARGET_ORDER:source.target_order,ACCEPTED_TARGET_ORDER:[root.module],TARGET_COUNTS:source.target_counts,PARENT_ANCESTRY:receipt.ancestry,ORIGINAL_RESULT_FILE:out.artifacts.original_result.file,LIMITS:out.limits};
  for(const [key,value]of Object.entries(constants))eq("constant."+key,parseConst(key),value);
  eq("outer.keys",Object.keys(out).sort(),Object.keys(oldout).sort());
  eq("outer.limit_identity",out.limits,oldout.limits);eq("result.limits",rp.limits,oldrp.limits);eq("result.runtime",rp.runtime,oldrp.runtime);eq("result.storage",rp.storage,oldrp.storage);
  eq("result.complete_original_transport",rp.transport_artifact,native);
  check("result.prefix_one_module",rp.transport_artifact.accepted_target_order.length===1&&root.accepted_module_count===1);
  check("result.three_endpoints",root.accepted_endpoint_count===3&&root.endpoints.length===3&&out.expected_result.accepted_endpoint_count===3);
  check("result.original_failed_master",master.status==="failed"&&rp.transport_artifact.master_status==="failed");
  eq("result.original_passed_prefix",master.completed_targets,[root.module]);
  eq("result.original_target_order",source.target_order,[root.module,"P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]);
  eq("result.original_counts",source.target_counts,{modules:2,restoration_modules:0,new_proof_modules:2,literal_data_modules:0,printed_endpoints:6,restored_endpoints:0,new_endpoints:6});
  check("result.no_prior_proof_reexecution",master.existing_pairs_compilation===false&&master.existing_pairs_replay===false);
  eq("result.original_compiler",master.compiler_sha256,rp.runtime.compiler_sha256);eq("result.original_checker",master.checker_sha256,rp.runtime.checker_sha256);
  eq("result.original_source_plan_runtime",source.runtime,rp.runtime);
  eq("result.original_required_intake",source.required_result_intake,{path:rp.intake_path,sha256:I.files.current_intake.sha256,bytes:I.files.current_intake.bytes});
  eq("result.no_source_plan_edits",I.files.source_plan,root.original_source_plan);
  eq("result.original_parent",master.native_input_contract,I.actual_parent);
  check("result.parent_actual624",Object.keys(map).length===624&&receipt.pairs===624&&left.actual.count===624);
  check("result.result625_only_expected",rp.transport_artifact.accepted_pair_count===625&&out.expected_result.pairs===625&&scope.expectation.actual_output.modules===null);
  eq("result.excluded_failed_heads",out.expected_result.excluded_target_order,source.target_order.slice(1));
  check("result.failed_heads_original_receipt",js("failed_heads_receipt").status==="failed"&&raw("wrapper").includes(I.failed_heads_receipt.sha256));
  check("result.no_unaccepted_objects",canon(out.expected_result.unaccepted_objects)==="{}");
  for(const [name,record]of Object.entries(map))eq("actual624.complete-record."+name,master.verified_import_bindings[name],record);
  check("required101.count",required.record_count===101&&Object.keys(required.records).length===101&&required.topological_order.length===101&&new Set(required.topological_order).size===101);
  for(const [name,record]of Object.entries(required.records)){
    eq("required101.record."+name,map[name],record);
    for(const dep of record.imports)if(required.records[dep])check("required101.order."+name+"<-"+dep,required.topological_order.indexOf(dep)<required.topological_order.indexOf(name));
    else check("required101.external."+name+"<-"+dep,!dep.startsWith("P196."));
  }
  check("required101.LEFT_present",Object.hasOwn(required.records,"P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts"));
  check("required101.Crop_context_only",source.seam_heads_left624_staging.accepted_crop_count===0&&source.seam_heads_left624_staging.accepted_LEFT_count===1&&source.seam_heads_left624_staging.original_dependency_count===100);
  eq("required101.source_plan_exact_set",source.seam_heads_left624_staging.accepted_dependency_names.slice().sort(),Object.keys(required.records).sort());
  check("parent.ancestry",receipt.ancestry.serial_native_edges===2&&receipt.ancestry.maximum_effective_ancestry_depth===18);
  check("output.ancestry_literal",w.includes('ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19'));
  check("parent.ancestry_literal",w.includes('actual["forest_ancestry"]["serial_native_edges"] == 2')&&w.includes('actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18'));
  check("output.complete_record_equality",w.includes('all(modules[name] == item for name, item in old_modules.items())'));
  check("output.no_proof_activity",w.includes('rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0'));
  check("output.zero_new_theorems",w.includes('rec["new_mathematical_results_in_this_intake"] == 0'));
  check("output.source_object_receipt_triple",w.includes('core["source_sha256"] == accepted["source_sha256"]')&&w.includes('core["object_sha256"] == accepted["object_sha256"]')&&w.includes('core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"]'));
  for(const x of api.complete_declarations){
    const s=B[x.source.git_blob].text;
    check("api.range."+x.role+"."+x.qualified_name,0<=x.start_utf16&&x.start_utf16<x.header_end_utf16&&x.header_end_utf16<=x.end_utf16&&x.end_utf16<=s.length);
    check("api.text."+x.role+"."+x.qualified_name,s.slice(x.start_utf16,x.end_utf16)===x.text&&s.slice(x.start_utf16,x.header_end_utf16)===x.header);
    eq("api.body_pin."+x.role+"."+x.qualified_name,G.textPin(x.text),x.text_pin);
    eq("api.header_pin."+x.role+"."+x.qualified_name,G.textPin(x.header),x.header_pin);
    const found=decls(s).find(d=>d.start_utf16===x.start_utf16);
    check("api.signature_boundary."+x.role+"."+x.qualified_name,!!found&&found.header_end_utf16===x.header_end_utf16&&found.end_utf16===x.end_utf16);
  }
  check("api.current166",api.complete_declarations.length===166);
  check("api.all42_signatures_unchanged",api.function_comparison.length===42&&api.function_comparison.every(x=>x.header_unchanged));
  check("api.31_complete_bodies_unchanged",api.function_comparison.filter(x=>x.complete_body_unchanged).length===31);
  for(const x of api.function_comparison){
    const before=api.baseline_changed_control_declarations.find(d=>d.qualified_name===x.name&&((x.role==="wrapper"&&d.role==="baseline_wrapper")||(x.role==="original_result_assembler"&&d.role==="baseline_assembler")||(x.role==="parent_parts_assembler"&&d.role==="baseline_parent_assembler")));
    const after=api.complete_declarations.find(d=>d.role===x.role&&d.qualified_name===x.name);
    check("api.comparison."+x.role+"."+x.name,!!before&&!!after&&before.header===after.header&&(before.text===after.text)===x.complete_body_unchanged);
  }
  check("api.obj_exact_one_line",api.complete_declarations.filter(x=>x.name==="obj").every(x=>x.header==="def obj(h):"));
  check("api.root_full_adapter",w.includes(api.root_schema_adapter.current));
  check("api.audit_type_qualification",root.source_type_audit_qualification.includes("prints axioms")&&root.endpoints.every(x=>x.type&&x.type_pin));
  eq("scope.fixed_parent",runtime.fixed_parent,I.fixed_parent);
  check("scope.no_actual_map",Object.values(scope.expectation.actual_output).every(x=>x===null));
  check("scope.no_cache_derivative",I.performance.LEFT_profile_added===false&&I.performance.Carry279f_substituted===false&&I.performance.runtime_success==="UNMEASURED");
  const currentIntake=raw("current_intake"),transport=raw("transport");
  check("helpers.current_df79_exact",G.textPin(currentIntake).git_blob==="df79cd16ec1e326832c9e4a311bfd2c4f0b54cce");
  check("helpers.historical_c458_exact",G.textPin(raw("historical_c458")).git_blob==="c45838dcea434ff52728e78acfd5a5039999550d");
  check("helpers.transport6c_exact",G.textPin(transport).git_blob==="6c2687255db826d7738b0284360124805c1c6b29");
  check("helpers.transport_validates_df79",transport.includes(I.files.current_intake.sha256));
  check("helpers.recovery_dispatch_qualification",currentIntake.includes('old_plan["intake_sha256"] != HISTORICAL_AFTER622_SHA')&&js("left_plan").intake_sha256===I.files.current_intake.sha256);
  eq("helpers.input_output_same_transport",{sha256:out.helpers.delta_content.sha256,bytes:out.helpers.delta_content.bytes},{sha256:out.helpers.result_content.sha256,bytes:out.helpers.result_content.bytes});
  check("helpers.adjacent_c458",out.helpers.historical_result_intake.path===I.control_directory+"/intake_after_scalar_moving622_c458_history.py"&&out.helpers.historical_result_intake.sha256===I.files.historical_c458.sha256);
  const sourceManifest=js("native_source_manifest");
  check("helpers.original_adjacent_c458",sourceManifest.delta.changes.some(x=>x.path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"&&x.new_blob===I.files.historical_c458.git_blob));
  eq("helpers.original_bundle",sourceManifest.bundle.sha256,I.current_source.bundle.sha256);
  const prefix="          sparse-checkout: |\n",a=wf.indexOf(prefix),z=wf.indexOf("          sparse-checkout-cone-mode: false",a),paths=wf.slice(a+prefix.length,z).trimEnd().split("\n").map(x=>x.trim().replace(/^\//,""));
  eq("workflow.sparse_actual_paths",paths,runtime.paths);
  check("workflow.128_unique_leaves",paths.length===128&&new Set(paths).size===128);
  check("workflow.fixed_plan_digest",wf.includes(V.files.outer_plan.sha256));
  check("workflow.original_no_retry_field",wf.includes("original_seam_native_retried=False")&&!wf.includes("original_left_native_retried="));
  for(const wanted of ["contents: read","actions: read","cancel-in-progress: false","timeout-minutes: 140","fetch-depth: 0","filter: blob:none","persist-credentials: false","test \"$RECEIPT_OUTCOME\" = success","runtime_downloads=0","proof_actions=0"])check("workflow.guard."+wanted,wf.includes(wanted));
  check("workflow.no_direct_opaque_whole_checkout",!paths.some(x=>x.endsWith("/native_result.zip")||x.endsWith("/intake_delta_content.zip")));
  for(const t of runtime.complete_parent_trees)check("runtime.canonical_node."+t.sha,!t.truncated&&G.treeHash(t.tree)===t.sha);
  const trees=Object.fromEntries(runtime.complete_parent_trees.map(t=>[t.sha,t]));
  for(const row of runtime.inherited){
    let at=I.fixed_parent.tree;const components=row.path.split("/");
    for(let i=0;i<components.length;i++){
      const node=trees[at],edge=node&&node.tree.find(x=>x.path===components[i]);
      check("runtime.edge."+row.path+"."+i,!!edge&&edge.sha===row.chain[i].entry.sha&&row.chain[i].tree===at);
      if(!edge)break;at=edge.sha;
    }
    check("runtime.inherited_pin."+row.path,at===row.entry.sha&&row.entry.type==="blob"&&row.entry.mode==="100644");
  }
  for(const row of runtime.current_additions){check("runtime.new."+row.path,paths.includes(row.path)&&row.type==="blob"&&row.mode==="100644");eq("runtime.new_pin."+row.path,G.textPin(B[row.git_blob].text),{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes});}
  check("runtime.partition",runtime.current_additions.length===14&&runtime.inherited.length===114&&runtime.inherited.filter(x=>x.storage==="OPAQUE_METADATA_ONLY_NO_BODY_GET").length===107);
  const runtimeByPath=Object.fromEntries([...runtime.current_additions.map(x=>[x.path,{sha:x.git_blob,size:x.bytes}]),...runtime.inherited.map(x=>[x.path,x.entry])]);
  const helperBindings=[out.runner,...Object.values(out.helpers),...Object.values(out.approvals),out.original_intake.plan,out.result_intake.plan,{path:out.result_intake.controller_path,sha256:out.result_intake.controller_sha256,bytes:out.result_intake.controller_bytes}];
  for(const x of helperBindings){const row=runtimeByPath[x.path],body=row&&B[row.sha];check("runtime.consumed_ordinary."+x.path,!!body&&G.textPin(body.text).sha256===x.sha256&&row.size===x.bytes);}
  const pp=js("parent_parts"),op=js("original_parts"),bp=js("base_parts_manifest");
  for(const [label,parts,bytes,count]of [["parent",pp.parts,pp.original_member_bytes,66],["original",op.parts,op.archive_bytes,27]]){
    check("parts."+label+".count",parts.length===count);check("parts."+label+".bytes",parts.reduce((n,x)=>n+x.bytes,0)===bytes);
    for(let i=0;i<parts.length;i++){const x=parts[i],row=runtimeByPath[x.path];check("parts."+label+"."+i,x.offset===4194304*i&&x.bytes===Math.min(4194304,bytes-i*4194304)&&!!row&&row.sha===x.git_blob_sha&&row.size===x.bytes&&/^[0-9a-f]{64}$/.test(x.sha256));}
  }
  check("parts.base13",bp.parts.length===13&&bp.parts.reduce((n,x)=>n+x.bytes,0)===50903004);
  bp.parts.forEach((x,i)=>{const row=runtimeByPath["research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/"+x.path];check("parts.base."+i,x.index===i&&!!row&&row.size===x.bytes);});
  const pack=js("parent_pack_receipt");
  eq("parent.pack_tuple",pack.accepted_input,I.actual_parent);eq("parent.parts_tuple",pp.pack_receipt_binding.original_accepted_input_observed,I.actual_parent);
  eq("parent.pack_helper",pack.producer_sha256,I.files.transport.sha256);
  eq("parent.internal_manifest",out.artifacts.delta.manifest_sha256,pack.delta_manifest_sha256);
  check("parent.no_uncreated_whole_get",pp.original_member_git_blob_created===false&&!paths.includes(pp.original_member_path));
  const directory=js("directory"),ob=directory.historical_first_collector_directory_observation;
  check("archive.count_bounds",ob.member_count===1926&&ob.members.length===1926&&ob.unchanged_member_count_cap===10000);
  check("archive.expanded_bounds",ob.expanded_bytes===295737621&&ob.unchanged_total_expanded_cap===536870912);
  check("archive.member_bounds",ob.maximum_regular_member_bytes===39635184&&ob.unchanged_regular_member_cap===67108864);
  const originalDirectory=js("original_publication").archive_directories.find(x=>x.artifact_id===18024723114);
  eq("archive.complete_original_directory",ob,originalDirectory);
  const found=ob.members.filter(x=>x.name==="result_packet/native_result.zip");
  check("archive.one_selected_member",found.length===1&&found[0].bytes===26165913&&found[0].compressed_bytes===25823938&&found[0].crc32===2875293349&&found[0].original_zip_mode==="0o100644");
  for(const t of baseline.complete_tree_records)check("baseline.canonical_node."+t.sha,!t.truncated&&G.treeHash(t.tree)===t.sha);
  for(const row of baseline.complete_selected_bindings){check("baseline.deployed."+row.path,row.entry.type==="blob"&&row.entry.mode==="100644");}
  check("baseline.actual_successful_selection",baseline.selection.commit==="b00ffcc821875b00a5648088d06b40866bfb5f67"&&baseline.selection.run===52199351870&&baseline.selection.status==="success");
  check("actions.no_native_or_original",scope.expectation.accepted_proof_rebuilds===0&&scope.expectation.accepted_proof_replays===0&&scope.expectation.original_requests===0&&scope.expectation.opaque_reads===0&&scope.expectation.reference_writes===0);
  return {schema:"p196.e8-seam-after-left624-intake01-static-checks.v1",status:results.every(x=>x.pass)?"PASS":"FAIL",total:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,checks:results,qualification:"Pure ordinary-source, exact-inverse, metadata, and canonical-tree verification only. No proof/compiler/validator/archive/runtime invocation."};
}