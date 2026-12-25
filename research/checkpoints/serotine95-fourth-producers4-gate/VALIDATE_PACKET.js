function validateFourthProducersPacket(x) {
  const checks=[];
  const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
  const digest=s=>x.sha256(x.utf8(s));
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const hex=(v,n)=>typeof v==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(v);
  const apply=(base,patches,back=false)=>{
    let s=base;
    for(const p of back?[...patches].reverse():patches){
      const a=back?p.after:p.before,b=back?p.before:p.after;
      if(s.split(a).length-1!==p.occurrences)throw Error("literal count "+p.id);
      s=s.split(a).join(b);
    }
    return s;
  };
  add("controller_whole_forward",apply(x.baseline,x.delta.controller_literal_replacements)===x.controller,"Complete counted literal delta.");
  add("controller_whole_inverse",apply(x.controller,x.delta.controller_literal_replacements,true)===x.baseline,"Original 74773 B reconstructed exactly.");
  add("workflow_whole_forward",apply(x.base_workflow,x.delta.workflow_literal_replacements)===x.workflow,"Six exact workflow substitutions.");
  add("workflow_whole_inverse",apply(x.workflow,x.delta.workflow_literal_replacements,true)===x.base_workflow,"Original 2992 B reconstructed exactly.");
  const s=x.scope,g=x.closure,t=s.targets;
  add("unfrozen_fields_genuinely_null",s.status==="UNFROZEN"&&s.source_commit===null&&s.source_snapshot_commit===null&&s.activation_base===null&&s.root_control_review===null&&x.controller.includes("SOURCE_PACKET_COMMIT=None"),"Root freeze and independent control review remain pending.");
  add("four_new_four_endpoints_twelve_stages",t.length===4&&s.new_module_count===4&&s.new_endpoint_count===4&&s.new_native_stage_count===12&&t.every(v=>v.endpoints.length===1),"No canonical target or accepted proof is selected for compilation.");
  add("seven_old_zero_old_native",s.old_module_count===7&&s.selected_old_modules.length===7&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0),s.selected_old_modules);
  add("fixed_module_order",equal(t.map(v=>v.module),x.expected_new_modules),x.expected_new_modules);
  add("scope_manifest_targets_exact",equal(t,x.source_manifest.targets),"All source/audit/review records match.");
  add("scope_manifest_counts",x.source_manifest.new_modules===4&&x.source_manifest.new_endpoints===4&&x.source_manifest.old_modules===7&&x.source_manifest.strict_native_stages===12,"Fixed counts.");
  add("additional_descriptor_hash",s.additional_intakes_sha256===digest(JSON.stringify(x.additional,null,2)+"\n"),s.additional_intakes_sha256);
  add("closure_hash",s.full_closure_sha256===digest(JSON.stringify(g,null,2)+"\n"),s.full_closure_sha256);
  add("graph_scope_exact",equal(g.old_modules,s.selected_old_modules)&&equal(g.new_modules,t.map(v=>v.module))&&equal(g.new_endpoints,t.flatMap(v=>v.endpoints))&&equal(g.project_order,[...g.old_modules,...g.new_modules]),g.project_order);
  const seen=new Set(["Std"]);let graphGood=true;
  for(const m of g.project_order){if(!g.edges[m]||g.edges[m].some(d=>!seen.has(d)))graphGood=false;seen.add(m);}
  add("topological_source_closure",graphGood&&Object.keys(g.edges).length===11,g.edges);
  const reachable=new Set();
  function visit(m){if(reachable.has(m)||m==="Std")return;reachable.add(m);for(const d of g.edges[m]||[])visit(d);}
  for(const m of g.new_modules)visit(m);
  add("minimal_old_closure",g.old_modules.every(m=>reachable.has(m))&&reachable.size===11,"Every restored project module is reachable from a target.");
  add("old_new_disjoint",!g.old_modules.some(m=>g.new_modules.includes(m)),"Pending physical13 stays a fresh target.");
  add("original_descriptors_not_rewritten",equal(x.additional.modules,x.original_descriptors),"Descriptor objects are copied verbatim into the container.");
  add("four_additional_exact_order",x.additional.schema==="p196-r95-four-additional-original-standalone-inputs-v1"&&equal(x.additional.modules.map(d=>d.expected.module),g.old_modules.slice(3)),g.old_modules.slice(3));
  for(let i=0;i<t.length;i++){
    const target=t[i],source=x.sources[i],audit=x.audits[i],rawReview=x.review_texts[i],review=JSON.parse(rawReview),prefix="target_"+(i+1)+"_";
    add(prefix+"source_pin",x.utf8(source).length===target.source_bytes&&digest(source)===target.source_sha256&&hex(target.source_git_blob,40),target.source_origin_commit+":"+target.source_origin_path);
    add(prefix+"audit_pin",x.utf8(audit).length===target.audit_bytes&&digest(audit)===target.audit_sha256&&hex(target.audit_git_blob,40),target.audit_origin_commit+":"+target.audit_origin_path);
    add(prefix+"review_pin",x.utf8(rawReview).length===target.review.bytes&&digest(rawReview)===target.review.sha256&&hex(target.review.git_blob,40),target.review.commit+":"+target.review.path);
    add(prefix+"authentic_review_origin",review.module===target.module&&review.status===target.review.status&&equal(review.blockers,[])&&(review.source_commit??review.reviewed_commit)===target.source_origin_commit,"Existing independent review; no new mathematical review.");
    const legacy=target.review.format==="legacy-source-endpoint",gitKey=legacy?"git_blob":"git_blob_sha1";
    let roleGood=true;
    for(const [role,field] of [["source","source"],["audit",target.review.audit_field]]){
      const item=review[field];
      if(item.bytes!==target[role+"_bytes"]||item.sha256!==target[role+"_sha256"]||item[gitKey]!==target[role+"_git_blob"])roleGood=false;
      if(item.path){
        const path=item.path.startsWith("sources/")?review.packet+"/"+item.path:item.path;
        if(path!==target[role+"_origin_path"])roleGood=false;
      }else{
        const name=role==="source"?target.module.split(".").at(-1)+".lean.txt":"ImportedAudit.lean.txt";
        if(review.schema!=="p196-independent-fourth-pair-physical-source-review-v1"||review.packet+"/sources/"+name!==target[role+"_origin_path"])roleGood=false;
      }
    }
    add(prefix+"review_role_pins_paths",roleGood,"Original role-specific SHA/Git/size/path fields.");
    const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    add(prefix+"imports",equal(imports,target.source_imports)&&equal(imports.filter(m=>m!=="Std"),target.imports)&&equal(g.edges[target.module],imports),imports);
    add(prefix+"query_inventory",equal([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.source_axiom_commands)&&equal([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.endpoints)&&[...audit.matchAll(/^example\b/gm)].length===1,"Source query inventory remains exact, including the classifier's original short query.");
    const tag="theorem "+target.endpoints[0].split(".").at(-1)+"\n",at=source.indexOf(tag),start=at+tag.length,rawType=source.slice(start,source.indexOf(" := by",start));
    const eh=/^example(?=\s|\()/m.exec(audit),es=eh?eh.index+eh[0].length:-1,expanded=es>=0?audit.slice(es,audit.indexOf(" :=",es)):"";
    add(prefix+"full_expanded_header_exact",at>=0&&!!eh&&rawType.trim()===expanded.trim()&&target.public_source_type===tag+rawType,"Complete type equality after edge whitespace only; no weaker normalized-only comparison.");
    const format=target.review.format;
    let formatGood=false;
    if(legacy)formatGood=equal(target.endpoints,[target.module+"."+review.endpoint]);
    if(format==="expanded-type-digest-reviewed-commit")formatGood=equal(review.endpoints,target.endpoints)&&review.checks_failed===0&&review.public_type.full_expanded_audit_matches_byte_for_byte===true&&review.public_type.bytes===x.utf8(rawType).length&&review.public_type.sha256===digest(rawType);
    if(format==="expanded-normalized-reviewed-commit")formatGood=equal(review.endpoints,target.endpoints)&&review.full_expanded_audit_matches_public_type_after_whitespace_normalization===true&&review.static_checks_passed===13&&review.semantic_checks_passed===22&&review.checks_passed===35&&review.native_acceptance===false&&review.native_calls===0&&review.full_public_type.trim()===rawType.trim()&&review.full_type.bytes===x.utf8(review.full_public_type).length&&review.full_type.sha256===digest(review.full_public_type)&&review.full_type.normalized_sha256===digest(rawType.trim().split(/\s+/).join(" "));
    add(prefix+"actual_review_schema_compatible",formatGood,format);
  }
  for(let i=0;i<x.additional.modules.length;i++){
    const d=x.additional.modules[i],e=d.expected,prefix="old_extra_"+(i+1)+"_";
    add(prefix+"genuine_acceptance_fields",d.status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"&&Number.isInteger(e.run_id)&&e.run_attempt===1&&hex(e.source_commit,40)&&hex(e.original_source_packet_commit,40)&&Number.isInteger(e.target_index)&&e.target_index>0&&e.endpoints.length>0,"Actual module receipt retained, not inferred from cohort outcome.");
    add(prefix+"actual_source_object_receipt_pins",["source","audit"].every(k=>e[k].bytes>0&&hex(e[k].sha256,64)&&hex(e[k].git_blob,40))&&["archive","manifest","accepted_module","source_member","audit_member","object","dependency_context","run_identity","native_result","intake_review"].every(k=>d[k]&&typeof d[k]==="object"),e.module);
    add(prefix+"artifact_metadata_matches",d.original_artifact_metadata.raw_payload_status==="VERIFIED_ORIGINAL_BYTES"&&d.archive.format==="zip"&&d.archive.bytes===d.original_artifact_metadata.bytes&&d.archive.sha256===d.original_artifact_metadata.sha256&&d.original_artifact_metadata.run_id===e.run_id&&d.original_artifact_metadata.source_commit===e.source_commit,d.archive.git_blob);
    add(prefix+"three_original_stage_sets",["stage_receipts","stage_logs","stage_started"].every(k=>Array.isArray(d[k])&&d[k].length===3)&&d.canonical_replay_key===null&&d.trace===null&&d.old_builds===0&&d.old_replays===0,"Original standalone trace/key remain null.");
    add(prefix+"direct_source_closure",equal(e.source_imports,g.edges[e.module])&&equal(e.imports,e.source_imports.filter(m=>m!=="Std")),e.source_imports);
  }
  const six=x.additional.modules[0];
  add("failed_sixsupport_cohort_preserved",six.original_cohort_status==="FAILED"&&six.cohort_receipt===null&&six.accepted_module!==null,"Accepted module inside failed cohort; no fabricated whole-cohort receipt.");
  add("shared_fifth_archive_identity",equal(x.additional.modules[2].archive,x.additional.modules[3].archive)&&equal(x.additional.modules[2].intake_review,x.additional.modules[3].intake_review),"One exact existing ZIP/review is grafted once.");
  add("descriptor_original_file_pins",x.descriptor_original_texts.every((raw,i)=>digest(raw)===x.descriptor_origins[i].sha256&&x.utf8(raw).length===x.descriptor_origins[i].bytes&&equal(JSON.parse(raw),x.original_descriptors[i])),"All four original descriptor byte strings retained separately.");
  add("alignment_exact_corrected_input",digest(x.alignment_text)==="f884b44cec0985d2e8607ac0fd5c31b99d8ec8a7df78c348b4766abd87c00860"&&JSON.parse(x.alignment_text).archive.format==="zip","Use corrected b8d original input; the earlier missing format field is not reintroduced.");
  add("restorer_exact",digest(x.function_blocks.restore_additional_module.trimEnd()+"\n")==="5fdd2ac2186d7298eeedefbd0754811f642ed155f116adf3d0e2bebb889794a8","Existing independently reviewed partial-cohort restorer unchanged.");
  add("unchanged_26_top_level_bodies",x.delta.function_deltas.filter(v=>v.byte_identical).length===26,x.delta.function_deltas.filter(v=>!v.byte_identical).map(v=>v.name));
  add("native_stage_only_marker",x.native_stage_after.replaceAll("R95_FOURTH_PRODUCERS4","R95_HEAD117")===x.native_stage_before,"No process, audit, warning, replay, timeout or object-integrity change.");
  add("strict_flags_limits",x.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&x.controller.includes("CAP=8*1024**3\nBUDGET=1200")&&x.workflow.includes("ulimit -v 8388608")&&x.workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&x.workflow.includes('taskset -c "$R95_CPU"'),"Original 1 CPU /8 GiB /1200 aggregate native seconds.");
  add("same_owned_branch_readonly_workflow",x.workflow.includes("branches: [research/serotine95-mixed-prefix-20261224]")&&x.workflow.includes("contents: read\n  actions: read")&&x.workflow.includes("fetch-depth: 0")&&!x.workflow.includes("contents: write"),"Inactive .yml.txt only.");
  add("all_control_inventory_present",x.control_files.every(p=>x.available_paths.includes(p)),x.control_files.filter(p=>!x.available_paths.includes(p)));
  add("all_graft_paths_unique",new Set(x.grafts.map(v=>v.path)).size===x.grafts.length&&x.grafts.every(v=>hex(v.git_blob,40)&&v.bytes>0),"No original archive is retranscribed or repacked.");
  add("all_required_runtime_origins_covered",x.ancestry.required_runtime_origins.length===16&&x.ancestry.required_runtime_origins.every(r=>[x.ancestry.first_parent,...x.ancestry.additional_parents].includes(r.covered_by_preparation_parent)),"Exact source/review/archive origins have preserved Git ancestry.");
  return {schema:"p196-r95-fourth-producers4-author-static-validation-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_calls:0,payload_downloads:0,mathematical_proof_reverification:0,independent_root_review:false};
}
