function verifyFence2Authority56(data,H){
  const files=data.files,rows=[...data.rows].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const records=[], C=(check,value)=>records.push({check,passed:!!value}), J=p=>JSON.parse(files[p]), eq=(a,b)=>H.canon(a)===H.canon(b);
  const rowmap=Object.fromEntries(rows.map(r=>[r.path,r])), recipe=J("FENCE2_DATA_INPUT_RECIPE.json"), am=J("FENCE2_AUTHORITY_AMENDMENT.json");
  const req=J("CONTROL_REVIEW_REQUIREMENTS.json"),pins=J("gate_pins.json"),oldpins=J("history/fence1_actual/gate_pins.json"),claim=J("ACTUAL_NATIVE_CLAIM.json");
  const oldreview=J("prior/fence1_full_control_review/INDEPENDENT_CONTROL_REVIEW.json"),oldman=J("history/fence1_actual/BODY_BINDINGS.json");
  const excludes=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
  const pinrow=(path,text,mode="100644")=>({path,...H.pins(text),mode});
  const oldrows=oldman.files.concat(excludes.map(p=>pinrow(p,files["history/fence1_actual/"+p]))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const oldmap=Object.fromEntries(oldrows.map(r=>[r.path,r]));
  C("recipe.unique_complete_text_domain",eq(Object.keys(files).sort(),[...recipe.whole_text_paths].sort())&&new Set(recipe.whole_text_paths).size===recipe.whole_text_paths.length);
  C("recipe.actual_order",eq(Object.keys(files),recipe.whole_text_paths));
  C("recipe.row_count",rows.length===recipe.current_file_count&&rows.length===req.current_file_count);
  C("recipe.unique_current_paths",new Set(rows.map(r=>r.path)).size===rows.length);
  for(const p of recipe.whole_text_paths){
    const r=rowmap[p],actual=H.pins(files[p]);
    C("whole_current_text:"+p,!!r&&r.mode==="100644"&&["bytes","sha256","git_blob_sha1"].every(k=>r[k]===actual[k]));
  }
  C("prior.main_receipt_exact",eq(H.pins(files[am.prior.review_file]),am.prior.review));
  C("prior.actual_review_commit",am.prior.review_commit==="72428a30a1a2447b16f901f531f8456c12a79607"&&am.prior.candidate==="4b9575319214a196799d3ef19ab6870873f24773");
  C("prior.required_status",oldreview.schema===1&&oldreview.status===req.required_status);
  C("prior.scope_limits",eq(oldreview.approved_scope,pins.new_scope)&&eq(oldreview.approved_limits,pins.limits));
  C("prior.full_immutable_approval",eq(oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  C("prior.full_code_approval",eq(oldreview.approved_code_sha256,Object.fromEntries(req.code_files.map(p=>[p,oldpins.files[p]]))));
  C("prior.whole_2786_rows",oldrows.length===2786&&new Set(oldrows.map(r=>r.path)).size===2786);
  C("prior.whole_packet_tree",H.treeFromFiles(oldrows).sha==="9c73f72f4ddf3019927ef0e81b9b4bc4a1ff725d");
  C("prior.old_pin_domain",eq(Object.keys(oldpins.files).sort(),oldrows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  C("prior.old_pin_identities",oldrows.every(r=>r.path==="gate_pins.json"||oldpins.files[r.path]===r.sha256));
  const changed=rows.filter(r=>oldmap[r.path]&&!eq(r,oldmap[r.path])).map(r=>r.path).sort();
  const additions=rows.filter(r=>!oldmap[r.path]).map(r=>r.path).sort();
  C("delta.exact_amended_paths",eq(changed,am.modified_paths)&&changed.length===16);
  C("delta.exact_added_paths",eq(additions,am.added_paths));
  C("delta.no_deletion",oldrows.every(r=>rowmap[r.path]));
  C("delta.unchanged_full_rows",oldrows.filter(r=>!am.modified_paths.includes(r.path)).every(r=>eq(r,rowmap[r.path])));
  C("delta.old_whole_body_manifest_exact",files["history/fence1_actual/SOURCE_MANIFEST.json"]===files["history/fence1_actual/BODY_BINDINGS.json"]);
  for(const p of am.modified_paths){
    const hp="history/fence1_actual/"+p;
    C("inverse.whole_old_body:"+p,eq(pinrow(p,files[hp]),oldmap[p]));
    C("inverse.current_path_retained:"+p,!!rowmap[p]&&rowmap[p].mode===oldmap[p].mode);
  }
  const inverseRows=rows.filter(r=>oldmap[r.path]).map(r=>am.modified_paths.includes(r.path)?oldmap[r.path]:r);
  C("inverse.exact_complete_packet",eq(inverseRows,oldrows)&&H.treeFromFiles(inverseRows).sha===am.prior.packet_tree);
  const task={taskId:"p196-r64-fourteen-three-fifteenth-seventeenth-native-56-2-2",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798333686988,status:"active",resultEventId:null,updatedAt:1798332786988};
  C("claim.exact_actual_complete_object",eq(claim.task,task)&&eq(J("FENCE2_NATIVE_TASK_ISSUANCE.json").task,task));
  C("claim.strict_metadata",claim.strict_executable_fence===2&&claim.live_status_not_inferred===true&&pins.native_task_fence===2);
  C("claim.same_owner_task_preserved",["taskId","agentNumber","owner","status","resultEventId"].every(k=>claim.task[k]===J("history/fence1_actual/ACTUAL_NATIVE_CLAIM.json").task[k]));
  C("claim.actual_issuance_duration",task.expiresAt-task.updatedAt===900000);
  C("claim.real_issuance_file",claim.original_issuance_file==="FENCE2_NATIVE_TASK_ISSUANCE.json");
  C("claim.no_private_session",!Object.keys(task).some(k=>/session|token|secret/i.test(k))&&J("FENCE2_NATIVE_TASK_ISSUANCE.json").private_session_included===false);
  const code=files["run_gate.py"],oldcode=files["history/fence1_actual/run_gate.py"],ad=J("FENCE2_AUTHORITY_DELTA.json");
  C("controller.one_span",ad.groups.length===1&&ad.changed_literals===2);
  for(const [i,g] of ad.groups.entries()){
    C("controller.unique_forward_"+i,oldcode.split(g.before).length===2&&oldcode.replace(g.before,g.after)===code);
    C("controller.unique_inverse_"+i,code.split(g.after).length===2&&code.replace(g.after,g.before)===oldcode);
  }
  C("controller.strict_fence2",code.includes('claim["fence"] == 2')&&code.includes('pins["native_task_fence"] == 2')&&!code.includes('claim["fence"] == 1')&&!code.includes('pins["native_task_fence"] == 1'));
  C("controller.exact_two_character_change",code.length===oldcode.length&&Array.from(code).filter((c,i)=>c!==oldcode[i]).length===2);
  C("controller.whole_fingerprints",["bytes","sha256","git_blob_sha1"].every(k=>ad.before[k]===H.pins(oldcode)[k]&&ad.after[k]===H.pins(code)[k]));
  const apply=(s,d,direction)=>{let a=s.match(/[^\n]*\n|[^\n]+$/g)||[];for(const g of [...d.groups].reverse()){const src=direction==="forward"?g.before:g.after,dst=direction==="forward"?g.after:g.before;const start=direction==="forward"?g.before_line:g.after_line;const n=(src.match(/[^\n]*\n|[^\n]+$/g)||[]).length;if(a.slice(start,start+n).join("")!==src)throw Error("delta slice "+direction+" "+start);a.splice(start,n,...(dst.match(/[^\n]*\n|[^\n]+$/g)||[]));}return a.join("");};
  for(const [name,p,base,n] of [["controller","run_gate.py","original54/run_gate.py",77],["workflow","WORKFLOW.yml","original54/WORKFLOW.yml",30]]){
    const d=J(name.toUpperCase()+"_DELTA.json");
    C(name+".full_delta_count",d.groups.length===n);
    C(name+".full_forward",apply(files[base],d,"forward")===files[p]);
    C(name+".full_inverse",apply(files[p],d,"inverse")===files[base]);
    C(name+".full_fingerprints",["bytes","sha256","git_blob_sha1"].every(k=>d.before[k]===H.pins(files[base])[k]&&d.after[k]===H.pins(files[p])[k]));
  }
  const sd=J("FENCE2_CHECKER_SELECTOR_DELTA.json");let forward=files["history/fence1_actual/DATA_CHECKER.js"],inverse=files["DATA_CHECKER.js"];
  C("full_checker.three_exact_selectors",sd.groups.length===3);
  for(const [i,g] of sd.groups.entries()){C("full_checker.unique_forward_"+i,forward.split(g.before).length===2);forward=forward.replace(g.before,g.after);}
  for(const [i,g] of [...sd.groups].reverse().entries()){C("full_checker.unique_inverse_"+i,inverse.split(g.after).length===2);inverse=inverse.replace(g.after,g.before);}
  C("full_checker.forward_inverse",forward===files["DATA_CHECKER.js"]&&inverse===files["history/fence1_actual/DATA_CHECKER.js"]);
  C("full_checker.old_baseline_selector",files["DATA_CHECKER.js"].includes("oldPins.native_task_fence===1"));
  const hist=J("FENCE2_FULL_REPORT_PROVENANCE.json"),oldreport=J("AUTHOR_DATA_CHECKS.json");
  C("full_report.historical_only",hist.historical_fence===1&&hist.current_full_checker_reexecuted===false&&hist.current_bounded_report==="FENCE2_DATA_CHECKS.json");
  C("full_report.exact_genuine_original",eq(hist.historical_report,H.pins(files["AUTHOR_DATA_CHECKS.json"]))&&oldreport.check_count===19587&&oldreport.failed.length===0);
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  C("native.exact_whole_3921",native(code)===native(oldcode)&&eq(H.pins(native(code)),{bytes:3921,sha256:"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4",git_blob_sha1:"d360d103c9ef569e6400ca7ed617f8c46566187d"}));
  const keep=["WORKFLOW.yml","WORKFLOW_DELTA.json","accepted_imports.json","ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","ACCEPTED56_HANDOFF.json","runtime_manifest.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","NATIVE_AND_RESTORATION_BINDINGS.json","SOURCE_CURRENT_BINDINGS.json","TARGET_CONTRACTS.json"];
  for(const p of keep)C("protected.whole_identity:"+p,eq(rowmap[p],oldmap[p]));
  for(const t of oldpins.targets){for(const role of ["source","audit"])C("protected.target_"+role+":"+t.module,eq(rowmap[t[role+"_file"]],oldmap[t[role+"_file"]])&&rowmap[t[role+"_file"]].sha256===t[role+"_sha256"]);}
  C("protected.original54_all2522",oldrows.filter(r=>r.path.startsWith("original54/")).length===2522&&oldrows.filter(r=>r.path.startsWith("original54/")).every(r=>eq(r,rowmap[r.path])));
  C("protected.all56_accepted_records",J("accepted_imports.json").imports.length===56&&rowmap["accepted_imports.json"].sha256===oldpins.files["accepted_imports.json"]);
  const omit=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
  C("pins.only_authority_descriptor_and_maps",eq(omit(pins,["files","native_task_fence","control_review"]),omit(oldpins,["files","native_task_fence","control_review"])));
  C("pins.scope_resource_runtime_unchanged",eq(pins.new_scope,{accepted_inputs:56,new_modules:2,new_endpoints:2,native_stages:6})&&eq(pins.limits,oldpins.limits)&&eq(pins.runtime,oldpins.runtime));
  C("pins.disabled",pins.enabled===false&&pins.activation_blockers.length>0);
  C("pins.complete_domain",eq(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  C("pins.all_row_hashes",rows.every(r=>r.path==="gate_pins.json"||pins.files[r.path]===r.sha256));
  C("pins.current_review_descriptor",eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:rowmap["INDEPENDENT_CONTROL_REVIEW.json"].sha256}));
  const cd=J("CONFIG_DELTA.json"),basepins=J("original54/gate_pins.json"),b=omit(basepins,["files"]),a=omit(pins,["files"]);let cf=JSON.parse(JSON.stringify(cd.before)),ci=JSON.parse(JSON.stringify(cd.after));
  C("config.actual_full_before_after",eq(cd.before,b)&&eq(cd.after,a)&&cd.groups.length===18);
  for(const [i,g] of cd.groups.entries()){C("config.before_"+i,("field"in g)&&Object.hasOwn(cf,g.field)===g.before_present&&(!g.before_present||eq(cf[g.field],g.before)));if(g.after_present)cf[g.field]=g.after;else delete cf[g.field];}
  for(const [i,g] of [...cd.groups].reverse().entries()){C("config.after_"+i,Object.hasOwn(ci,g.field)===g.after_present&&(!g.after_present||eq(ci[g.field],g.after)));if(g.before_present)ci[g.field]=g.before;else delete ci[g.field];}
  C("config.whole_forward_inverse",eq(cf,cd.after)&&eq(ci,cd.before));
  const man=J("BODY_BINDINGS.json"),wanted=rows.filter(r=>!excludes.includes(r.path));
  C("maps.exact_exclusions",eq(man.exclusions,excludes));
  C("maps.current_complete_rows",eq(man.files,wanted)&&files["BODY_BINDINGS.json"]===files["SOURCE_MANIFEST.json"]);
  C("requirements.current_claim",eq(req.current_claim,task));
  C("requirements.counts",req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
  C("requirements.actual_code_map",eq(req.approved_code_sha256,Object.fromEntries(req.code_files.map(p=>[p,rowmap[p].sha256]))));
  C("requirements.only_one_code_changed",req.code_files.filter(p=>rowmap[p].sha256!==oldmap[p].sha256).join(",")==="run_gate.py");
  C("requirements.inverse_counts",req.controller_inverse_groups===77&&req.workflow_inverse_groups===30&&req.config_inverse_groups===18);
  C("requirements.bounded_recipe",req.author_data_recipe==="FENCE2_DATA_INPUT_RECIPE.json"&&req.current_amendment_independent_reviewer==="root");
  C("requirements.old_scope_limits",eq(req.approved_scope,oldreview.approved_scope)&&eq(req.limits,oldreview.approved_limits));
  const fin=J("FINALIZATION_CONTRACT.json"),roles=J("AUTHORITY_AND_ROLES.json"),ph=J("INDEPENDENT_CONTROL_REVIEW.json");
  C("finalization.exact_current_claim",eq(fin.actual_frozen_claim,task));
  C("finalization.root_only",fin.root_only_dispatch_and_intake===true&&fin.snapshot_is_not_a_live_lease_claim===true&&fin.claim_recovery_requires_explicit_current_authority_amendment===true);
  C("finalization.no_current_approval",fin.current_control_review===null&&ph.status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&ph.approved_scope===null&&ph.designated_reviewer==="root");
  C("roles.current_amendment_independence",roles.current_controls_author==="cap_continuation"&&roles.current_controls_independent_reviewer==="root"&&roles.self_approval_claimed===false&&roles.prior_full_controls_author==="audit_existing"&&roles.prior_full_controls_reviewer==="cap_continuation");
  C("roles.execution_zero",Object.values(roles.execution).every(v=>v===0));
  const fullRecipe=J("DATA_INPUT_RECIPE.json");
  C("updated_full_recipe.not_a_reexecution",fullRecipe.current_file_count===rows.length&&fullRecipe.current_full_report_reproduced===false&&fullRecipe.operative_author_recipe==="FENCE2_DATA_INPUT_RECIPE.json");
  const model=J("PIN_EXPORT_DATA_MODEL.json");
  C("export.exact_counts",model.bootstrap_files===rows.length&&model.pin_rows===rows.length-1&&model.present_pin_rows===rows.length-7&&model.omitted_pin_rows===6);
  C("export.six_original_omissions",eq(model.omitted_paths,J("history/fence1_actual/PIN_EXPORT_DATA_MODEL.json").omitted_paths));
  C("authority.no_execution_or_ref",Object.values(am.execution).every(v=>v===0));
  C("authority.no_current_self_approval",am.current_independent_control_approval===null&&am.independent_reviewer==="root");
  const failed=records.filter(r=>!r.passed);
  return {schema:1,status:failed.length?"FAIL_FENCE2_AUTHORITY56_DATA":"PASS_FENCE2_AUTHORITY56_DATA",scope:pins.new_scope,current_fence:2,check_count:records.length,failed,checks:records,whole_text_count:recipe.whole_text_paths.length,current_file_count:rows.length,modified_files:changed.length,added_files:additions.length,full_fence1_author_report_reexecuted:false,current_independent_control_approval:null,execution:am.execution};
}
