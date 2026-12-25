function validateFinalArithmeticTwo(x) {
  const checks=[];const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),digest=s=>x.sha256(x.utf8(s));
  function apply(text,patches,inverse=false){
    for(const p of inverse?[...patches].reverse():patches){
      const before=inverse?p.after:p.before,after=inverse?p.before:p.after;
      if(text.split(before).length-1!==p.occurrences)throw Error("literal count "+p.id);
      text=text.split(before).join(after);
    }return text;
  }
  add("complete_controller_forward",apply(x.baseline,x.delta.controller_literal_replacements)===x.controller,"Thirteen counted replacements.");
  add("complete_controller_inverse",apply(x.controller,x.delta.controller_literal_replacements,true)===x.baseline,"Original actual 59927 B reconstructed.");
  add("complete_workflow_forward",apply(x.base_workflow,x.delta.workflow_literal_replacements)===x.workflow,"Five counted replacements.");
  add("complete_workflow_inverse",apply(x.workflow,x.delta.workflow_literal_replacements,true)===x.base_workflow,"Original actual 3171 B reconstructed.");
  add("actual_baseline_identity",digest(x.baseline)==="107afd56033aba79d0f889eb02808580f90cbf34704ca965d9e041dcf8d1211f"&&x.utf8(x.baseline).length===59927,"Actual a5f source.");
  add("unfrozen_no_invented_review",x.scope.status==="UNFROZEN"&&x.scope.activation_base===null&&x.scope.activation_head===null&&x.scope.source_snapshot_commit===null&&x.scope.root_control_review===null,"Root-only final fields remain null.");
  add("two_targets_six_stages",x.scope.targets.length===2&&x.scope.new_module_count===2&&x.scope.new_endpoint_count===2&&x.scope.native_stage_count===6,"FourEight first, Small4/5 second.");
  add("accepted_nine_six_six_removed",!x.controller.includes("NineSixSix")&&!x.scope.targets.some(t=>t.module.includes("NineSixSix"))&&!x.grafts.some(g=>/sources\/.*NineSixSix|reviews\/NineSixSix/.test(g.path)),"No accepted target source/audit/review is selected.");
  add("unchanged_four_old_providers",x.scope.old_module_count===4&&eq(x.scope.selected_old_modules,x.old_closure.project_order)&&eq(x.old_closure.project_order,x.base_scope.selected_old_modules),"Exact prior context retained.");
  add("zero_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>x.scope[k]===0)&&x.scope.canonical_verifier_invoked===false,"No old target, checker build, trace or ledger production.");
  add("fixed_original_source_map",eq(x.scope.source_commits,Object.fromEntries(x.scope.targets.map(t=>[t.module,t.source_commit]))),"Actual immutable candidate origins.");
  add("manifest_matches_scope",eq(x.source_manifest.targets,x.scope.targets)&&eq(x.source_manifest.source_commits,x.scope.source_commits)&&x.source_manifest.selected_target_count===2&&x.source_manifest.selected_endpoint_count===2,"Complete source/audit/review target records.");
  const constants=Object.fromEntries([...x.controller.matchAll(/^(EXPECTED_MODULES|EXPECTED_ENDPOINTS|EXPECTED_SOURCE_COMMITS|EXPECTED_IMPORTS)=(.+)$/gm)].map(m=>[m[1],JSON.parse(m[2])]));
  add("controller_target_module_map",eq(constants.EXPECTED_MODULES,x.scope.targets.map(t=>t.module)),"Literal module list.");
  add("controller_endpoint_map",eq(constants.EXPECTED_ENDPOINTS,x.scope.targets.flatMap(t=>t.endpoints)),"Literal two public endpoints.");
  add("controller_source_origin_map",eq(constants.EXPECTED_SOURCE_COMMITS,x.scope.source_commits),"Numeral repair source replaces the failed source.");
  add("controller_import_map",eq(constants.EXPECTED_IMPORTS,Object.fromEntries(x.scope.targets.map(t=>[t.module,t.imports]))),"Foundation-only direct imports.");
  for(let i=0;i<2;i++){
    const t=x.scope.targets[i],s=x.sources[i],a=x.audits[i],rtext=x.reviews[i],r=JSON.parse(rtext),p="target_"+(i+1)+"_";
    add(p+"source_bytes_sha",x.utf8(s).length===t.source_bytes&&digest(s)===t.source_sha256,t.source_commit+":"+t.source_origin_path);
    add(p+"audit_bytes_sha",x.utf8(a).length===t.audit_bytes&&digest(a)===t.audit_sha256,t.source_commit+":"+t.audit_origin_path);
    add(p+"review_bytes_sha",x.utf8(rtext).length===t.original_source_review.bytes&&digest(rtext)===t.original_source_review.sha256,t.original_source_review.commit+":"+t.original_source_review.path);
    add(p+"actual_review_schema",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints)&&eq(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,"No schema adapter or synthetic review field.");
    add(p+"review_role_pins",["source","audit"].every(role=>r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]&&r[role].git_blob_sha1===t[role+"_git_blob"]&&r[role].commit===t.source_commit&&r[role].path===t[role+"_origin_path"]),"Original complete role fields.");
    const imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    add(p+"exact_imports",eq(imports,t.imports)&&eq(imports,["P196.Foundations.LychrelDigitSums"]),imports);
    add(p+"queries_and_one_example",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&[...a.matchAll(/^example\b/gm)].length===1,"Existing source/audit queries preserved.");
    const name=t.endpoints[0].split(".").at(-1),tag="theorem "+name,at=s.indexOf(tag),raw=s.slice(at+tag.length,s.indexOf(":=",at)),ae=a.indexOf("example"),araw=a.slice(ae+7,a.indexOf(":=",ae));
    add(p+"full_type_exact",raw===araw&&raw===r.full_public_type&&digest(raw)===x.source_manifest.source_type_bindings[i].sha256&&x.utf8(raw).length===x.source_manifest.source_type_bindings[i].bytes,"Complete public type, imported example and original review match byte-for-byte.");
    add(p+"correct_audit_slot",t.audit_path===x.prefix+"/sources/ImportedAudit"+(i+1)+".lean.txt","Only audit filenames are renumbered.");
  }
  add("four_eight_intended_repair_only",x.scope.targets[0].source_commit==="e872d092e02ddfcfebab15ca4ff31c3333712fc0"&&x.scope.targets[0].source_sha256==="025c84c59e333e746595a72fcad61571341da144d784b7e8e6dbce17dc23e2ee"&&x.scope.targets[0].audit_sha256===x.base_scope.targets[1].audit_sha256,"Previously reviewed 14-byte numeral simplifier correction.");
  add("small_source_audit_review_unchanged",["source_commit","source_git_blob","source_bytes","source_sha256","audit_git_blob","audit_bytes","audit_sha256"].every(k=>x.scope.targets[1][k]===x.base_scope.targets[2][k])&&eq(x.scope.targets[1].original_source_review,x.base_scope.targets[2].original_source_review),"The unstarted selected source is reused exactly.");
  add("old_intake_bytes",digest(x.intake_text)===x.scope.intake_sha256&&x.scope.intake_sha256===x.base_scope.intake_sha256,"Original 22833 B intake.");
  add("old_closure_bytes",digest(x.closure_text)==="2f2fa1726265bbcb789ebdf44207c999ae2693f0d157222b783d818dedfcdb15"&&x.utf8(x.closure_text).length===7470,"Original four-provider closure.");
  add("old_input_grafts_exact",x.grafts.filter(g=>g.role==="unchanged actual a5f four-provider input").length===14&&x.grafts.filter(g=>g.role==="unchanged actual a5f four-provider input").every(g=>{const d=x.baseline_directory.find(d=>d.name===g.path);return d&&d.sha===g.git_blob&&d.size===g.bytes;}),"Fourteen actual prior input blobs, no payload transfer.");
  add("no_new_source_api_review",x.source_manifest.source_review_repeated===false&&x.source_manifest.new_source_or_audit_edits===0,"Only control/input binding is checked here.");
  add("three_restorers_exact",["restore_original_imports","restore_original_temporal","restore_original_control4"].every(n=>x.function_delta.find(f=>f.name===n)?.byte_identical),"Original accepted source/object restore code.");
  add("preparation_limits_axioms_exact",["provider_module","prepare","native_limits","child_limits","observed_axioms"].every(n=>x.function_delta.find(f=>f.name===n)?.byte_identical),"Original toolchain, resource and proof audit mechanics.");
  add("21_top_level_bodies_unchanged",x.function_delta.filter(f=>f.byte_identical).length===21,x.function_delta.filter(f=>!f.byte_identical).map(f=>f.name));
  add("native_stage_exact",x.native_stage_before===x.native_stage_after,"Byte-identical process, limits, strict-warning, integrity, same-object replay and receipt logic.");
  add("review_preflight_only_path_renames",x.preflight_after.replaceAll("final-sixth-arithmetic2","final-sixth-arithmetic3")===x.preflight_before,"Authentic source/review guard logic is unchanged.");
  add("strict_flags_unchanged",x.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&x.controller.includes("CAP=8*1024**3\nBUDGET=1200"),"One CPU, 8 GiB, 1200 aggregate native seconds.");
  add("workflow_limits_and_permissions",x.workflow.includes("contents: read\n  actions: read")&&x.workflow.includes("fetch-depth: 0")&&x.workflow.includes("ulimit -v 8388608")&&x.workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&x.workflow.includes('taskset -c "$R95_CPU"'),"Original permissions and resource route.");
  add("only_owned_branch",x.workflow.includes("branches: [research/serotine95-mixed-prefix-20261224]")&&!x.workflow.includes("contents: write"),"Inactive workflow template.");
  add("control_inventory_complete",x.control_files.every(p=>x.available_paths.includes(p)),x.control_files.filter(p=>!x.available_paths.includes(p)));
  add("unique_immutable_grafts",new Set(x.grafts.map(g=>g.path)).size===25&&x.grafts.length===25&&x.grafts.every(g=>/^[0-9a-f]{40}$/.test(g.git_blob)&&g.bytes>0),"Includes original one-line source delta and genuine supplementary review.");
  add("runtime_origins_preserved",x.ancestry.required_origins.length===5&&x.ancestry.required_origins.every(r=>r.covered_by===x.ancestry.first_parent)&&x.ancestry.first_parent==="b9c962534a1d08517cd9e77fd08594830305bd52","Four runtime origins plus one supplementary review covered by actual ancestry.");
  add("old_failed_attempt_preserved",x.scope.prior_attempt.run_id===51741521945&&x.scope.prior_attempt.evidence_commit==="e872d092e02ddfcfebab15ca4ff31c3333712fc0"&&x.scope.prior_attempt.new_original_payload_intake===false,"Root retains original-byte custody; no duplicate intake.");
  return {schema:"p196-r95-final-sixth-arithmetic2-author-static-validation-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_calls:0,payload_downloads:0,source_mathematical_review_repeated:false,independent_control_review:false};
}
