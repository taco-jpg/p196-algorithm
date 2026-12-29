function verifyQ14Native03(I,O,M,V,G){
 const rows=[],check=(id,ok,detail=null)=>rows.push({id,status:ok?"PASS":"FAIL",detail});
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",pin=t=>G.textPin(t);
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const C=I.configuration,N=C.names,S=C.actual_source,A=I.actualAdmission,F=JSON.parse(I.freezeText),AP=JSON.parse(I.planText),a=JSON.parse(M.api),o=JSON.parse(O.outer),r=JSON.parse(M.runtime),sc=JSON.parse(M.sourceContract),call=JSON.parse(M.callContract),old=I.baseline;
 check("configuration.frozen",C.status==="FROZEN_ACTUAL_SOURCE04_NATIVE03_DERIVATION");
 check("admission.actual_source",A.status==="ACTUAL_REPAIRED_SOURCE_FROZEN_NATIVE_COMPILATION_PENDING"&&A.source_number===4&&A.preparation_number===4&&A.actual_native===null);
 check("admission.no_kernel_credit",A.new_kernel_credit===0);
 check("source.full_identity",eq(pin(I.sourceText),S.source)&&eq(S.source,A.source));
 check("plan.actual_identity",eq(pin(I.planText),S.plan)&&S.plan.git_blob===A.source_plan.git_blob);
 check("freeze.actual_identity",eq(pin(I.freezeText),S.freeze)&&eq(S.freeze,A.freeze_receipt));
 check("freeze.source_commit",o.proof.source_commit===F.source_commit&&F.source_commit===A.actual_LOCAL_commit);
 check("freeze.source_tree",o.proof.source_tree===F.source_tree&&F.source_tree===A.actual_LOCAL_tree);
 check("freeze.plan_path",o.proof.plan_path===F.source_plan.path&&o.proof.plan_path===A.source_plan.path);
 check("freeze.plan_sha_bytes",o.proof.plan_sha256===S.plan.sha256&&o.proof.plan_bytes===S.plan.bytes&&F.source_plan.sha256===S.plan.sha256&&F.source_plan.bytes===S.plan.bytes);
 check("freeze.LOCAL_parent_distinct_from_bundle_base",F.parent_commit===AP.proposal_parent_commit&&F.bundle_base===o.proof.base_commit&&F.bundle_base===A.source_base&&AP.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d");
 check("bundle.only_metadata",S.bundle.git_blob===A.source_bundle.git_blob&&S.bundle.sha256===F.bundle.sha256&&S.bundle.bytes===F.bundle.bytes&&A.source_bundle.opaque===true);
 check("bundle.origin",S.bundle_origin===A.source_bundle.path&&O.aliases[0].origin_path===A.source_bundle.path);
 check("freeze.origin",O.aliases[1].origin_path===A.original_subtree.path+"/original_output/freeze/FREEZE_RECEIPT.json");
 for(const k of Object.keys(old.outer.accepted_input)){
  check("input.identity."+k,o.accepted_input[k]===old.outer.accepted_input[k]&&o.accepted_input[k]===AP.native_input[k]&&o.accepted_input[k]===A.accepted_input[k]&&o.accepted_input[k]===F.actual_input[k]);
 }
 check("input.pairs",o.proof.accepted_input_pairs===625&&o.scope.accepted_input_pairs===625);
 for(const k of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])check("input.plan_guard."+k,eq(AP[k],I.acceptedInputPlan[k]));
 check("input.required_result_intake",AP.required_result_intake.sha256===C.family.current.sha256&&AP.intake_sha256===C.family.current.sha256);
 for(const k of ["runner_sha256","utility_sha256"])check("frozen.control."+k,AP[k]===({runner_sha256:o.proof.controller_sha256,utility_sha256:o.proof.utility_sha256})[k]);
 check("input.family",C.family.current.git_blob==="279f66538bac846a5d49278ae81989fc8f0a1c80"&&C.family.transport.git_blob==="39b5d8e10f8d772e7acc0b05b42ee113174d4fd7"&&C.family.mandatory_c6b.git_blob==="c6b42d5dfd25c7e5918db7cbe5920ff422b264eb"&&C.family.mandatory_c458.git_blob==="c45838dcea434ff52728e78acfd5a5039999550d");
 const names=Object.keys(I.required.records);
 check("required.count",names.length===105&&Object.keys(I.sourceDependencies.records).length===105&&Object.keys(I.staging.accepted_dependency_bindings).length===105);
 for(const name of names){
  check("required.source_record."+name,eq(I.required.records[name],I.sourceDependencies.records[name]));
  check("required.actual_staging_record."+name,eq(I.required.records[name],I.staging.accepted_dependency_bindings[name]));
 }
 check("required.frozen_inventory",C.required.git_blob===A.required105.git_blob&&C.required.git_blob==="e83a6ba311e657c931d2c2505651bec0b5b99144");
 check("required.outer_order",eq(o.scope.required_project_dependency_names,I.required.ordered_required_modules));
 const order=new Map(I.required.ordered_required_modules.map((n,i)=>[n,i]));let edges=0;
 for(const n of names)for(const imp of I.required.records[n].imports||[])if(order.has(imp)){edges++;check("required.edge."+imp+"->"+n,order.get(imp)<order.get(n));}
 check("required.159_edges",edges===159);
 check("source.no_pending",I.sourceDependencies.pending_source_dependencies.length===0&&Object.values(o.scope.required_pending_predecessors).every(x=>x.length===0));
 check("source.one_module",AP.target_order.length===1&&o.proof.target_count===1&&o.proof.target_order[0]==="P196.NeutralNineCap.EightBulkFourteenSeventhBoundary");
 const module=AP.modules[AP.target_order[0]];
 check("source.plan_target_bytes",module.sha256===S.source.sha256&&module.bytes===S.source.bytes&&module.path.includes("/e8-fourteen-seventh-boundary-source04/sources/"));
 for(const [i,e]of a.complete_public_types.entries()){
  check("source.public_header."+i,I.sourceText.slice(e.start_utf16,e.type_end_utf16)===e.header&&eq(pin(e.header),e.pin)&&e.header===A.exact_public_types[i].header&&e.header===old.source_contract.public_types[i].header);
  check("source.explicit_inlets."+i,e.header.includes("(he : sixthLastLowAtNine k R=0)")&&e.header.includes("(hf : sixthLastLowAtTen k R=1)")&&e.header.includes("ReturningRightCaps (304*k) R")&&e.header.includes("(hk : 0<k)")&&e.header.includes("(hw : 7≤(R 0).length)"));
 }
 check("source.two_endpoints",a.complete_public_types.length===2&&o.proof.endpoint_count===2);
 for(const option of module.options)check("source.option."+option,I.sourceText.includes(option)&&o.scope.source_options[0].options.includes(option));
 let definitions=0;
 for(const group of a.function_API.groups){
  const body=I.texts["baseline_"+group.file],actual=pin(body);
  check("API.complete_file."+group.file,eq(actual,C.controls[group.file])&&eq(actual,group.current_source)&&eq(group.baseline_source,group.current_source));
  check("API.definition_count."+group.file,group.definitions.length===group.definition_count);
  for(const d of group.definitions){definitions++;const c=d.current,b=d.baseline;
   check("API.header."+group.file+"."+d.name,body.slice(c.start_utf16,c.header_end_utf16)===c.header&&eq(pin(c.header),c.header_pin)&&b.header===c.header);
   check("API.body."+group.file+"."+d.name,body.slice(c.start_utf16,c.end_utf16)===c.definition&&eq(pin(c.definition),c.definition_pin)&&b.definition===c.definition);
   check("API.unchanged_flags."+group.file+"."+d.name,d.whole_bytes_unchanged&&d.header_unchanged);
  }
 }
 check("API.all72",definitions===72&&a.function_API.count===72&&a.function_API.whole_unchanged===72&&a.function_API.headers_unchanged===72&&a.function_API.changed.length===0);
 function applyJSON(before,groups,reverse,label){let value=clone(before);for(const [i,g]of (reverse?[...groups].reverse():groups).entries()){const from=reverse?g.after:g.before,to=reverse?g.before:g.after;let parent=value;for(const k of g.path.slice(0,-1))parent=parent[k];const got=g.path.length?parent[g.path.at(-1)]:value;check(label+".preimage."+i,JSON.stringify(got)===JSON.stringify(from));if(g.path.length)parent[g.path.at(-1)]=clone(to);else value=clone(to);}return value;}
 const cv=JSON.parse(V.controlInverse),mv=JSON.parse(V.metadataInverse);
 check("inverse.outer.forward",j(applyJSON(old.outer,cv.outer.groups,false,"inverse.outer.forward"))===O.outer);
 check("inverse.outer.reverse",j(applyJSON(o,cv.outer.groups,true,"inverse.outer.reverse"))===old.outerText);
 for(const [role,beforeText,afterText]of [["source_contract",old.sourceContractText,M.sourceContract],["call_contract",old.callContractText,M.callContract],["runtime",old.runtimeText,M.runtime],["api",old.apiText,M.api]]){
  const d=mv.subjects[role];
  check("inverse."+role+".pins",eq(pin(beforeText),d.before)&&eq(pin(afterText),d.after));
  check("inverse."+role+".forward",j(applyJSON(JSON.parse(beforeText),d.groups,false,"inverse."+role+".forward"))===afterText);
  check("inverse."+role+".reverse",j(applyJSON(JSON.parse(afterText),d.groups,true,"inverse."+role+".reverse"))===beforeText);
 }
 let wf=old.workflowText;
 for(const [i,g]of cv.workflow.groups.entries()){
  check("workflow.before_stage."+i,eq(pin(wf),g.before_stage));check("workflow.count."+i,g.count===g.before_positions_utf16.length&&g.count===g.after_positions_utf16.length);
  for(const [z,p]of g.before_positions_utf16.entries())check("workflow.position."+i+"."+z,wf.slice(p,p+g.before.length)===g.before);
  for(const p of [...g.before_positions_utf16].reverse())wf=wf.slice(0,p)+g.after+wf.slice(p+g.before.length);
  check("workflow.after_stage."+i,eq(pin(wf),g.after_stage));
 }
 check("workflow.complete_forward",wf===O.workflow);
 for(const [i,g]of [...cv.workflow.groups].reverse().entries()){for(const [z,p]of g.after_positions_utf16.entries())check("workflow.reverse_position."+i+"."+z,wf.slice(p,p+g.after.length)===g.after);for(const p of [...g.after_positions_utf16].reverse())wf=wf.slice(0,p)+g.before+wf.slice(p+g.after.length);}
 check("workflow.complete_reverse",wf===old.workflowText);
 check("workflow.only_three_fixed_groups",cv.workflow.groups.length===3&&eq(cv.workflow.groups.map(g=>g.count),[11,28,1]));
 for(const [i,b]of a.workflow_python_blocks.current.entries())check("workflow.full_Python_block."+i,O.workflow.slice(b.start_utf16,b.end_utf16)===b.text&&eq(pin(b.text),b.pin));
 check("workflow.wrapper_digest_literal",O.workflow.includes("assert plan['wrapper']['sha256']=='"+C.controls.wrapper.sha256+"'"));
 check("workflow.wrapper_bytes_literal",O.workflow.includes("assert plan['wrapper']['bytes']=="+C.controls.wrapper.bytes)&&C.controls.wrapper.bytes===21585);
 check("workflow.packer_digest_literal",O.workflow.includes("assert plan['helpers']['packer']['sha256']=='"+C.controls.packer.sha256+"'"));
 check("workflow.packer_bytes_literal",O.workflow.includes("assert plan['helpers']['packer']['bytes']=="+C.controls.packer.bytes));
 check("workflow.diagnostic_literal",O.workflow.includes("'"+C.controls.diagnostic.sha256+"'")&&O.workflow.includes("= '"+C.controls.diagnostic.bytes+"'"));
 check("workflow.outer_digest",O.workflow.includes("WRAPPER_PLAN_SHA256: '"+pin(O.outer).sha256+"'"));
 check("workflow.native03_identity",O.workflow.includes("branches: ["+N.branch+"]")&&O.workflow.includes("'refs/heads/"+N.branch+"'")&&!O.workflow.includes("e8-hosted-fourteen-seventh-boundary-carry625-02"));
 const timeouts=[...O.workflow.matchAll(/^\s+timeout-minutes: (\d+)$/gm)].map(x=>+x[1]);
 check("workflow.budgets",timeouts[0]===360&&timeouts.slice(1).reduce((a,b)=>a+b,0)===359);
 check("resources.all_unchanged",eq(o.limits,old.outer.limits)&&eq(call.limits,old.call_contract.limits)&&eq(AP.limits,o.limits.original_proof_stage_limits));
 for(const [k,v]of Object.entries({cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}))check("resources.strict."+k,AP.limits[k]===v);
 check("source.no_gates_yet",o.scope.actual_native_result===null&&o.scope.current_native_run===null&&!o.scope.new_gate_invoked&&!o.scope.new_mathematical_acceptance);
 const sparse=O.workflow.split("          sparse-checkout: |\n")[1].split("\n\n")[0].split("\n").map(x=>x.trim()).filter(Boolean).map(x=>x.slice(1));
 check("runtime.107_exact_paths",sparse.length===107&&new Set(sparse).size===107&&r.entries.length===107&&eq([...sparse].sort(),r.entries.map(e=>e.path).sort()));
 check("runtime.98_inherited_9_current",r.entries.filter(e=>e.producer==="CURRENT_CANDIDATE").length===9&&I.inherited.entries.length===98);
 check("runtime.91_opaque_metadata_only",r.entries.filter(e=>e.opaque===true).length===91&&r.opaque_reads===0);
 const byHash=new Map(I.inherited.canonical_nodes.map(n=>[n.sha,n]));
 for(const n of I.inherited.canonical_nodes)check("parent.canonical_node."+n.sha,!n.truncated&&G.treeHash(n.tree)===n.sha);
 for(const e of I.inherited.entries){
  let hash=N.parent.tree,leaf=null;const parts=e.path.split("/");
  for(let z=0;z<parts.length;z++){const node=byHash.get(hash);leaf=node?.tree.find(x=>x.path===parts[z]);if(!leaf)break;if(z<parts.length-1)hash=leaf.sha;}
  const current=r.entries.find(x=>x.path===e.path);
  check("parent.inherited_leaf."+e.path,leaf?.sha===e.pin.git_blob&&leaf?.size===e.pin.bytes&&leaf?.mode==="100644"&&leaf?.type==="blob"&&eq(current?.pin,e.pin));
 }
 for(const e of r.entries){check("runtime.mode."+e.path,e.mode==="100644"&&e.type==="blob");if(e.producer==="CURRENT_CANDIDATE"){
  let expected=null;if(e.role==="workflow")expected=pin(O.workflow);else if(e.role==="outer")expected=pin(O.outer);else if(e.role==="transport")expected=C.controls.restore;else if(e.role)expected=C.controls[e.role];else if(e.path.endsWith("/FREEZE_RECEIPT.json"))expected=S.freeze;else if(e.path.endsWith(".bundle"))expected=S.bundle;
  check("runtime.current_alias."+e.path,expected!==null&&eq(e.pin,expected));
 }}
 check("runtime.all_fresh_alias_paths",r.entries.filter(e=>e.producer==="CURRENT_CANDIDATE").every(e=>e.path===N.workflow||e.path.startsWith(N.ci+"/")));
 check("runtime.aliases_match_API",eq(a.direct_source_aliases,O.aliases)&&eq(a.runtime_consumer_bindings,pin(M.runtime)));
 check("runtime.staged_source_consumers",eq(r.frozen_source_consumers.complete_staged_writes,I.staging.writes)&&r.frozen_source_consumers.plan.git_blob===S.plan.git_blob);
 for(const [i,w]of I.staging.writes.entries())check("staging.preserved_write."+i,eq(sc.frozen_source_support_writes[i],w));
 check("staging.30writes",I.staging.writes.length===30&&I.staging.all_accepted_source_files_preserved&&I.staging.all_new_targets_uncompiled&&!I.staging.compiler_invoked&&!I.staging.checker_invoked);
 check("graft.root_authority",I.graftAudit.graft===S.graft.tree&&I.graftAudit.recursive.sha===S.graft.tree&&I.graftAudit.file_count===378&&I.graftAudit.canonical_nodes===36&&I.graftAudit.check_count===424&&!I.graftAudit.recursive.truncated);
 check("graft.no_new_audit_credit",S.graft.root_checks_reused===424&&S.graft.explicit_graft_required&&S.graft.audit_representation==="COMPLETE_VERIFIED_TEXT_PARTS_NO_STANDALONE_WHOLE");
 for(const alias of O.aliases){
  const original=I.originalPublication.files.find(e=>e.path===alias.origin_path),rel=alias.origin_path.slice(S.graft.path.length+1),leaf=I.graftAudit.recursive.tree.find(e=>e.path===rel);
  check("graft.alias_publication."+rel,original?.git_blob_sha===alias.pin.git_blob&&original?.sha256===alias.pin.sha256&&original?.bytes===alias.pin.bytes);
  check("graft.alias_canonical."+rel,leaf?.sha===alias.pin.git_blob&&leaf?.size===alias.pin.bytes&&leaf?.mode==="100644"&&leaf?.type==="blob");
 }
 check("originals.consumed",I.originalGuard.original_receipt===18102094577&&I.originalGuard.original_data===18103292481&&I.originalGuard.originals_status==="CONSUMED_FOREVER_DO_NOT_RE_REQUEST");
 check("originals.logs_consumed",S.producer_log_status==="CONSUMED_FOREVER"&&S.collector_log_status==="CONSUMED_FOREVER"&&I.originalGuard.producer_log==="CONSUMED_FOREVER"&&I.originalGuard.collector_log==="CONSUMED_FOREVER_DO_NOT_RE_REQUEST");
 check("originals.producer_binding",A.producer.head==="dcee13acd8d647e8f5b4ddb758199a118221e41d"&&A.producer.run===52422368955&&A.collector.run===52425896972);
 check("old_failure.truthful",C.executed_baseline.candidate==="1d2cc28f41fd9656d0aee1492bf3d7d9e9f0c2af"&&C.executed_baseline.run===52378518677&&C.executed_baseline.strict_compilation==="OUT_OF_MEMORY"&&C.executed_baseline.native_acceptance===null);
 check("dispatch.current",o.scope.dispatch.branch===N.branch&&o.scope.dispatch.workflow===N.workflow&&o.scope.dispatch.activation_owner==="ROOT");
 for(const n of I.namespace.complete_nodes)check("namespace.complete_tree."+n.sha,!n.truncated&&G.treeHash(n.tree)===n.sha);
 for(const n of I.namespace.absence)check("namespace.absent."+n.path,n.absent===true&&!I.namespace.complete_nodes.find(x=>x.sha===n.parent).tree.some(e=>e.path===n.path.split("/").at(-1)));
 check("namespace.parent",I.namespace.parent_commit.sha===N.parent.commit&&I.namespace.parent_commit.tree.sha===N.parent.tree);
 check("candidate.no_prior_activation",!I.namespace.ref_read_or_write&&!I.namespace.workflow_activation);
 check("claim.imported_audit_qualified",sc.imported_audit.kind==="IMPORT_AND_PRINT_AXIOMS"&&sc.imported_audit.full_type_print===false);
 check("claim.no_acceptance",sc.current_native_result===null&&sc.source_accepted===false&&call.root_exclusive.activation&&call.root_exclusive.originals);
 return{schema:"p196.q14-native03.complete-static-author-checks.v1",status:rows.every(x=>x.status==="PASS")?"PASS":"FAIL",passed:rows.filter(x=>x.status==="PASS").length,failed:rows.filter(x=>x.status==="FAIL").length,checks:rows,accepted_proof_replays:0,compiler_calls:0,refs:0,runtime:0,originals:0,logs:0,opaque_body_reads:0,LOCAL_GETs:0,existing_graft_audit_checks_reused_separately:424};
}