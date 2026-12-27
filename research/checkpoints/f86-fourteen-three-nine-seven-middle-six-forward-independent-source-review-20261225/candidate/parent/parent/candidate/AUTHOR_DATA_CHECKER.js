function verifyTwentiethMiddlePacket(files,H){
  const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const json=p=>JSON.parse(files[p]);
  const types=json("EXACT_ENDPOINT_CONTRACT.json"),source=files[types.source.file],audit=files[types.audit.file];
  const recipe=json("AUTHOR_DATA_INPUT_RECIPE.json"),bindings=json("DATA_INPUT_BINDINGS.json").files;
  for(const p of recipe.paths)add("whole_input_present:"+p,typeof files[p]==="string");
  add("recipe_has_no_duplicates",new Set(recipe.paths).size===recipe.paths.length);
  for(const [p,e] of Object.entries(bindings)){
    const a=H.fingerprint(files[p]);
    add("whole_input_bytes:"+p,a.bytes===e.bytes);
    add("whole_input_sha256:"+p,a.sha256===e.sha256);
    add("whole_input_git_blob:"+p,a.git_blob_sha1===e.git_blob_sha1);
    add("whole_input_mode:"+p,e.mode==="100644");
  }
  for(const [kind,body,pin] of [["source",source,types.source],["audit",audit,types.audit]]){
    const a=H.fingerprint(body);for(const k of ["bytes","sha256","git_blob_sha1","mode"])add(kind+"_exact_"+k,a[k]===pin[k]);
  }
  const priorTypes=json("prior_fourteen_source/PUBLIC_TYPES.json");
  add("original_public_telescope_exact",types.public_telescope===priorTypes.public_telescope);
  add("original_binders17",types.original_binders===17);
  add("original_premises14",types.original_premises===14);
  add("original_five_implications",types.conclusion_implications===5);
  add("no_additional_public_premises",types.additional_public_premises===0);
  const cut="columnSum d L 9 = 17 →\n";
  const extend=(old,app)=>{const p=old.indexOf(cut);if(p<0)throw Error("five-arrow boundary");const e=p+cut.length;return old.slice(0,e)+"    (\n"+old.slice(e)+"\n    ) ∧\n    "+app;};
  add("entire_prior_source_type_exact",types.complete_source_type===extend(priorTypes.complete_source_type,types.new_appendix));
  add("entire_prior_literal_type_exact",types.complete_literal_audit_type===extend(priorTypes.complete_literal_audit_type,types.new_literal_appendix));
  add("source_actual_type_exact",source.includes("theorem "+types.endpoint_short+types.complete_source_type+" := by"));
  add("audit_actual_full_literal_type_exact",audit.includes("example"+types.complete_literal_audit_type+" := by"));
  add("audit_direct_endpoint_application",audit.includes("  exact "+types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  add("audit_no_reintroduced_binders",!audit.includes("intro t ht"));
  add("single_project_import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import "+priorTypes.module]));
  add("single_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
  add("one_support_definition",(source.match(/^def /gm)||[]).length===1);
  add("no_unproved_unsafe_custom_axiom",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source));
  add("no_warning_resource_weakening",!source.includes("linter.unusedVariables false")&&!source.includes("maxHeartbeats 0"));
  add("retained_prior_proof_first",source.includes("  refine ⟨hOld, ?_⟩"));
  const composition=json("SOURCE_COMPOSITION.json");
  add("composition_counts",composition.exact_private_copies===34&&composition.new_private_lemmas===13&&composition.new_definitions===1&&composition.public_endpoints===1&&composition.total_declarations===49);
  const cps=json("EXACT_PRIVATE_COPIES.json");
  add("copy_count34",cps.count===34&&cps.copies.length===34);
  for(const c of cps.copies){
    const a=source.slice(c.current.char_start,c.current.char_end),p=files[c.supplier_file],b=p.slice(c.supplier.char_start,c.supplier.char_end);
    add("copy_full_text:"+c.name,a===b);
    add("copy_full_identity:"+c.name,eq(H.fingerprint(a),{bytes:c.bytes,sha256:c.sha256,git_blob_sha1:c.git_blob_sha1,mode:c.mode}));
    add("copy_current_byte_start:"+c.name,H.utf8(source.slice(0,c.current.char_start)).length===c.current.byte_start);
    add("copy_current_byte_end:"+c.name,H.utf8(source.slice(0,c.current.char_end)).length===c.current.byte_end);
    add("copy_supplier_byte_start:"+c.name,H.utf8(p.slice(0,c.supplier.char_start)).length===c.supplier.byte_start);
    add("copy_supplier_byte_end:"+c.name,H.utf8(p.slice(0,c.supplier.char_end)).length===c.supplier.byte_end);
    add("copy_actual_prior_authority:"+c.name,c.supplier_commit==="31fe343186785a6c3eea9e1e48a870f563d1a8d5"&&c.supplier_genuine_source_review==="b400f0074812602f0a8f442375197496b4e49e7f");
  }
  const hs=json("DECLARATION_HEADERS.json");
  add("declaration_count49",hs.count===49&&hs.headers.length===49);
  for(const h of hs.headers){
    add("header_text:"+h.name,source.slice(h.char_start,h.char_end)===h.header);
    add("header_pin:"+h.name,eq(H.fingerprint(h.header),{bytes:h.bytes,sha256:h.sha256,git_blob_sha1:h.git_blob_sha1,mode:h.mode}));
    add("header_byte_start:"+h.name,H.utf8(source.slice(0,h.char_start)).length===h.byte_start);
    add("header_byte_end:"+h.name,H.utf8(source.slice(0,h.char_end)).length===h.byte_end);
  }
  const ns=json("NEW_LEMMA_BINDINGS.json");
  add("new_private_count13",ns.count===13&&ns.lemmas.length===13);
  for(const n of ns.lemmas){
    add("new_lemma_text:"+n.name,source.slice(n.current.char_start,n.current.char_end)===n.body);
    add("new_lemma_pin:"+n.name,eq(H.fingerprint(n.body),{bytes:n.bytes,sha256:n.sha256,git_blob_sha1:n.git_blob_sha1,mode:n.mode}));
    add("new_lemma_private_header:"+n.name,n.body.startsWith("private theorem "+n.name));
  }
  const apis=json("CURRENT_API_BINDINGS.json");
  add("api_header_count20",apis.count===20&&apis.headers.length===20);
  for(const a of apis.headers){
    const p=files[a.current_provider_file],i=a.current_provider_char_start;
    add("api_actual_header:"+a.name,p.slice(i,i+a.header.length)===a.header);
    add("api_header_identity:"+a.name,eq(H.fingerprint(a.header),a.header_identity));
    add("api_actual_byte_offset:"+a.name,H.utf8(p.slice(0,i)).length===a.current_provider_byte_start);
    add("api_provider_identity:"+a.name,["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(p)[k]===a.current_provider_identity[k]));
  }
  const gr=composition.grand_prefix_adaptation,priorSource=files["prior_fourteen_source/"+priorTypes.source.file];
  add("grand_old_declaration_reconstruction",priorSource.includes((gr.original_header+" := by\n"+gr.exact_prefix+gr.replaced_tail).trimEnd()));
  add("grand_new_declaration_reconstruction",source.includes((gr.current_header+" := by\n"+gr.exact_prefix+gr.current_tail).trimEnd()));
  add("grand_exact_same_prefix",source.includes(gr.exact_prefix)&&priorSource.includes(gr.exact_prefix));
  let seed=composition.public_same_witness_seed.shared_frame_before_context_changes;
  for(const op of composition.public_same_witness_seed.context_operations){
    add("public_context_unique_forward:"+op.label,seed.split(op.before).length===2);
    seed=seed.replace(op.before,op.after);
  }
  add("public_same_witness_seed_composition",source.includes(seed));
  add("public_same_row_frame_reuse",source.includes(composition.public_same_witness_seed.shared_row_frame));
  const names=["u20","q19","q20","cu","ct","cr"];
  const def="def TwentiethMiddleRows (u20 q19 q20 cu ct cr : Nat) : Prop :=\n"+types.rows.map(r=>"  ("+r.map((n,i)=>names[i]+" = "+n).join(" ∧ ")+")").join(" ∨\n")+"\n";
  add("nine_correlated_literal_rows",types.rows.length===9&&source.includes(def)&&composition.row_definition===def);
  add("excluded_all_zero_twelve_row",!types.rows.some(r=>eq(r,[12,16,17,0,0,0])));
  add("retained_P21_zero_edge",json("NOVELTY_AND_SCOPE_CHECK.json").counterbranch.includes("P21=0")&&source.includes("P20=3, P21=0 edge is retained"));
  add("same_actual_incoming_frame",source.includes("actual_grand_three_frame t ht d L"));
  add("same_actual_future_frame",source.includes("actual_growing_data t d L"));
  add("internal_width_derivation",source.includes("have hW23 : 23 ≤ W := by")&&source.includes("simpa only [hw22] using hPad.2.2.2.1 1 (by omega)"));
  add("no_extra_width_argument",!types.public_telescope.includes("hW")&&!types.public_telescope.includes("hV"));
  add("zero_edge_not_given_positive_transfer",source.includes("middle_predecessor_scalar (A 20) (A 21)")&&source.includes("matched_e_step A V 19 7 2"));
  add("no_new_generic_induction",composition.new_generic_induction===false);
  add("selected_six_future_call",source.includes("have hNext := future_six_next"));
  add("exact_six_state_scalar_call",source.includes("exact thirteen_six_scalar"));
  add("exact_ten_lower_scalar_call",source.includes("exact thirteen_ten_lower"));
  const delta=json("NINE_ROW_STRENGTHENING.json"),oldTenTypes=json("history/ten_rows/EXACT_ENDPOINT_CONTRACT.json");
  let forward=files["history/ten_rows/"+types.source.file];
  for(const op of delta.source_operations){add("strengthening_exact_forward_site:"+op.label,forward.slice(op.char_start,op.char_start+op.before.length)===op.before);forward=forward.slice(0,op.char_start)+op.after+forward.slice(op.char_start+op.before.length);}
  add("strengthening_source_full_forward",forward===source);
  let inverse=source;for(const op of [...delta.source_operations].reverse())inverse=inverse.slice(0,op.char_start)+op.before+inverse.slice(op.char_start+op.after.length);
  add("strengthening_source_full_inverse",inverse===files["history/ten_rows/"+types.source.file]);
  let af=files["history/ten_rows/"+types.audit.file];for(const op of delta.audit_operations)af=af.slice(0,op.char_start)+op.after+af.slice(op.char_start+op.before.length);
  add("strengthening_full_literal_forward",af===audit);
  let ai=audit;for(const op of [...delta.audit_operations].reverse())ai=ai.slice(0,op.char_start)+op.before+ai.slice(op.char_start+op.after.length);
  add("strengthening_full_literal_inverse",ai===files["history/ten_rows/"+types.audit.file]);
  add("strengthening_exact_5_1_operations",delta.source_operations.length===5&&delta.audit_operations.length===1);
  add("strengthening_source_public_type_text_unchanged",types.complete_source_type===oldTenTypes.complete_source_type);
  add("strengthening_only_one_row_removed",eq(oldTenTypes.rows.filter(r=>!types.rows.some(x=>eq(x,r))),[[12,16,17,0,0,0]]));
  add("strengthening_no_new_arithmetic_lemma",source.includes("private theorem three_zero_one_low_impossible")&&source.includes("have hNotZero : ¬ (carry (columnSum d L) (L - 21) = 0"));
  const cl=json("EXACT_SOURCE_CLOSURE.json"),oldCl=json("prior_fourteen_source/EXACT_SOURCE_CLOSURE.json");
  add("current_counts_59_4_1",cl.accepted_inputs===59&&cl.pending_dependencies===4&&cl.new_modules===1&&cl.endpoints===1);
  add("current_graph_counts_64_101_5",cl.total_nodes===64&&cl.project_edges===101&&cl.standard_edges===5&&cl.minimal_reachable_nodes===64);
  add("prior_graph_exact_prefix",eq(cl.graph.slice(0,-1),oldCl.graph));
  add("only_current_import_edge",eq(cl.graph.at(-1),[types.module,[priorTypes.module]]));
  add("accepted_modules_unchanged",eq(cl.accepted_modules,oldCl.accepted_modules));
  const graph=new Map(cl.graph),order=new Map(cl.topological_order.map((m,i)=>[m,i]));
  add("graph_no_duplicate_nodes",graph.size===64&&cl.graph.length===64&&order.size===64);
  let edges=0,std=0;for(const [m,deps]of cl.graph){
    add("graph_node_in_topological_order:"+m,order.has(m));
    for(const d of deps){if(d==="Std"){std++;continue;}edges++;add("graph_dependency_exists:"+m+"->"+d,graph.has(d));add("graph_dependency_precedes:"+m+"->"+d,order.get(d)<order.get(m));}
  }
  add("actual_edge_counts",edges===101&&std===5);
  const reachable=new Set();function visit(m){if(reachable.has(m)||m==="Std")return;reachable.add(m);for(const d of graph.get(m)||[])visit(d);}visit(types.module);
  add("all64_nodes_reachable",reachable.size===64);
  const imports=json(cl.prior_exact_58_imports_file);
  add("exact_inherited_58_imports_schema",Array.isArray(imports.imports)&&imports.imports.length===58&&Array.isArray(imports.records)&&imports.records.length===0);
  for(const r of imports.imports){add("accepted58_module_in_graph:"+r.module,graph.has(r.module));add("accepted58_import_edges:"+r.module,eq(graph.get(r.module),r.imports));add("accepted58_provider_records_present:"+r.module,!!r.source&&!!r.object&&!!r.original_acceptance);}
  const ad=json(cl.accepted59_resolution_file),ag=json(cl.accepted59_graph_file);
  add("real_eighteenth_admission_status",ad.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL"&&ad.native_acceptance===true);
  add("real_eighteenth_scope59",ad.scope.accepted_inputs_before===58&&ad.scope.admitted_source_context_after===59&&ad.scope.newly_admitted_modules===1&&ad.scope.native_stages===3);
  add("real_eighteenth_graph59",ag.nodes===59&&ag.project_edges===96&&ag.standard_edges===5&&Object.keys(ag.graph).length===59);
  for(const [m,deps]of Object.entries(ag.graph))add("admitted_graph_unchanged:"+m,eq(graph.get(m),deps));
  add("pending_four_and_no_objects",cl.pending.length===4&&cl.pending.every(x=>x.native_acceptance===null&&x.object===null));
  for(const p of cl.pending){
    add("pending_source_pin:"+p.module,["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(files[p.source.file])[k]===p.source[k]));
    add("pending_audit_pin:"+p.module,["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(files[p.audit.file])[k]===p.audit[k]));
    const r=json(p.source_review_file);
    add("pending_genuine_review_status:"+p.module,r.status==="PASS_UNCOMPILED");
    add("pending_genuine_review_source:"+p.module,r.source.sha256===p.source.sha256);
    add("pending_genuine_review_audit:"+p.module,r.audit.sha256===p.audit.sha256);
  }
  const review=json("prior_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json");
  add("genuine_prior_review_status",review.schema===1&&review.status==="PASS_UNCOMPILED");
  add("genuine_prior_candidate",review.candidate.commit==="31fe343186785a6c3eea9e1e48a870f563d1a8d5"&&review.candidate.packet_tree==="be547d6a98c255b92564d924c2b4cafda4e59777");
  add("genuine_prior_source",review.source.sha256===priorTypes.source.sha256);
  add("genuine_prior_audit",review.audit.sha256===priorTypes.audit.sha256);
  add("genuine_prior_full_source_type",review.complete_source_type===priorTypes.complete_source_type);
  add("genuine_prior_full_literal_type",review.complete_literal_audit_type===priorTypes.complete_literal_audit_type);
  add("genuine_prior_17_14_five",review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5);
  add("current_case_timeout_retained",json("PENDING_DEPENDENCIES.json").current_case_timeout.failure_commit==="cc11e035c0a1c4d20760e5dfadf71dbc8a6f722d"&&review.current_native_dependency_resolution.Case_pending===true);
  const grafts=json("GRAFT_BODY_BINDINGS.json"),rows=grafts.rows;
  add("complete_graft_rows330",rows.length===330&&new Set(rows.map(x=>x.path)).size===330);
  for(const g of grafts.grafts){
    const prefix=g.prefix+"/",rr=rows.filter(x=>x.path.startsWith(prefix)).map(x=>({...x,path:x.path.slice(prefix.length)}));
    add("graft_row_count:"+g.prefix,rr.length===g.files);
    add("graft_byte_count:"+g.prefix,rr.reduce((a,x)=>a+x.bytes,0)===g.bytes);
    add("graft_exact_tree:"+g.prefix,H.buildGitTree(rr,H).sha===g.packet_tree);
  }
  for(const r of rows){
    add("graft_blob_identity_shape:"+r.path,/^[a-f0-9]{40}$/.test(r.git_blob_sha1));
    add("graft_sha256_identity_shape:"+r.path,/^[a-f0-9]{64}$/.test(r.sha256));
    add("graft_mode_exact:"+r.path,r.mode==="100644");
  }
  const pm=json("prior_fourteen_source/SOURCE_MANIFEST.json"),oldRows=new Map(pm.rows.map(x=>[x.path,x]));
  const oldManifestPin=H.fingerprint(files["prior_fourteen_source/SOURCE_MANIFEST.json"]);
  oldRows.set("SOURCE_MANIFEST.json",{path:"SOURCE_MANIFEST.json",...oldManifestPin});
  for(const r of rows.filter(x=>x.path.startsWith("prior_fourteen_source/"))){
    const p=r.path.slice(22),old=oldRows.get(p);
    add("exact_original_source_graft:"+p,!!old&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===old[k]));
  }
  const ge=json("GRAFT_READBACK_EVIDENCE.json"),rt=ge.genuine_prior_review.raw_packet;
  add("genuine_prior_raw_commit",ge.genuine_prior_review.raw_commit.sha==="b400f0074812602f0a8f442375197496b4e49e7f"&&ge.genuine_prior_review.raw_commit.parents.length===1&&ge.genuine_prior_review.raw_commit.parents[0].sha==="31fe343186785a6c3eea9e1e48a870f563d1a8d5");
  add("genuine_prior_raw_tree",rt.sha==="47391380fcfe07c3dc6fee96f5e34b3811d2e784"&&rt.truncated===false);
  const rawMap=new Map(rt.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  for(const r of rows.filter(x=>x.path.startsWith("prior_fourteen_review/"))){
    const p=r.path.slice(22),old=rawMap.get(p);
    add("exact_genuine_review_graft:"+p,!!old&&old.sha===r.git_blob_sha1&&old.size===r.bytes&&old.mode===r.mode);
  }
  const scope=json("SOURCE_SCOPE.json"),claim=json("CLAIM_SNAPSHOT.json"),role=json("ROLE_AND_EXECUTION_BOUNDARY.json");
  add("current_scope_17_14_five",scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5&&scope.additional_public_premises===0);
  add("current_scope_graph_and_target",scope.accepted_inputs===59&&scope.pending_dependencies===4&&scope.total_nodes===64&&scope.project_edges===101&&scope.standard_edges===5&&scope.new_modules===1&&scope.endpoints===1);
  add("current_scope_exact_source_audit",eq(scope.source,types.source)&&eq(scope.audit,types.audit));
  add("exact_owned_source_claim",claim.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-middle-continuation-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798355875428&&claim.expiresAt===1798356775428&&claim.status==="active"&&claim.resultEventId===null);
  add("frozen_issuance_not_native_authority",role.claim_qualification.includes("Frozen genuine issuance")&&role.execution.native===false);
  add("no_self_approval_or_native_acceptance",role.current_self_approval===false&&scope.independent_review===null&&scope.native_acceptance===null&&scope.new_object===null);
  add("root_owned_independent_review",role.current_independent_reviewer==="/root");
  add("no_lean_model_or_original_actions",role.execution.lean===false&&role.execution.model===false&&role.execution.original_endpoint===false&&role.execution.ref===false&&role.execution.project_helper===false);
  add("unchanged_early_history_six",Object.keys(bindings).filter(p=>p.startsWith("history/ten_rows/")).length===6);
  add("early_scope_historical_supersession",json("NINE_ROW_FINAL_SCOPE.json").historical_scope_file==="ROOT_SCOPE.json"&&scope.current_strengthening==="NINE_ROW_STRENGTHENING.json");
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",check_count:checks.length,checks,failed,
    scope:{accepted_inputs:59,pending_dependencies:4,new_modules:1,endpoints:1,nodes:64,project_edges:101,standard_edges:5,correlated_rows:9},
    coverage:{ordered_whole_inputs:recipe.paths.length,exact_private_copies:34,new_private_lemmas:13,headers:49,graft_identities:330},
    execution:{cloud_structural_DATA_only:true,lean:false,linter:false,kernel:false,model:false,project_helper:false,controller:false,native:false,original_endpoint:false,ref:false},
    qualification:"Structural identity/provenance/graph/type checks do not compile or establish a native proof receipt. Historical source labels and actual Case timeout remain explicit."};
}
