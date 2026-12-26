function verifyFourthColumnPruningSource(files,H) {
  const checks=[];
  function c(id,value,detail){const r={check:id,passed:!!value};if(detail!==undefined)r.detail=detail;checks.push(r);}
  const j=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b);
  const ep=j("CURRENT_ENDPOINT_CONTRACT.json"),s=files[ep.source_file],a=files[ep.audit_file];
  const old=j("prior_fourth/CURRENT_ENDPOINT_CONTRACT.json"),delta=j("PUBLIC_TYPE_DELTA.json");
  const split=delta.split_marker;
  function extend(t){const z=t.indexOf(split);c("unique_type_split_"+H.pins(t).sha256,z>=0&&t.indexOf(split,z+1)<0);const p=z+split.length;return t.slice(0,p)+"    (\n"+t.slice(p)+"\n    ) ∧\n    "+delta.append;}
  c("source_pin_bytes",H.pins(s).bytes===ep.source_bytes);
  c("source_pin_sha",H.pins(s).sha256===ep.source_sha256);
  c("source_pin_git",H.pins(s).git_blob_sha1===ep.source_git_blob_sha1);
  c("audit_pin_bytes",H.pins(a).bytes===ep.audit_bytes);
  c("audit_pin_sha",H.pins(a).sha256===ep.audit_sha256);
  c("audit_pin_git",H.pins(a).git_blob_sha1===ep.audit_git_blob_sha1);
  c("source_complete_declaration",s.includes(ep.full_declaration+" := by\n"));
  c("audit_complete_type",a.includes("example"+ep.audit_literal_type+" :=\n"));
  c("exact_old_source_type_extension",extend(old.literal_type)===ep.literal_type);
  c("exact_old_literal_audit_extension",extend(old.audit_literal_type)===ep.audit_literal_type);
  c("telescope_exact",ep.public_telescope===old.public_telescope);
  c("seventeen_binders",(ep.public_telescope.match(/\([A-Za-z_]\w* :/g)||[]).length===17);
  c("fourteen_premises",ep.original_premises===14&&ep.original_binders===17);
  c("five_implications",ep.conclusion_implications===5&&ep.additional_public_premises===0);
  c("leading_LF_both",ep.literal_type.startsWith("\n")&&ep.audit_literal_type.startsWith("\n"));
  c("source_type_sha",H.pins(ep.literal_type).sha256===ep.literal_type_sha256);
  c("audit_type_sha",H.pins(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
  c("old_type_delta_exact",delta.prior_type===old.literal_type&&delta.prior_audit_type===old.audit_literal_type);
  c("only_new_conditional",delta.append==="(columnSum d L 10 = 14 →\n      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)");
  c("entire_previous_conclusion_first_conjunct",ep.retained_entire_fourth_conclusion&&s.includes("refine ⟨hOld, ?_⟩"));
  c("no_original_twelve_exclusion_claim",ep.no_original_twelve_row_exclusion_claim===true);
  c("no_forbidden_lean_construct",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
  c("one_import",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[old.module]));
  c("one_audit_import",same([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[ep.module]));
  c("ten_theorems",([...s.matchAll(/^(?:private )?theorem \w+/gm)]).length===10);
  c("one_public_theorem",([...s.matchAll(/^theorem \w+/gm)]).length===1);
  c("standard_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"].every(x=>s.includes(x)&&a.includes(x)));
  c("one_source_axiom_print",(s.match(/^#print axioms /gm)||[]).length===1);
  c("one_audit_axiom_print",(a.match(/^#print axioms /gm)||[]).length===1);
  c("direct_full_audit_application",a.endsWith("    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms "+ep.endpoint+"\n"));
  c("no_audit_redundant_intro",!/\bintro\b/.test(a));
  const copy=j("COPIED_PRIVATE_SPANS.json");c("four_copied_spans",copy.count===4&&copy.spans.length===4);
  for(const [i,r] of copy.spans.entries()){
    c("copy_"+i+"_provider",same(H.pins(files[r.provider_file]),r.provider_pin));
    c("copy_"+i+"_source",s.includes(r.span));
    c("copy_"+i+"_provider_span",files[r.provider_file].includes(r.span));
    c("copy_"+i+"_span_pin",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(r.span)[k]===r[k]));
    c("copy_"+i+"_provider_offset",H.pins(files[r.provider_file].slice(0,files[r.provider_file].indexOf(r.span))).bytes===r.provider_utf8_offset);
    c("copy_"+i+"_target_offset",H.pins(s.slice(0,s.indexOf(r.span))).bytes===r.current_utf8_offset);
  }
  const api=j("API_BINDINGS.json");c("twelve_project_API_headers",api.headers.length===12);
  for(const [i,r] of api.headers.entries()){
    c("api_"+i+"_complete_provider",same(H.pins(files[r.file]),r.provider));
    c("api_"+i+"_exact_header",files[r.file].includes(r.header));
    c("api_"+i+"_header_hash",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(r.header)[k]===r[k]));
    c("api_"+i+"_utf8_offset",H.pins(files[r.file].slice(0,files[r.file].indexOf(r.header))).bytes===r.utf8_offset);
  }
  const imports=j("authority/accepted_imports50.json"),idx=j("authority/ACCEPTED50_IDENTITY_INDEX.json");
  c("fifty_accepted_records",imports.imports.length===50&&idx.imports.length===50);
  c("unique_accepted_modules",new Set(imports.imports.map(x=>x.module)).size===50);
  for(const [i,r] of idx.imports.entries()){
    const q=imports.imports.find(x=>x.module===r.module);
    c("accepted_"+i+"_exists",!!q);
    if(q){c("accepted_"+i+"_imports",same(q.imports,r.imports));
      for(const k of ["source","object"])for(const field of ["bytes","sha256"])c("accepted_"+i+"_"+k+"_"+field,q[k][field]===r[k][field]);}
  }
  const preserve=j("ACCEPTED50_PRESERVATION.json");
  c("complete_manifest_exact_original_pin",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(files["authority/accepted_imports50.json"])[k]===preserve.manifest_origin[k]));
  const last=imports.imports.at(-1),ad=j("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json");
  c("fiftieth_original_admission",last.original_acceptance.commit==="3da1c21b85a2ad7f3228dd405ad931fafb62840c");
  c("fiftieth_admission_body_pin",H.pins(files["authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="cbdcb2b4bb07699474a8ae60b9ae64e86058fd124f7ca8c40aa7d0ac6c13f2ed");
  c("fiftieth_source_accepted_bytes",H.pins(files["reference/FourteenAccepted.lean.txt"]).sha256===last.source.sha256);
  c("accepted_twenty_exact_source",imports.imports.some(x=>x.module.endsWith(".OuterElevenTenEightSeventeenTwentySupport")&&x.source.sha256===H.pins(files["reference/Twenty.lean.txt"]).sha256));
  const cl=j("EXACT_SOURCE_CLOSURE.json"),oldCl=j("prior_fourth/EXACT_SOURCE_CLOSURE.json"),nn=Object.keys(cl.graph);
  c("closure_53_nodes",nn.length===53&&cl.total_nodes===53);
  c("closure_89_project",Object.values(cl.graph).flat().filter(x=>nn.includes(x)).length===89&&cl.project_edges===89);
  c("closure_5_standard",Object.values(cl.graph).flat().filter(x=>x==="Std").length===5&&cl.standard_edges===5);
  c("closure_no_other_external",Object.values(cl.graph).flat().every(x=>nn.includes(x)||x==="Std"));
  c("closure_50_2_1",cl.accepted_inputs===50&&cl.pending_inputs===2&&cl.pending_admission_inputs===2&&cl.new_modules===1&&cl.endpoints===1);
  c("accepted_graph_unchanged",same(cl.accepted_graph,oldCl.accepted_graph));
  c("pending_graph_exact",same(cl.pending_graph,{...oldCl.pending_graph,...oldCl.target_graph}));
  c("new_graph_only_import",same(cl.target_graph,{[ep.module]:[old.module]}));
  c("whole_graph_exact",same(cl.graph,{...oldCl.graph,[ep.module]:[old.module]}));
  for(const [i,r] of imports.imports.entries())c("graph_accepted_"+i,same(cl.accepted_graph[r.module],r.imports));
  c("topological_order_exact",same(cl.topological_order,[...oldCl.topological_order,ep.module]));
  c("topological_unique",new Set(cl.topological_order).size===53);
  for(const [i,module] of cl.topological_order.entries())c("topology_"+i,cl.graph[module].every(x=>x==="Std"||cl.topological_order.indexOf(x)<i));
  const pending=j("PENDING_DEPENDENCIES.json");c("two_pending",pending.dependencies.length===2);
  for(const [i,r] of pending.dependencies.entries()){
    c("pending_"+i+"_unaccepted",r.native_acceptance===null&&r.object===null);
    c("pending_"+i+"_source_pin",same(H.pins(files[r.source.file]),Object.fromEntries(["bytes","sha256","git_blob_sha1"].map(k=>[k,r.source[k]]))));
    c("pending_"+i+"_audit_pin",same(H.pins(files[r.audit.file]),Object.fromEntries(["bytes","sha256","git_blob_sha1"].map(k=>[k,r.audit[k]]))));
    if(r.genuine_source_review){c("pending_"+i+"_review_body",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(files[r.genuine_source_review.file])[k]===r.genuine_source_review[k]));const rr=j(r.genuine_source_review.file);c("pending_"+i+"_review_source_status",rr.status==="PASS_UNCOMPILED"&&rr.source.sha256===r.source.sha256);}
  }
  const prior=j("PRIOR_PACKET_BINDINGS.json"),git=j("PRIOR_GIT_EVIDENCE.json");
  c("prior131_rows",prior.files.length===131);
  c("prior_packet_tree",H.treeFromFiles(prior.files).sha===prior.packet_tree&&git.recursive_packet_tree.sha===prior.packet_tree);
  c("prior_raw_commit",git.raw_commit.sha===prior.commit&&git.raw_commit.tree.sha===prior.tree&&git.raw_commit.parents.length===1);
  const actual=new Map(git.recursive_packet_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  c("prior_actual131",actual.size===131&&git.recursive_packet_tree.truncated===false);
  const deltaFiles=new Map([...git.early_projection.files,...git.normal_commit_projection.files].map(x=>[x.filename,x]));
  c("prior5plus126",git.early_projection.files.length===5&&git.normal_commit_projection.files.length===126&&deltaFiles.size===131);
  for(const [i,r] of prior.files.entries()){
    const t=actual.get(r.path),z=deltaFiles.get(prior.root+"/"+r.path);
    c("prior_"+i+"_blob",t?.sha===r.git_blob_sha1);
    c("prior_"+i+"_mode",t?.mode===r.mode);
    c("prior_"+i+"_size",t?.size===r.bytes);
    c("prior_"+i+"_actual_path_addition",z?.sha===r.git_blob_sha1&&z?.status==="added");
  }
  const scope=j("ROOT_SCOPE.json");
  c("early_source_still_exact",scope.source.sha256===ep.source_sha256&&scope.audit.sha256===ep.audit_sha256);
  c("early_claim_not_relabelled",scope.claim.taskId==="p196-r64-fourteen-fourth-three-q14-pruning-source"&&scope.claim.fence===1&&scope.claim.updatedAt===1798312000803&&scope.claim.expiresAt===1798312900803);
  const oldTwelve=(old.audit_literal_type.match(/      \(\d+, \d+, \d+, \d+\)/g)||[]);
  c("all_old_literal_tuple_texts_retained",oldTwelve.every(x=>ep.audit_literal_type.includes(x)));
  const requiredSpans=[
    "have hL17 : 17 ≤ L := actual_width_seventeen",
    "a, _p, V, W, ha, _hp, hVeight, hWV, hLW",
    "have hV15 : 15 ≤ V := grand_width_fifteen",
    "q_two_three_zero (columnSum d L) L hQnine hTwo hThird",
    "actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal",
    "(nextColumns (Q (columnSum d L) L) L) (L + 1) hB (by omega)",
    "h0 h1 hB12 hB13 hB14 (hDsmall 14 (by omega))",
    "change nextColumns C W 14 ≤ 9 at hsmall",
    "have hHigh14 : carry q (L - 14) = 1",
    "have hLowC14 : carry C 14 = 0",
    "(carry B (W - 15)) (carry C (W - 15)) (B 14) (C 14)"
  ];
  requiredSpans.forEach((x,i)=>c("same_actual_join_text_"+i,s.includes(x)));
  const status=j("SOURCE_STATUS.json");
  c("source_only_status",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===null&&status.object===null);
  c("no_execution_or_originals",status.proof_execution===0&&status.model_execution===0&&status.original_endpoint_calls===0&&status.ref_actions===0);
  return {schema:1,status:checks.every(r=>r.passed)?"PASS_SOURCE_DATA_ONLY":"FAIL_SOURCE_DATA_ONLY",checks:checks.length,failed:checks.filter(r=>!r.passed),records:checks,proof_execution:0,model_execution:0,native_acceptance:null,qualification:"Pure DATA identity/closure/type/text checks do not compile or verify Lean proof elaboration."};
}
