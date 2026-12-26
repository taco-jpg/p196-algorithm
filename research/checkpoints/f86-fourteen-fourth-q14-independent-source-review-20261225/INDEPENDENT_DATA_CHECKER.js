"use strict";
// Independent pure DATA verification. No Lean, controller, project helper,
// subprocess, network, filesystem, model or original-provider operation.
// Whole-source mathematical/API reading is documented separately.
function verifyQ14Independent(files, prior, A, H) {
  const records=[], c=(id,p,detail)=>{const r={check:id,passed:!!p};if(detail!==undefined)r.detail=detail;records.push(r);};
  const eq=(a,b)=>H.canon(a)===H.canon(b),j=p=>JSON.parse(files[p]),jp=p=>JSON.parse(prior[p]);
  const cfg=A.candidate,rows=A.current_rows,pmap=new Map(rows.map(r=>[r.path,r]));
  const keys=["bytes","sha256","git_blob_sha1","mode"];
  c("current_body_count",Object.keys(files).length===48&&rows.length===48);
  c("current_unique_paths",new Set(rows.map(r=>r.path)).size===48);
  c("current_utf8_bytes",rows.reduce((s,r)=>s+r.bytes,0)===1766614);
  c("safe_regular_paths",rows.every(r=>r.mode==="100644"&&!r.path.startsWith("/")&&!r.path.split("/").some(x=>!x||x==="."||x==="..")&&!r.path.includes("TRANSFER_PRIVATE")));
  for(const r of rows){const b=files[r.path];c("body_present:"+r.path,typeof b==="string");if(typeof b!=="string")continue;const p=H.fingerprint(b);for(const k of keys)c("body_"+k+":"+r.path,p[k]===r[k]);}
  for(const [path,field,excluded]of [["SOURCE_MANIFEST.json","files",["SOURCE_MANIFEST.json"]],["BODY_BINDINGS.json","files",["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]],["INPUT_BINDINGS.json","current",["INPUT_BINDINGS.json","BODY_BINDINGS.json","SOURCE_MANIFEST.json"]]]){
    const rr=j(path)[field],want=rows.filter(r=>!excluded.includes(r.path));
    c("map_exact_paths:"+path,eq(rr.map(x=>x.path).sort(),want.map(x=>x.path).sort()));
    for(const r of rr){const q=pmap.get(r.path);for(const k of keys)c("map_"+path+":"+r.path+":"+k,!!q&&q[k]===r[k]);}
  }
  const actual=A.actual_packet,act=new Map(actual.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  c("actual_untruncated_packet",actual.sha===cfg.packet&&actual.truncated===false&&actual.tree.length===53&&act.size===48);
  const built=H.buildGitTree(rows,H),bt=new Map(built.trees.map(r=>[r.path,r]));
  c("computed_packet_sha",built.sha===cfg.packet);
  for(const r of rows){const q=act.get(r.path);c("actual_blob:"+r.path,q?.sha===r.git_blob_sha1);c("actual_mode:"+r.path,q?.mode===r.mode);c("actual_size:"+r.path,q?.size===r.bytes);}
  for(const t of actual.tree.filter(r=>r.type==="tree"))c("actual_subtree:"+t.path,bt.get(t.path)?.sha===t.sha&&t.mode==="040000");
  c("raw_candidate_identity",A.actual_commit.sha===cfg.commit&&A.actual_commit.tree.sha===cfg.tree);
  c("raw_sole_early_parent",eq(A.actual_commit.parents.map(x=>x.sha),["9db14802aeb8651a7326a80b5ebeaf55d319b691"]));
  c("early_parent_is_exact_Fourth",eq(A.early_commit.parents.map(x=>x.sha),["363357c48db1515fbefd12f348633f98bf5a5e4d"]));
  c("early_and_current_delta_counts",A.early_changes.files.length===4&&A.actual_changes.files.length===44);
  const changes=[...A.early_changes.files,...A.actual_changes.files];
  c("aggregate48_unique_additions",changes.length===48&&new Set(changes.map(r=>r.filename)).size===48&&changes.every(r=>r.status==="added"&&r.filename.startsWith(cfg.root+"/")));
  for(const r of rows)c("actual_addition:"+r.path,changes.some(x=>x.filename===cfg.root+"/"+r.path&&x.sha===r.git_blob_sha1&&x.status==="added"));
  const att=A.attachment;
  for(const k of ["root","research","checkpoints"])c("attachment_tree_hash:"+k,H.hashEntries(att[k].tree,H)===att[k].sha&&att[k].truncated===false);
  c("attachment_root",att.root.sha===cfg.tree);
  c("attachment_research",att.root.tree.some(x=>x.path==="research"&&x.sha===att.research.sha&&x.type==="tree"));
  c("attachment_checkpoints",att.research.tree.some(x=>x.path==="checkpoints"&&x.sha===att.checkpoints.sha&&x.type==="tree"));
  c("attachment_current_packet",att.checkpoints.tree.some(x=>x.path===cfg.root.split("/").at(-1)&&x.sha===cfg.packet&&x.type==="tree"));
  for(const r of A.prior_artifact_rows){const p=H.fingerprint(prior[r.path]);for(const k of keys)c("prior_artifact_"+k+":"+r.path,p[k]===r[k]);}
  const oldReview=jp("prior/Fourth_INDEPENDENT_SOURCE_REVIEW.json"),oldBindings=jp("prior/Fourth_INDEPENDENT_BINDINGS.json");
  c("genuine_fourth_receipt_pin",H.fingerprint(prior["prior/Fourth_INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="a4c3ea367a38f4bd4562af5dde5063f4a4c06496418ca5ae364bea21800a5664");
  c("genuine_fourth_candidate",oldReview.status==="PASS_UNCOMPILED"&&oldReview.candidate.commit==="363357c48db1515fbefd12f348633f98bf5a5e4d");
  c("genuine_fourth_bindings",oldBindings.candidate.commit===oldReview.candidate.commit&&oldBindings.current_bodies.length===131);
  c("coverage_all48",A.current_reads.length===48&&new Set(A.current_reads.map(r=>r.path)).size===48);
  c("coverage32fresh16reuse",A.current_reads.filter(r=>r.method==="exact_authenticated_complete_body_reuse").length===16&&A.current_reads.filter(r=>r.method!=="exact_authenticated_complete_body_reuse").length===32);
  const priorMap=new Map(oldBindings.current_bodies.map(r=>[r.path,r]));
  for(const r of A.current_reads){const q=pmap.get(r.path);c("coverage_pin:"+r.path,keys.every(k=>q?.[k]===r[k]));if(r.method==="exact_authenticated_complete_body_reuse"){const old=priorMap.get(r.prior_path);c("coverage_prior_whole:"+r.path,r.prior_commit===oldReview.candidate.commit&&keys.every(k=>old?.[k]===r[k]));}}
  const priorPacket=j("PRIOR_PACKET_BINDINGS.json");
  c("prior131_exact_genuine_map",eq([...priorPacket.files].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),[...oldBindings.current_bodies].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)));
  c("prior131_computed_tree",H.buildGitTree(priorPacket.files,H).sha===oldReview.candidate.packet_tree);
  c("prior131_native_not_inferred",oldReview.native_acceptance===null&&oldReview.control_approval===false);
  const e=j("CURRENT_ENDPOINT_CONTRACT.json"),old=j("prior_fourth/CURRENT_ENDPOINT_CONTRACT.json"),s=files[e.source_file],a=files[e.audit_file],d=j("PUBLIC_TYPE_DELTA.json"),pt=j("PUBLIC_TYPES.json");
  for(const [label,body,p]of [["source",s,A.fixed_source],["audit",a,A.fixed_audit]])for(const k of keys)c("fixed_"+label+"_"+k,H.fingerprint(body)[k]===p[k]);
  c("source_module",e.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning");
  c("one_endpoint_exact",eq(j("ENDPOINTS.json").endpoints,[e]));
  const short=e.endpoint.split(".").at(-1),marker="theorem "+short,at=s.indexOf(marker),end=s.indexOf(" := by\n",at);
  c("unique_public_declaration",at>=0&&s.indexOf(marker,at+marker.length)<0);
  c("source_full_type_extraction",s.slice(at+marker.length,end)===e.literal_type);
  const ai=a.indexOf("example"),ae=a.indexOf(" :=\n",ai);
  c("audit_full_type_extraction",ai>=0&&a.slice(ai+7,ae)===e.audit_literal_type);
  c("source_full_declaration_extraction",s.slice(at,end)===e.full_declaration);
  c("type_leading_LF",e.literal_type.startsWith("\n")&&e.audit_literal_type.startsWith("\n"));
  c("type_hashes",H.fingerprint(e.literal_type).sha256===e.literal_type_sha256&&H.fingerprint(e.audit_literal_type).sha256===e.audit_literal_type_sha256);
  c("full_type_copies",pt.source_type===e.literal_type&&pt.audit_literal_type===e.audit_literal_type&&pt.public_telescope===e.public_telescope);
  const split=d.split_marker;
  function splitType(t){const p=t.indexOf(split);return p<0?null:{before:t.slice(0,p+split.length),after:t.slice(p+split.length)};}
  const os=splitType(old.literal_type),oa=splitType(old.audit_literal_type);
  c("exact_extension_source",!!os&&e.literal_type===os.before+"    (\n"+os.after+"\n    ) ∧\n    "+d.append);
  c("exact_extension_audit",!!oa&&e.audit_literal_type===oa.before+"    (\n"+oa.after+"\n    ) ∧\n    "+d.append);
  c("exact_extension_inverse_source",d.prior_type===old.literal_type&&d.current_type===e.literal_type);
  c("exact_extension_inverse_audit",d.prior_audit_type===old.audit_literal_type&&d.current_audit_type===e.audit_literal_type);
  c("only_Q14_exclusion_appended",d.append==="(columnSum d L 10 = 14 →\n      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)");
  c("prior_Fourth_full_types_genuinely_reviewed",oldReview.complete_source_type===old.literal_type&&oldReview.complete_literal_audit_type===old.audit_literal_type);
  c("prior_Fourth_source_identity",oldReview.source.sha256===H.fingerprint(files["prior_fourth/"+old.source_file]).sha256);
  c("prior_Fourth_audit_identity",oldReview.audit.sha256===H.fingerprint(files["prior_fourth/"+old.audit_file]).sha256);
  c("original_telescope_exact",e.public_telescope===old.public_telescope&&e.public_telescope===oldReview.public_telescope);
  const binderNames=[...e.public_telescope.matchAll(/\(([A-Za-z_]\w*) :/g)].map(x=>x[1]);
  c("seventeen_exact_binder_names",eq(binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  c("fourteen_original_premises",e.original_binders===17&&e.original_premises===14);
  c("five_conclusion_implications",e.conclusion_implications===5&&e.additional_public_premises===0&&d.added_public_premises===0);
  c("branch_antecedents_not_universal_premises",e.literal_type.startsWith(e.public_telescope+"\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
  c("full_original_conclusion_first",s.includes("refine ⟨hOld, ?_⟩")&&e.retained_entire_fourth_conclusion===true);
  c("no_old_twelve_tuple_deletion",e.no_original_twelve_row_exclusion_claim===true&&d.old_support_lists_unchanged===true);
  c("scope_one_module_one_endpoint",eq(e.exact_source_scope,{new_modules:1,endpoints:1}));
  c("one_source_import",eq([...s.matchAll(/^import (.+)$/gm)].map(r=>r[1]),[old.module]));
  c("one_audit_import",eq([...a.matchAll(/^import (.+)$/gm)].map(r=>r[1]),[e.module]));
  const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"];
  c("source_options_exact",eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),opts));
  c("audit_options_exact",eq([...a.matchAll(/^set_option .+$/gm)].map(x=>x[0]),opts));
  c("forbidden_proof_constructs_absent",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
  c("no_lint_suppression",!/warningAsError\s+false|linter\.[A-Za-z]+\s+false/.test(s+a));
  c("source_exact_axiom_print",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[short]));
  c("audit_exact_axiom_print",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[e.endpoint]));
  c("audit_direct_original_application",a.slice(ae).includes(e.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));
  const decls=[...s.matchAll(/^(private )?theorem (\w+)/gm)].map(x=>({private:!!x[1],name:x[2],start:x.index}));
  c("ten_declarations",decls.length===10&&decls.filter(x=>!x.private).length===1);
  c("expected_declaration_set",eq(decls.map(x=>x.name),["first_eight_coordinates","grand_width_fifteen","seven_index","actual_growing_data","actual_width_seventeen","q_two_three_zero","grown_zero_zero_three_eight","three_eight_double_large","zero_zero_three_eight_impossible",short]));
  const copied=j("COPIED_PRIVATE_SPANS.json");
  c("four_exact_copied_blocks",copied.spans.length===4);
  for(const r of copied.spans){const p=H.fingerprint(r.span),prov=files[r.provider_file];c("copied_provider:"+r.name,["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(prov)[k]===r.provider_pin[k]));c("copied_in_source:"+r.name,s.includes(r.span));c("copied_in_provider:"+r.name,prov.includes(r.span));c("copied_span_hash:"+r.name,["bytes","sha256","git_blob_sha1"].every(k=>p[k]===r[k]));}
  const apis=j("API_BINDINGS.json").headers;
  c("twelve_primary_headers",apis.length===12);
  for(const r of apis){const body=files[r.file],p=H.fingerprint(body);c("api_provider:"+r.name,["bytes","sha256","git_blob_sha1"].every(k=>p[k]===r.provider[k]));c("api_header:"+r.name,body.includes(r.header));c("api_header_pin:"+r.name,["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(r.header)[k]===r[k]));c("api_byte_offset:"+r.name,H.utf8(body.slice(0,body.indexOf(r.header))).length===r.utf8_offset);}
  const imports=j("authority/accepted_imports50.json"),old49=jp("prior/accepted_imports49.json"),idx=j("authority/ACCEPTED50_IDENTITY_INDEX.json");
  c("accepted_fifty_not_fiftytwo",imports.imports.length===50&&idx.imports.length===50&&old49.imports.length===49);
  c("original49_complete_rows_unchanged",eq(imports.imports.slice(0,49),old49.imports));
  c("original_provider_table_unchanged",eq(imports.providers,old49.providers));
  const ctl=jp("prior/Third_NATIVE_CONTROL_REVIEW.json");
  c("manifest_genuine_prior_approval",ctl.status==="PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE"&&ctl.candidate.commit==="b61b5d294e89f4be7a0b04e2437ae61dfa48ec51");
  c("complete_manifest_sha_approved",ctl.approved_immutable_input_sha256["accepted_imports.json"]===H.fingerprint(files["authority/accepted_imports50.json"]).sha256);
  for(let i=0;i<50;i++){const r=imports.imports[i],q=idx.imports.find(x=>x.module===r.module);c("accepted_identity_exists:"+i,!!q);c("accepted_import_edges:"+i,eq(q?.imports,r.imports));for(const kind of ["source","object"])for(const k of ["bytes","sha256"])c("accepted_"+kind+"_"+k+":"+i,q?.[kind]?.[k]===r[kind][k]);if(i<49)c("accepted_original_full_record:"+i,eq(r,old49.imports[i]));}
  const ad=j("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"),last=imports.imports.at(-1);
  c("fiftieth_exact_original_admission",last.original_acceptance.commit==="3da1c21b85a2ad7f3228dd405ad931fafb62840c"&&last.original_acceptance.status===ad.status);
  c("fiftieth_same_original_run",eq(last.original_acceptance.original_run,ad.original_run));
  c("fiftieth_native_source_pin",last.source.sha256===H.fingerprint(files["reference/FourteenAccepted.lean.txt"]).sha256&&last.source.bytes===44976);
  c("fiftieth_original_object_pin",last.object.bytes===3722000&&last.object.sha256==="e0eb9c623f206b73dba5e08eb73a975fccd169daa9ac165a1e889a67f9640f83"&&last.object.git_blob==="feeec66188b9b8ee3a2d213029c85e41d3bc91ce");
  c("fiftieth_historical_unknowns_preserved",last.original_trace_sha256===null&&last.original_canonical_replay_key===null&&last.original_compiler_binary_sha256===null&&last.original_full_std_inventory===null);
  const origin=j("ORIGIN_BINDINGS.json");
  for(const r of origin.copied_accepted_sources){const q=imports.imports.find(x=>x.module===r.module);c("copied_accepted_module:"+r.module,!!q&&q.source.sha256===r.sha256&&H.fingerprint(files[r.file]).sha256===r.sha256);}
  const cl=j("EXACT_SOURCE_CLOSURE.json"),oldcl=j("prior_fourth/EXACT_SOURCE_CLOSURE.json"),nodes=Object.keys(cl.graph),edge=Object.values(cl.graph).flat();
  c("closure53",nodes.length===53&&cl.total_nodes===53);
  c("closure89project5Std",edge.filter(x=>nodes.includes(x)).length===89&&edge.filter(x=>x==="Std").length===5&&edge.every(x=>nodes.includes(x)||x==="Std"));
  c("closure50plus2plus1",cl.accepted_inputs===50&&cl.pending_inputs===2&&cl.new_modules===1&&cl.endpoints===1);
  c("closure_is_one_consumer_extension",eq(cl.graph,{...oldcl.graph,[e.module]:[old.module]}));
  c("closure_accepted_unchanged",eq(cl.accepted_graph,oldcl.accepted_graph));
  c("closure_pending_exact",eq(cl.pending_graph,{...oldcl.pending_graph,...oldcl.target_graph}));
  for(let i=0;i<50;i++)c("accepted_graph_row:"+i,eq(cl.graph[imports.imports[i].module],imports.imports[i].imports));
  c("topology53unique",cl.topological_order.length===53&&new Set(cl.topological_order).size===53&&eq([...cl.topological_order].sort(),[...nodes].sort()));
  for(let i=0;i<cl.topological_order.length;i++){const n=cl.topological_order[i];c("topology:"+n,cl.graph[n].every(x=>x==="Std"||cl.topological_order.indexOf(x)<i));}
  const pending=j("PENDING_DEPENDENCIES.json");
  c("two_pending_native_inputs",pending.dependencies.length===2&&pending.dependencies.every(r=>r.native_acceptance===null&&r.object===null));
  c("historical_Fourth_review_null_preserved",pending.dependencies[1].genuine_source_review===null);
  c("later_Fourth_review_matches_exact_pending",oldReview.source.sha256===pending.dependencies[1].source.sha256&&oldReview.audit.sha256===pending.dependencies[1].audit.sha256&&oldReview.candidate.commit===pending.dependencies[1].source_commit);
  c("source_only_not_gate_or_native",e.native_acceptance===null&&e.new_object===null&&j("SOURCE_STATUS.json").status==="SOURCE_ONLY_UNCOMPILED");
  const snippets=[
    "a, _p, V, W, ha, _hp, hVeight, hWV, hLW",
    "have hV15 : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4",
    "have hL17 : 17 ≤ L := actual_width_seventeen",
    "q_two_three_zero (columnSum d L) L hQnine hTwo hThird",
    "actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal",
    "have hLow12 : carry q 12 = 0",
    "have hHigh12 : carry q (L - 12) = 0",
    "have hHigh13 : carry q (L - 13) = 0",
    "have hHigh14 : carry q (L - 14) = 1",
    "have hDelay13 : extended q L (L - 14) = 1",
    "have hLowC14 : carry C 14 = 0",
    "simpa only [C, Nat.sub_sub] using",
    "(carry B (W - 15)) (carry C (W - 15)) (B 14) (C 14)",
    "change nextColumns C W 14 ≤ 9 at hsmall",
    "h0 h1 hB12 hB13 hB14 (hDsmall 14 (by omega))",
    "exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩"
  ];
  snippets.forEach((x,i)=>c("reviewed_physical_join_text:"+i,s.includes(x)));
  c("scalar_lemma_is_symbolic_two_cases",s.includes("rcases hx with rfl | rfl <;> omega"));
  c("no_new_census_or_finite_model_body",!Object.keys(files).some(p=>/enumerate|MODEL_RESULT|model\.py/i.test(p)));
  const rb=jp("author_readback/SOURCE_READBACK.json");
  c("author_readback_candidate",rb.candidate.commit===cfg.commit&&rb.candidate.packet_tree===cfg.packet);
  c("author_readback48rows",rb.whole_reads.length===48&&rb.failures.length===0);
  for(const r of rb.whole_reads)c("author_readback_row:"+r.path,keys.every(k=>pmap.get(r.path)?.[k]===r[k])&&r.passed);
  c("author_readback_same_scope",rb.original_binders===17&&rb.original_premises===14&&rb.conclusion_implications===5);
  c("author_reproduction1082",A.author_reproduction.checks===1082&&A.author_reproduction.failed.length===0&&A.author_reproduction.whole_serialized_equal===true);
  c("author_reproduction_exact_bytes",A.author_reproduction.expected_pin.sha256===H.fingerprint(files["AUTHOR_DATA_CHECKS.json"]).sha256&&eq(A.author_reproduction.expected_pin,A.author_reproduction.reproduced_pin));
  c("sidecar_sole_candidate_parent",A.author_sidecar.actual_commit.parents.length===1&&A.author_sidecar.actual_commit.parents[0].sha===cfg.commit);
  c("sidecar_exact_three_additions",A.author_sidecar.actual_changes.files.length===3&&A.author_sidecar.actual_changes.files.every(r=>r.status==="added"&&r.filename.startsWith(A.author_sidecar.config.root+"/")));
  c("source_status_no_execution",j("SOURCE_STATUS.json").proof_execution===0&&j("SOURCE_STATUS.json").model_execution===0&&j("SOURCE_STATUS.json").original_endpoint_calls===0&&j("SOURCE_STATUS.json").ref_actions===0);
  return {schema:1,status:records.every(r=>r.passed)?"PASS_INDEPENDENT_SOURCE_DATA":"FAIL_INDEPENDENT_SOURCE_DATA",check_count:records.length,failed:records.filter(r=>!r.passed),records,qualification:"Independent DATA/source-text/type/closure/authority checks are supplemented by complete manual mathematical and API reading. They are not Lean elaboration, native acceptance or model execution."};
}
