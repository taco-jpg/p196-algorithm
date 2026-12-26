function verifyZeroTailCurrent(input, H) {
  const checks=[], check=(id,ok,detail=null)=>checks.push({id,passed:!!ok,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), sort=a=>[...a].sort(), fp=H.fingerprint;
  const f=input.original_files, r=input.current_files, J=(o,p)=>JSON.parse(o[p]);
  const oldRoot="research/checkpoints/f86-eight18-qfive-nine-zero-tail-source-20261225";
  const curRoot="research/checkpoints/f86-eight18-zero-tail-core-case-repair-source-20261225";
  const oldRef="67ff3a26c1eb1a27272bde33c80edb0886c36d2a", curRef="f4f12b94ce941472a744f712eb0c30eb6929dfd1";
  const src="draft/OuterElevenTenEightEighteenQFiveNineZeroTail.lean.txt", audit="draft/FullTypeAudit.lean.txt";
  const identity=(id,body,want)=> {
    check(id+":body",typeof body==="string"); if(typeof body!=="string")return;
    const got=fp(body);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(want[k]!==undefined)check(id+":"+k,got[k]===want[k],{actual:got[k],expected:want[k]});
    if(want.git_blob!==undefined)check(id+":git_blob",got.git_blob_sha1===want.git_blob);
  };
  function allBodies(label,files,rows,tree,count){
    check(label+":count",Object.keys(files).length===count&&rows.length===count);
    check(label+":row_paths_exact",eq(sort(Object.keys(files)),sort(rows.map(x=>x.path))));
    check(label+":tree_untruncated",tree.truncated===false);
    const blobs=tree.tree.filter(x=>x.type==="blob");
    check(label+":tree_blob_count",blobs.length===count);check(label+":regular_modes",blobs.every(x=>x.mode==="100644"));
    const bm=Object.fromEntries(blobs.map(x=>[x.path,x]));
    for(const z of rows){identity(label+":"+z.path,files[z.path],z);const b=bm[z.path];check(label+":"+z.path+":git_tree",!!b&&b.sha===z.git_blob_sha1&&b.size===z.bytes&&b.mode===z.mode);}
  }
  allBodies("original",f,input.original_readback.current_files,input.original_tree,86);
  allBodies("current",r,input.current_readback.files,input.current_tree,12);
  check("old_raw_commit",input.original_raw.sha===oldRef&&input.original_raw.tree.sha==="8f724c1ac8c008a0043b246da0f9f3ab3c8d5caa");
  check("current_raw_commit",input.current_raw.sha===curRef&&input.current_raw.tree.sha==="d4b0119c2f4a8c03df4b534e511d4e6855825558");
  check("current_raw_parent",eq(input.current_raw.parents.map(x=>x.sha),[oldRef]));
  check("current_normal_parent",eq(input.current_normal.parents.map(x=>x.sha),[oldRef]));
  check("exact_twelve_additions",input.current_normal.files.length===12&&input.current_normal.files.every(x=>x.status==="added"&&x.filename.startsWith(curRoot+"/")));
  for(const z of input.current_normal.files){const p=z.filename.slice(curRoot.length+1);check("current_add:"+p,typeof r[p]==="string"&&fp(r[p]).git_blob_sha1===z.sha);}
  for(const [label,files,p,key]of[["old_manifest",f,"SOURCE_MANIFEST.json","files"],["old_body",f,"BODY_BINDINGS.json","files_excluding_self"],["current_manifest",r,"SOURCE_MANIFEST.json","files"]]){
    const j=J(files,p);for(const z of j[key])identity(label+":"+z.path,files[z.path],z);
  }
  const om=J(r,"ORIGINAL_PACKET_BINDINGS.json");
  check("retained_original_ref",om.candidate===oldRef);check("retained_original_root",om.root===oldRoot);check("retained_original_all86",om.files.length===86);
  for(const z of om.files)identity("retained_binding:"+z.path,f[z.path],z);
  const ot=J(f,"PUBLIC_TYPES.json"),ct=J(r,"PUBLIC_TYPES.json"),d=J(r,"EXACT_SOURCE_DELTA.json");
  identity("current_source",r[src],ct.source); identity("current_audit",r[audit],ct.audit);
  check("source_pin",fp(r[src]).sha256==="5d814fa1a45a61d9fda8863368063d7c4f72ea807389173b2236a36b9e23a7a8"&&fp(r[src]).bytes===28048);
  check("audit_pin",fp(r[audit]).sha256==="874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611"&&fp(r[audit]).bytes===3769);
  check("one_delta_group",d.groups.length===1&&d.original_candidate===oldRef);
  let forward=f[src],inverse=r[src];
  for(const [i,g]of d.groups.entries()){check("delta:"+i+":old_unique",forward.split(g.before).length-1===1);check("delta:"+i+":new_unique",inverse.split(g.after).length-1===1);forward=forward.replace(g.before,g.after);inverse=inverse.replace(g.after,g.before);}
  check("exact_full_forward",forward===r[src]);check("exact_full_inverse",inverse===f[src]);
  check("only36_byte_increase",fp(r[src]).bytes-fp(f[src]).bytes===36);
  check("unavailable_tactic_preserved_old",/\bby_contra\b/.test(f[src]));check("unavailable_tactic_absent_current",!/\bby_contra\b/.test(r[src]));
  check("positive_case_exact",r[src].includes("by_cases hnot : c = 0\n    · exact hnot"));
  check("negative_case_exact",r[src].includes("· have hc1 : c = 1 := by omega\n      have hqEight : q = 8 := by omega\n      have hbad := hCompatible\n      rw [hqEight] at hbad\n      exact not_compatible_fourteen_seventeen hbad"));
  check("audit_whole_exact",r[audit]===f[audit]);
  const publicAt=s=>s.indexOf("theorem actual196_");
  check("full_public_suffix_exact",f[src].slice(publicAt(f[src]))===r[src].slice(publicAt(r[src])));
  check("public_suffix4195",H.utf8(r[src].slice(publicAt(r[src]))).length===4195);
  const name=ct.endpoint.split(".").pop();
  const actualType=r[src].slice(r[src].indexOf("theorem "+name)+("theorem "+name).length,r[src].indexOf(" := by",r[src].indexOf("theorem "+name)));
  const actualLiteral=r[audit].slice(r[audit].indexOf("example")+7,r[audit].indexOf(" := by",r[audit].indexOf("example")));
  check("whole_source_type_exact",actualType===ct.complete_source_type);check("whole_literal_audit_type_exact",actualLiteral===ct.complete_literal_audit_type);
  check("literal_initial_newline",actualType.startsWith("\n")&&actualLiteral.startsWith("\n"));
  for(const k of ["module","endpoint","original_binders","original_premises","conclusion_implications","new_premises","public_telescope","complete_source_type","complete_literal_audit_type","retained_prior_conclusion","retained_literal_prior_conclusion","new_conditional","tuple_exclusions","conditional_tail"])check("unchanged_type:"+k,eq(ct[k],ot[k]));
  const expectedNames=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  const names=[...ct.public_telescope.matchAll(/\(([A-Za-z]\w*)\s*:/g)].map(m=>m[1]);
  check("exact17_binder_names",eq(names,expectedNames));check("fourteen_original_premises",names.length-3===14);
  const branch="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
  check("five_conclusion_implications",actualType.includes(branch)&&actualLiteral.includes(branch));
  check("no_added_premises",ct.new_premises===0&&ct.original_binders===17&&ct.original_premises===14&&ct.conclusion_implications===5);
  check("conditional_trigger",eq(ct.conditional_tail.trigger,[9,5,9,0]));
  check("six_tail_conclusions",eq(ct.conditional_tail.conclusions,["U11=0","Q11=7","carry U (L-12)=0","carry T (L-12)=0","carry R (L-12)=0","U12<=2"]));
  check("no_support_row_deletion",eq(ct.tuple_exclusions,[]));
  const qReview=J(f,"reference/pending_qfive/INDEPENDENT_SOURCE_REVIEW.json");
  check("genuine_qfive_status",qReview.status==="PASS_UNCOMPILED"&&qReview.candidate.commit==="dd42853afb65d9a117fe4703cc37cbabe97d3c5f");
  check("original_telescope_equals_supplier",ct.public_telescope===qReview.public_telescope);
  check("retains_whole_supplier_conclusion",qReview.complete_source_type.endsWith(ct.retained_prior_conclusion));
  check("retains_whole_supplier_literal_conclusion",qReview.complete_literal_audit_type.endsWith(ct.retained_literal_prior_conclusion));
  const tupleRows=s=>[...s.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const rows=tupleRows(r[audit]),qRows=tupleRows(f["reference/pending_qfive/FullTypeAudit.lean.txt"]);
  check("literal64_retained_rows",rows.length===64&&eq(rows,qRows));check("literal33_first_and31_second",rows.slice(0,33).length===33&&rows.slice(33).length===31);
  check("exact_audit_endpoint_application",r[audit].includes("  exact "+ct.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const decl=J(f,"DECLARATION_BINDINGS.json"),headers=s=>[...s.matchAll(/^(?:private )?theorem [A-Za-z0-9_]+\b/gm)].map(m=>s.slice(m.index,s.indexOf(" :=",m.index)));
  check("declaration_count31",decl.declarations.length===31&&headers(f[src]).length===31&&headers(r[src]).length===31);check("all_headers_exact",eq(headers(f[src]),headers(r[src])));check("all_header_metadata_exact",eq(headers(r[src]),decl.declarations.map(x=>x.header)));
  for(const x of decl.declarations){check("decl:"+x.name+":old_header",f[src].slice(x.start_utf16,x.start_utf16+x.header.length)===x.header);check("decl:"+x.name+":current_header",r[src].includes(x.header));check("decl:"+x.name+":header_hash",fp(x.header).sha256===x.header_sha256);check("decl:"+x.name+":old_offset",H.utf8(f[src].slice(0,x.start_utf16)).length===x.start_utf8);}
  const composition=J(f,"SOURCE_COMPOSITION.json");check("nineteen_exact_copies",composition.copies.length===19);
  for(const c of composition.copies){identity("copy:"+c.name,c.exact_declaration,c);identity("copy_provider:"+c.name,f[c.provider],c.provider_source);check("copy:"+c.name+":provider_slice",f[c.provider].slice(c.provider_start_utf16,c.provider_start_utf16+c.exact_declaration.length)===c.exact_declaration);check("copy:"+c.name+":old_slice",f[src].slice(c.current_start_utf16,c.current_start_utf16+c.exact_declaration.length)===c.exact_declaration);check("copy:"+c.name+":current_exact",r[src].includes(c.exact_declaration));check("copy:"+c.name+":provider_utf8",H.utf8(f[c.provider].slice(0,c.provider_start_utf16)).length===c.provider_start_utf8);}
  const at=composition.adapted_tail;
  check("adapted_provider_contains_original",f[at.provider].includes(at.original_declaration));check("adapted_current_exact",r[src].includes(at.current_declaration));
  identity("adapted_original",at.original_declaration,at.original);identity("adapted_current",at.current_declaration,at.current);
  let af=at.original_declaration,ai=at.current_declaration;
  for(const [i,g]of at.spans.entries()){check("adapted:"+i+":old_once",af.split(g.before).length-1===1);af=af.replace(g.before,g.after);}
  for(const [i,g]of [...at.spans].reverse().entries()){check("adapted:"+i+":new_once",ai.split(g.after).length-1===1);ai=ai.replace(g.after,g.before);}
  check("adapted_forward_exact",af===at.current_declaration);check("adapted_inverse_exact",ai===at.original_declaration);
  const ap=J(f,"API_BINDINGS.json");check("nineteen_exact_API_headers",ap.apis.length===19);
  for(const x of ap.apis){identity("api_provider:"+x.called_as,f[x.provider_source.file],x.provider_source);check("api:"+x.called_as+":header_slice",f[x.provider_source.file].slice(x.start_utf16,x.start_utf16+x.header.length)===x.header);check("api:"+x.called_as+":header_hash",fp(x.header).sha256===x.header_sha256);check("api:"+x.called_as+":utf8",H.utf8(f[x.provider_source.file].slice(0,x.start_utf16)).length===x.start_utf8);}
  const cp=ap.compatible_definitions;identity("compatible_definition",cp.complete_text,cp);check("compatible_exact_provider",f[cp.file].includes(cp.complete_text));check("ordinary_computable_decidable",cp.complete_text.includes("instance (x y : Nat) : Decidable (Compatible x y) := by\n  unfold Compatible\n  infer_instance"));
  const ib=J(f,"INPUT_BINDINGS.json"),cl=J(f,"EXACT_SOURCE_CLOSURE.json"),spec=J(f,"reference/pending_qfive/INPUT_SPEC45.json"),original44=J(f,"authority/ORIGINAL_ACCEPTED_INPUTS44.json");
  check("fortyfive_original_records",ib.accepted_records.length===45&&spec.imports.length===45);check("original45_records_exact",eq(ib.accepted_records,spec.imports));check("original44_records_exact",eq(ib.accepted_records.slice(0,44),original44.imports));check("original_provider_map_exact",eq(ib.accepted_provider_maps,spec.providers));check("historical_pending_one",ib.pending_inputs===1&&ib.pending_dependencies.length===1&&ib.pending_dependencies[0].admission===null);
  const mods={};for(const [m,b]of Object.entries(cl.accepted_source_bindings))mods[m]=f[b.file];
  const pm=ib.pending_dependencies[0].module;mods[pm]=f[ib.pending_dependencies[0].source.file];mods[ct.module]=r[src];
  check("full47_source_nodes",Object.keys(mods).length===47&&Object.keys(cl.graph).length===47);
  const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),edges=[];
  for(const [m,s]of Object.entries(mods)){const im=imports(s);check("graph:"+m,eq(im,cl.graph[m]));check("no_custom_syntax:"+m,!/^(?:scoped\s+)?(?:syntax|macro|macro_rules|elab)\b/m.test(s));for(const to of im)edges.push({from:m,to,kind:to.startsWith("P196.")?"project":"standard"});}
  const es=e=>e.map(x=>JSON.stringify(x)).sort();
  check("edge_map_exact",eq(es(edges),es(cl.edges)));check("project83_standard5",edges.filter(x=>x.kind==="project").length===83&&edges.filter(x=>x.kind==="standard").length===5);
  const visited=new Set(),active=new Set();let cycle=false;
  function visit(m){if(active.has(m)){cycle=true;return;}if(visited.has(m))return;visited.add(m);active.add(m);for(const im of cl.graph[m]||[])if(mods[im])visit(im);active.delete(m);}
  visit(ct.module);check("all47_reachable",visited.size===47&&eq(sort(visited),sort(cl.reachable_nodes)));check("acyclic_project_graph",!cycle);check("single_direct_project_import",eq(imports(r[src]),[pm]));
  for(const [m,b]of Object.entries(cl.accepted_source_bindings)){identity("accepted_source:"+m,f[b.file],b);const row=ib.accepted_records.find(x=>x.module===m);check("accepted_source_provider:"+m,!!row&&row.source.bytes===b.bytes&&row.source.sha256===b.sha256);}
  const admission=J(r,"CURRENT_DEPENDENCY_ADMISSION.json"),acc=input.qfive_acceptance,accText=input.qfive_acceptance_text;
  check("genuine_acceptance_full_copy",r["authority/QFIVESIX_ROOT_ACCEPTANCE.json"]===accText);
  identity("genuine_acceptance",accText,{bytes:23013,sha256:"77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab",git_blob_sha1:"885bb28758861ed08e45860fdc35d68aee0094b3",mode:"100644"});
  check("genuine_acceptance_raw",input.qfive_acceptance_raw.sha==="29f704970ef7f267155239172c9de8d8e8c19e07"&&input.qfive_acceptance_raw.parents[0].sha==="6a9bb577d5e68ba77121aef5419d9d53cbc382c5");
  check("acceptance_status",acc.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT"&&acc.module===pm);
  identity("accepted_qfive_source",f["reference/pending_qfive/Source.lean.txt"],acc.source);identity("accepted_qfive_audit",f["reference/pending_qfive/FullTypeAudit.lean.txt"],acc.audit);
  check("acceptance_current_source",eq(admission.current_accepted.source,acc.source));check("acceptance_current_object",eq(admission.current_accepted.object,acc.object));check("acceptance_stages_copy",eq(admission.current_accepted.original_acceptance.stages,acc.stages));
  check("acceptance_prior_full_types",qReview.complete_source_type===acc.full_type&&qReview.complete_literal_audit_type===acc.full_literal_type);
  check("acceptance_three_stages",eq(acc.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&acc.stages.every(x=>x.status==="passed"&&x.returncode===0));
  for(const [i,s]of acc.stages.entries()){check("acceptance:"+i+":old45",s.postcheck.status==="passed"&&s.postcheck.accepted_import_count===45&&s.postcheck.actual_link_count===45&&s.postcheck.failures.length===0&&s.postcheck.mode_failures.length===0);check("acceptance:"+i+":runtime5151",s.postcheck.runtime.status==="passed"&&s.postcheck.runtime.actual_entries===5151&&s.postcheck.runtime.changed.length===0&&s.postcheck.runtime.missing.length===0&&s.postcheck.runtime.extra.length===0);check("acceptance:"+i+":same_object",Object.values(s.postcheck.new_object_hashes).length===1&&Object.values(s.postcheck.new_object_hashes)[0]===acc.object.sha256);}
  check("accepted_object_pin",acc.object.bytes===611352&&acc.object.sha256==="5f4bb432d64628c38422335e53b6305c11f4b264c28bc98f59b251ee25a41210"&&acc.object.git_blob==="69f92e742c35c25eabf05f4afa63feaeb1097420");
  check("no_archive_claim",acc.original.full_original_zip_custody===false&&acc.original.artifact_calls_spent===0&&admission.full_original_zip_custody===false&&admission.raw_original_artifact_acquired===false);
  check("historical_log_spent",acc.original.log_calls_spent===1);check("null_keys_preserved",acc.trace_sha256===null&&acc.canonical_replay_key===null&&admission.current_accepted.original_acceptance.trace_sha256===null&&admission.current_accepted.original_acceptance.canonical_replay_key===null);
  check("current46_no_pending",admission.new_accepted_count===46&&ct.dependency_status.accepted_inputs===46&&ct.dependency_status.pending_inputs===0);check("current_target_uncompiled",admission.target_repair.status==="SOURCE_ONLY_UNCOMPILED"&&admission.target_repair.object===null);
  const scope=J(r,"REPAIR_SCOPE.json");check("current_native0_model0",scope.native_stages===0&&scope.model_runs===0&&scope.ref_changes===0);check("historical_claim_only",J(r,"ACTUAL_TASK_CLAIM.json").status==="active");
  const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
  check("options_exact_unchanged",eq(options(f[src]),options(r[src])));
  check("source_no_forbidden_proofs",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(r[src]));check("source_no_simp_all",!/\bsimp_all\b/.test(r[src]));check("no_new_list_nil_tail_tactic",!/\[List\.mem_cons|simp only \[[^\]]*List\.mem_cons/.test(r[src]));
  check("numeral_high_step11",r[src].includes("have h : carry U (L - 11) = (U 11 + carry U (L - 12)) / 10 :="));
  check("numeral_high_step12",r[src].includes("have h : carry U (L - 12) = (U 12 + carry U (L - 13)) / 10 :="));
  check("growing_B11_zero_normalized",r[src].includes("rw [hQLow11, hQ10, hQHigh11] at h\n    simp only [Nat.add_zero] at h\n    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hQSmall)] at h"));
  check("actual_compatible_same_B",r[src].includes("rw [hB10, hB11] at hCompatible"));
  check("same_future_row_transport",r[src].includes("have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("same_adjacency_column10",r[src].includes("have hAdjacent10 := hFuture.1 10"));
  check("all_widths_derived",r[src].includes("obtain ⟨hLseventeen, _hQsix, _hQseven, hQeight, _hPaired, _history⟩ := hEarlier"));
  check("accepted_U6_supplier_same_inputs",r[src].includes("OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation\n        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const std=input.standard_api;
  check("official_core_false_or_by_contra",std["src/Init/Tactics.lean"].content.includes('syntax (name := falseOrByContra) "false_or_by_contra" : tactic'));
  check("no_official_by_contra_alias",!std["src/Init/Tactics.lean"].content.includes('"by_contra"'));
  check("false_or_by_contra_elaborator",std["src/Lean/Elab/Tactic/FalseOrByContra.lean"].content.includes("(tactic| false_or_by_contra)"));
  check("Std_only_foundation_by_cases_precedent",f["reference/accepted_sources/P196/Foundations/LychrelDigitSums.lean"].startsWith("import Std")&&f["reference/accepted_sources/P196/Foundations/LychrelDigitSums.lean"].includes("by_cases hn : n = 0"));
  for(const [p,b]of Object.entries(std))identity("official_API:"+p,b.content,b);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAILED_DATA_REVIEW":"PASS_DATA_REVIEW",candidate:curRef,original:oldRef,check_count:checks.length,failed,checks,qualification:"Pure text, byte, graph, authority and exact-delta checks. The mathematical and Lean/API reading is separately recorded; no Lean, model, provider, controller, helper, original-endpoint or ref execution."};
}
