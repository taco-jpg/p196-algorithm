function verifyFourthIndependent(files,A,H){
  const checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed}),j=p=>JSON.parse(files[p]);
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),cache={},fp=p=>cache[p]||(cache[p]=H.fingerprint(files[p]));
  const sourcePath="OuterElevenTenEightSeventeenFourteenFourthColumn.lean",auditPath="AUDIT_OuterElevenTenEightSeventeenFourteenFourthColumn.lean";
  const s=files[sourcePath],audit=files[auditPath],e=j("CURRENT_ENDPOINT_CONTRACT.json"),prior=j("authority/Third_INDEPENDENT_SOURCE_REVIEW.json");
  const rawRows=A.tree.tree.filter(r=>r.type==="blob"),rows=rawRows.map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha})),tm=Object.fromEntries(rows.map(r=>[r.path,r])),readMap=Object.fromEntries(A.reads.map(r=>[r.path,r]));
  ck("current_raw_commit",A.raw.sha==="363357c48db1515fbefd12f348633f98bf5a5e4d"&&A.raw.tree.sha==="46d1dfbf223db5721fa79a75b19f73688d3e19c8");
  ck("current_sole_early_parent",eq(A.raw.parents.map(x=>x.sha),["a56555510190f685dbe3ccfff4c753b4a764b856"]));
  ck("early_sole_prior_source",eq(A.earlyRaw.parents.map(x=>x.sha),["bc3b7b6302a5896fc3f24e619c1d33dc4e1feb1b"]));
  ck("whole_packet_131",A.tree.sha==="756b783e22c2e592103208a159553cc82a1b7a8f"&&A.tree.truncated===false&&rows.length===131&&Object.keys(files).length===131);
  ck("complete_unique_paths",new Set(rows.map(r=>r.path)).size===131&&rows.every(r=>r.mode==="100644"&&!r.path.startsWith("/")&&!r.path.split("/").some(p=>!p||p==="."||p==="..")));
  const mf=j("SOURCE_MANIFEST.json");
  ck("manifest130_plus_self",mf.files.length===130&&eq(mf.excluded_self,["SOURCE_MANIFEST.json"]));
  const declared=Object.fromEntries(mf.files.map(r=>[r.path,r]));
  for(const r of rows){
    const h=fp(r.path),d=declared[r.path];
    ck("complete_body:"+r.path,h.bytes===r.bytes&&h.git_blob_sha1===r.git_blob_sha1&&h.mode===r.mode);
    ck("current_manifest:"+r.path,r.path==="SOURCE_MANIFEST.json"||!!d&&d.bytes===h.bytes&&d.sha256===h.sha256&&d.git_blob_sha1===h.git_blob_sha1&&d.mode===h.mode);
    ck("whole_read_or_exact_authenticated_reuse:"+r.path,!!readMap[r.path]&&readMap[r.path].sha256===h.sha256&&readMap[r.path].bytes===h.bytes&&readMap[r.path].git_blob_sha1===h.git_blob_sha1);
  }
  const tree=H.buildGitTree(rows,H);
  ck("independent_git_tree_hash",tree.sha===A.tree.sha);
  for(const t of tree.trees)if(t.path)ck("independent_child_tree:"+t.path,A.tree.tree.some(r=>r.path===t.path&&r.sha===t.sha&&r.type==="tree"));
  ck("126_exact_additions",A.normal.files.length===126&&A.normal.files.every(r=>r.status==="added"&&r.filename.startsWith(A.cfg.root+"/")&&tm[r.filename.slice(A.cfg.root.length+1)]?.git_blob_sha1===r.sha));
  for(const [p,h]of Object.entries(j("EARLY_COMPLETE_READBACK.json")))ck("unchanged_early:"+p,fp(p).bytes===h.bytes&&fp(p).sha256===h.sha256&&fp(p).git_blob_sha1===h.git_blob_sha1);
  ck("source_exact",fp(sourcePath).bytes===35711&&fp(sourcePath).sha256==="14db258ffd0b19a0624b12661eed964146adec38d0af57ff1bfa37c7f3b4f2d2");
  ck("audit_exact",fp(auditPath).bytes===7445&&fp(auditPath).sha256==="7f40b1458a82331f5f6795075078359745ca72de34aec1cc6f8157c48c7c4a28");
  ck("source_contract_hashes",e.source_sha256===fp(sourcePath).sha256&&e.audit_sha256===fp(auditPath).sha256&&e.source_bytes===35711&&e.audit_bytes===7445);
  ck("genuine_parent_review_body",fp("authority/Third_INDEPENDENT_SOURCE_REVIEW.json").sha256===fp("third_review/INDEPENDENT_SOURCE_REVIEW.json").sha256&&prior.schema===1&&prior.status==="PASS_UNCOMPILED"&&prior.candidate_commit==="bc3b7b6302a5896fc3f24e619c1d33dc4e1feb1b"&&prior.native_acceptance===null);
  ck("parent_whole_source_audit",fp("prior_third/OuterElevenTenEightSeventeenFourteenThirdColumn.lean").sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"&&fp("prior_third/AUDIT_OuterElevenTenEightSeventeenFourteenThirdColumn.lean").sha256==="a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf");
  const name=e.endpoint.split(".").at(-1),marker="theorem "+name,begin=s.indexOf(marker)+marker.length,end=s.indexOf(":= by",begin);
  ck("full_source_type_exact_separator",s.slice(begin,end)===e.literal_type+" "&&e.full_declaration===marker+e.literal_type);
  const astart=audit.indexOf("example")+"example".length,aend=audit.indexOf(" :=",astart);
  ck("full_literal_audit_type_exact",audit.slice(astart,aend)===e.audit_literal_type);
  ck("audit_exact_all17_application",audit.includes(":=\n  "+e.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("complete_type_hashes",H.fingerprint(e.literal_type).sha256===e.literal_type_sha256&&H.fingerprint(e.audit_literal_type).sha256===e.audit_literal_type_sha256);
  ck("leading_newlines_retained",e.literal_type.startsWith("\n")&&e.audit_literal_type.startsWith("\n")&&e.public_telescope.startsWith("\n"));
  ck("original_telescope_exact",e.public_telescope===prior.public_telescope&&e.literal_type.startsWith(prior.public_telescope)&&e.audit_literal_type.startsWith(prior.public_telescope));
  const names=[...e.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]);
  ck("original17_14",names.length===17&&names.filter(x=>x.startsWith("h")).length===14&&e.original_binders===17&&e.original_premises===14&&e.additional_public_premises===0);
  const split=t=>{let at=prior.public_telescope.length;for(let i=0;i<5;i++){at=t.indexOf("→",at);if(at<0)throw Error("missing implication");at++;}return{prefix:t.slice(0,at),goal:t.slice(at).trim()};};
  const ns=split(e.literal_type),na=split(e.audit_literal_type),os=split(prior.complete_source_type),oa=split(prior.complete_literal_audit_type);
  ck("original_five_implications_exact",ns.prefix===os.prefix&&na.prefix===oa.prefix&&e.conclusion_implications===5);
  ck("whole_source_goal_exact_retention",ns.goal==="(\n    "+os.goal+"\n    ) ∧\n    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)");
  const def=files["NEW_CONCLUSION_DEFINITION.lean.txt"];
  ck("exact_public_new_predicate",s.includes(def));
  const expanded=def.slice(def.indexOf(":=")+2).trim().replace(/\bU\b/g,"(columnSum d L)");
  ck("whole_literal_goal_exact_expansion",na.goal==="(\n    "+oa.goal+"\n    ) ∧\n    (columnSum d L 10 = 14 → (\n"+expanded+"\n    ))");
  ck("one_source_import",(s.match(/^import .+$/gm)||[]).length===1&&s.startsWith("import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn\n"));
  ck("one_audit_import",(audit.match(/^import .+$/gm)||[]).length===1&&audit.startsWith("import "+e.module+"\n"));
  ck("public_endpoint_single",(s.match(/^theorem /gm)||[]).length===1);
  ck("all_declaration_headers",((s.match(/^(?:private )?(?:theorem|def) /gm)||[]).length===23)&&((s.match(/^private theorem /gm)||[]).length===21));
  ck("one_axiom_report_each",(s.match(/^#print axioms /gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+e.endpoint));
  ck("strict_options_exact",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"].every(x=>s.includes(x)&&audit.includes(x))&&!/set_option\s+linter\./.test(s+audit));
  ck("no_proof_bypass",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s+audit)&&!/\bunsafe\b/.test(s));
  const copied=j("COPIED_PRIVATE_SPANS.json"),inventory=j("CHANGE_INVENTORY.json");
  ck("fifteen_exact_copy_records",Object.keys(copied).length===15&&inventory.copied_private_declarations.length===15);
  for(const [n,body]of Object.entries(copied)){
    const pin=inventory.copied_private_declarations.find(r=>r.name===n),h=H.fingerprint(body);
    ck("copied_private_whole:"+n,body.startsWith("private theorem "+n)&&s.split(body).length===2&&files["prior_third/OuterElevenTenEightSeventeenFourteenThirdColumn.lean"].includes(body));
    ck("copied_private_pin:"+n,!!pin&&pin.bytes===h.bytes&&pin.sha256===h.sha256&&pin.git_blob_sha1===h.git_blob_sha1);
  }
  for(const n of inventory.new_private_lemmas)ck("new_private_scope:"+n,s.includes("private theorem "+n));
  for(const a of A.api.rows){
    ck("primary_api_source:"+a.name,fp(a.path).bytes===a.source.bytes&&fp(a.path).sha256===a.source.sha256&&fp(a.path).git_blob_sha1===a.source.git_blob_sha1);
    ck("primary_api_full_declaration:"+a.name,files[a.path].includes(a.declaration)&&a.declaration.includes(a.header)&&H.fingerprint(a.header).sha256===a.header_binding.sha256&&H.fingerprint(a.declaration).sha256===a.declaration_binding.sha256);
  }
  const anchors=[
    ["one_returned_A_P_history","a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,\n        hAP, hPU, hGrand, hPred, _hPcut"],
    ["internal_V15","have hV15 : 15 ≤ V := grand_width_fifteen"],
    ["internal_W_width","_ = W := hWV.symm"],
    ["internal_L_width","_ = L := hLW.symm"],
    ["same_incoming_arguments","hAad hPad hV14 hW15 hGrowA hGrowP hAP hPU"],
    ["actual_U17_P9_cut","obtain ⟨hP9,hPHigh10⟩ := h17 hUnine"],
    ["same_old_plateau_and_third","hP9 hPHigh10 hu14 hPlateau.1 hPlateau.2.1 hThird.1"],
    ["same_A_low8","simp only [carry,hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7]"],
    ["same_P_low8","simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7]"],
    ["bounded_A_indices","(hAi 12 (by decide))"],
    ["bounded_P14_index","(hPi 14 (by decide))"],
    ["P10_forced5","predecessor_five (P 10) (carry P (W - 11)) hPRec10 hUEmit10"],
    ["P11_forced4","predecessor_four (P 11) (carry P (W - 12)) hP11Bound"],
    ["P12_forced5","predecessor_five_after_four (P 12) (carry P (W - 13)) hP12Bound"],
    ["P13_forced4or13","predecessor_four_or_thirteen (P 13) (carry P (W - 14))"],
    ["P_low14_exact","change (P 13 + carry P 13) / 10 = P 13 / 10"],
    ["incoming14_exact","next_lower_three (P 13) (P 14) (carry P (W - 15)) (U 14)"],
    ["physical_same_admissibility","physical_fourteen_fourth_column (columnSum d L) L hUad hTad hRad hL15"],
    ["physical_lowU14","change (U 13 + carry U 13) / 10 = 1"],
    ["physical_lowT14","change (T U L 13 + carry (T U L) 13) / 10 = 1"],
    ["physical_lowR14","change (R U L 13 + carry (R U L) 13) / 10 = 1"],
    ["physical_reflectedU14","0 = (U 14 + carry U (L - 15)) / 10"],
    ["physical_reflectedT14","0 = (T U L 14 + carry (T U L) (L - 15)) / 10"],
    ["three_reflected_scalar_bits","(T U L 14) (R U L 14) (Q U L 14) (carry (R U L) (L - 14))"],
    ["exact_recurrence_orientation","hURec14.symm hT14form hTRec14.symm hR14form hRRec14 hQ14form"],
    ["old_Q9_joint_reused","hc.trans hc13"],
    ["source_old_conclusion_constructor","refine ⟨hOld, ?_⟩"],
    ["public_only_conditional_inputs","hUfour hUfive hUseven hUeight hUnine (hOld.1.2 hu14) (hOld.2 hu14) hu14"]
  ];
  for(const [n,t]of anchors)ck("reviewed_same_history_join:"+n,s.includes(t));
  const scope=j("CURRENT_SCOPE.json"),cl=j("EXACT_SOURCE_CLOSURE.json"),index=j("authority/ACCEPTED50_IDENTITY_INDEX.json"),old=j("authority/accepted_imports49.json"),adm=j("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"),run=j("authority/Fourteen_ORIGINAL_RUN.json");
  ck("current50plus1plus1_scope",scope.accepted_inputs===50&&scope.pending_inputs===1&&scope.new_modules===1&&scope.new_endpoints===1&&scope.native_acceptance===false&&scope.P196==="UNDECIDED");
  ck("source_model_action_counts_zero",scope.native_executions===0&&scope.model_executions===0&&scope.old_proof_reruns===0&&scope.original_provider_requests===0);
  ck("raw_genuine_Fourteen_admission",A.admissionRaw.sha==="3da1c21b85a2ad7f3228dd405ad931fafb62840c"&&eq(A.admissionRaw.parents.map(x=>x.sha),["45fb78ec09aed157bb123bf5faafd56a42399be7"]));
  ck("genuine_Fourteen_report_pin",fp("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json").bytes===20116&&fp("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json").sha256==="cbdcb2b4bb07699474a8ae60b9ae64e86058fd124f7ca8c40aa7d0ac6c13f2ed");
  ck("genuine_Fourteen_status",adm.status==="ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE"&&adm.root_data_review.check_count===4231&&adm.root_data_review.failed.length===0&&adm.branch_closure_count_after===50);
  ck("genuine_original_receipt",run.status==="passed"&&run.source_commit==="afb63fc02714097425ecdcfe94abe0e7d636ba18"&&run.native_processes_started===3&&run.old_source_compilations===0&&run.old_replays===0&&eq(run.stages.map(r=>r.stage),["compile","official_replay","imported_audit"]));
  for(const stage of run.stages)ck("admitted_original_stage:"+stage.stage,stage.returncode===0&&stage.status==="passed"&&stage.postcheck.status==="passed"&&stage.postcheck.runtime.status==="passed"&&stage.postcheck.runtime.actual_entries===5151);
  ck("identity_index50_original49",old.imports.length===49&&index.imports.length===50);
  for(let i=0;i<49;i++){const x=old.imports[i],y=index.imports[i];ck("exact_admitted_identity:"+i,x.module===y.module&&eq(x.imports,y.imports)&&x.source.bytes===y.source.bytes&&x.source.sha256===y.source.sha256&&x.object.bytes===y.object.bytes&&x.object.sha256===y.object.sha256&&eq(x.original_acceptance,y.original_acceptance));}
  ck("newly_admitted_fiftieth_identity",index.imports[49].source.sha256==="49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9"&&index.imports[49].object.sha256==="e0eb9c623f206b73dba5e08eb73a975fccd169daa9ac165a1e889a67f9640f83"&&index.imports[49].source.bytes===44976&&index.imports[49].object.bytes===3722000&&index.imports[49].original_acceptance.commit===A.admissionRaw.sha);
  ck("exact_accepted_Fourteen_source_body",fp("prior_third/dependency/FourteenSource.lean.txt").sha256===index.imports[49].source.sha256);
  ck("source_identity_index_not_restoration_manifest",index.not_a_native_restoration_manifest===true);
  ck("closure52_88_5",cl.total_nodes===52&&cl.accepted_inputs===50&&cl.pending_inputs===1&&cl.new_modules===1&&cl.project_edges===88&&cl.standard_edges===5&&Object.keys(cl.graph).length===52);
  ck("closure_all_edges",Object.values(cl.graph).flat().filter(d=>d==="Std").length===5&&Object.values(cl.graph).flat().filter(d=>d.startsWith("P196.")).length===88&&Object.values(cl.graph).flat().every(d=>d==="Std"||d in cl.graph));
  for(const r of index.imports)ck("exact_accepted_imports:"+r.module,eq(cl.graph[r.module],r.imports)&&eq(cl.accepted_graph[r.module],r.imports));
  ck("pending_Third_edge",eq(cl.pending_graph,{["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"]:["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport"]})&&cl.pending_authority.native_acceptance===null&&cl.pending_authority.independent_source_review==="b568a091038ad26a1f957cf95ae7071ac2d71d60");
  ck("only_new_Fourth_edge",eq(cl.target_graph,{[e.module]:["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"]})&&cl.native_acceptance===false&&cl.new_object===null);
  ck("complete_topological_order",cl.topological_order.length===52&&new Set(cl.topological_order).size===52);
  for(const [m,ds]of Object.entries(cl.graph))for(const d of ds)ck("topological_edge:"+m+"<-"+d,d==="Std"||cl.topological_order.indexOf(d)>=0&&cl.topological_order.indexOf(d)<cl.topological_order.indexOf(m));
  const reuse=j("READ_REUSE.json").rows,priorTree=j("ACTUAL_PRIOR_PACKET.json"),priorRows=priorTree.tree.filter(r=>r.type==="blob"),priorMap=Object.fromEntries(priorRows.map(r=>[r.path,r]));
  ck("complete_prior88_packet",priorTree.sha==="aa4995bf4c002f4d1e00eeda744a9f5a32887915"&&priorRows.length===88&&reuse.length===102);
  for(const r of reuse){const p=tm[r.path],h=fp(r.path);ck("explicit_reuse_current_identity:"+r.path,!!p&&p.mode===r.mode&&p.bytes===r.bytes&&p.git_blob_sha1===r.git_blob_sha1&&h.sha256===r.sha256&&r.fresh_body_claim===false);}
  for(const r of priorRows)ck("prior88_exact_current_copy:"+r.path,tm["prior_third/"+r.path]?.git_blob_sha1===r.sha&&tm["prior_third/"+r.path]?.bytes===r.size);
  const inputs=j("INPUT_BINDINGS.json");
  for(const r of inputs.current)ck("current_input_binding:"+r.path,fp(r.path).bytes===r.bytes&&fp(r.path).sha256===r.sha256&&fp(r.path).git_blob_sha1===r.git_blob_sha1);
  ck("exact_author256_reproduced",A.authorReproduction.check_count===256&&A.authorReproduction.whole_report_exact===true&&A.authorReproduction.failed.length===0);
  return{schema:1,status:checks.every(x=>x.passed)?"PASS_UNCOMPILED_DATA_BINDINGS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,coverage:{current_bodies:131,fresh_complete_reads:A.reads.filter(r=>r.method==="complete_saved_git_blob_read").length,exact_reused_complete_reads:A.reads.filter(r=>r.method!=="complete_saved_git_blob_read").length,tree_hash:tree.sha,copied_private_declarations:15,selected_primary_apis:A.api.rows.length},actions:{Lean:0,model:0,controller:0,helper:0,original_endpoint:0,ref:0},qualification:"This executable DATA checker authenticates the textual, graph, prior-authority and exact-type evidence. Independent full mathematical/API reading is separately recorded; no proof or model is executed."};
}
