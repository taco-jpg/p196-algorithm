function verifyQ20EightIndependent(input,H) {
  const {files,rows,raw_commit,raw_tree}=input;
  const checks=[], pending=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const read=p=>{if(typeof files[p]!=="string"){if(!pending.includes(p))pending.push(p);return null;}return files[p];};
  const json=p=>{const s=read(p);return s===null?null:JSON.parse(s);};
  const pin=(name,s,r)=>{if(s===null)return;const a=H.fingerprint(s);check(name,["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k]));};
  const manifest=json("SOURCE_MANIFEST.json"), recipe=json("AUTHOR_DATA_INPUT_RECIPE.json");
  const actual=new Map(raw_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const rowMap=new Map(rows.map(x=>[x.path,x]));
  check("candidate.raw_commit",raw_commit.sha==="0820a6fbce9f3c34ac51af6cfe98476846c153ab");
  check("candidate.whole_tree",raw_commit.tree.sha==="ef35502994e5aaf51d2422b21039c41b2c5d957c");
  check("candidate.sole_parent",same(raw_commit.parents.map(x=>x.sha),["1b9697c43fe4c612abf40357e05143dca3ade6ba"]));
  check("candidate.packet_tree",raw_tree.sha==="709313dc7bb7b943ac8045534affce8683240053"&&raw_tree.truncated===false);
  check("candidate.leaf_count",actual.size===721&&rows.length===721&&rowMap.size===721);
  check("candidate.tree_count",raw_tree.tree.filter(x=>x.type==="tree").length+1===107);
  for(const r of rows){const a=actual.get(r.path);check("actual_git."+r.path,!!a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);}
  check("candidate.reconstructed_packet",H.buildGitTree(rows,H).sha===raw_tree.sha);
  check("manifest.count",manifest.total_files===721&&manifest.rows.length===720&&manifest.self_excluded===true);
  for(const r of manifest.rows)check("manifest_row."+r.path,["path","bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===rowMap.get(r.path)?.[k]));
  pin("manifest.complete_body",read("SOURCE_MANIFEST.json"),rowMap.get("SOURCE_MANIFEST.json"));
  check("recipe.ordered_unique_55",recipe.rows.length===55&&new Set(recipe.rows.map(x=>x.path)).size===55);
  for(const r of recipe.rows){check("recipe.actual_binding."+r.path,same(r,rowMap.get(r.path)));pin("whole_recipe."+r.path,read(r.path),r);}
  pin("recipe.complete_body",read("AUTHOR_DATA_INPUT_RECIPE.json"),rowMap.get("AUTHOR_DATA_INPUT_RECIPE.json"));
  const c=json("EXACT_ENDPOINT_CONTRACT.json"), prior=json("parent_source/EXACT_ENDPOINT_CONTRACT.json"), retention=json("TYPE_RETENTION.json");
  const source=read(c.source.file),audit=read(c.audit.file),short=c.endpoint.split(".").at(-1);
  pin("source.complete",source,c.source);pin("audit.complete",audit,c.audit);
  check("source.fixed_identity",c.source.bytes===24338&&c.source.sha256==="2935cf3286b36b5c3ba6dea7242103376c4039d48ade026c45533d8b813b7b93");
  check("audit.fixed_identity",c.audit.bytes===19712&&c.audit.sha256==="9d2bc5e873679b57e92f4648954a0d5c4343d2e779e735310b8f27b068d9c18b");
  const mark="theorem "+short,ss=source.indexOf(mark)+mark.length,se=source.indexOf(" := by",ss);
  const as=audit.indexOf("\nexample")+"\nexample".length,ae=audit.indexOf(" := by",as);
  check("type.one_public_endpoint",source.split(mark).length===2&&ss>=mark.length&&se>ss);
  check("type.full_source_extraction",source.slice(ss,se)===c.complete_source_type&&c.complete_source_type.startsWith("\n"));
  check("type.full_literal_extraction",audit.slice(as,ae)===c.complete_literal_audit_type&&c.complete_literal_audit_type.startsWith("\n"));
  const names=[...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+) :/g)].map(x=>x[1]);
  check("type.seventeen_original_binders",same(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("type.fourteen_original_premises",same(names.filter(x=>!["t","d","L"].includes(x)),["ht","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("type.count_fields",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5);
  check("type.exact_original_telescope",c.public_telescope===prior.public_telescope&&retention.unchanged_telescope===c.public_telescope);
  check("type.telescope_delimiter_qualified",c.public_telescope_includes_trailing_colon_newline===true&&c.public_telescope.endsWith(" :\n"));
  check("type.five_original_implications",(retention.five_implication_prefix.match(/→/g)||[]).length===5);
  check("type.parent_source_whole",prior.complete_source_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.prior_source_conclusion&&c.retained_prior_source_type===prior.complete_source_type);
  check("type.parent_literal_whole",prior.complete_literal_audit_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.prior_literal_conclusion&&c.retained_prior_literal_audit_type===prior.complete_literal_audit_type);
  check("type.current_source_whole",c.complete_source_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.wrap_prefix+retention.prior_source_conclusion+retention.wrap_suffix+retention.new_conclusion);
  check("type.current_literal_whole",c.complete_literal_audit_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.wrap_prefix+retention.prior_literal_conclusion+retention.wrap_suffix+retention.new_conclusion);
  check("type.no_public_premise_added",same(c.additional_public_premises,[])&&retention.no_assumption_added===true);
  check("type.new_exact_conditional",c.new_conclusion===retention.new_conclusion&&c.new_conclusion.includes("columnSum d L 10 = 14")&&c.new_conclusion.includes("columnSum d L 14 = 3")&&c.new_conclusion.includes("columnSum d L 15 = 9")&&c.new_conclusion.includes("Q (columnSum d L) L 17 = 8")&&c.new_conclusion.includes("columnSum d L 18 = 3")&&c.new_conclusion.includes("Q (columnSum d L) L 19 = 13")&&c.new_conclusion.endsWith("Q (columnSum d L) L 20 ≠ 8)"));
  check("source.exact_import",same([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[prior.module]));
  check("source.exact_namespace",source.includes("namespace "+c.module+"\n")&&source.endsWith("end "+c.module+"\n"));
  check("source.no_hole_or_new_axiom",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(source));
  check("source.output_names_qualified",!/(?<![.A-Za-z0-9_])output\s*\(/.test(source));
  check("source.no_warning_suppression",!source.includes("linter.unusedVariables false"));
  check("source.axiom_command",source.includes("#print axioms "+short+"\n"));
  check("audit.exact_import",audit.startsWith("import "+c.module+"\n"));
  check("audit.full_direct_application",audit.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("audit.axiom_command",audit.includes("#print axioms "+c.endpoint));
  const copyMap=json("EXACT_PRIVATE_COPIES.json"),newMap=json("NEW_LEMMA_BINDINGS.json"),headers=json("DECLARATION_HEADERS.json"),api=json("CURRENT_API_BINDINGS.json");
  check("declarations.partition",copyMap.rows.length===8&&newMap.rows.length===1&&headers.headers.length===10&&headers.private_theorems===9&&headers.public_theorems===1&&headers.definitions===0);
  const actualDeclarations=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
  check("declarations.actual_count",actualDeclarations.length===10&&actualDeclarations.filter(x=>x[1]).length===9);
  check("declarations.unique_names",new Set(actualDeclarations.map(x=>x[2])).size===10);
  for(const h of headers.headers){
    const a=actualDeclarations.find(x=>x[2]===h.name);
    check("header.position."+h.name,!!a&&a.index===h.char_start&&H.utf8(source.slice(0,a.index)).length===h.byte_start);
    check("header.visibility."+h.name,!!a&&!!a[1]===h.private);
    check("header.exact."+h.name,source.slice(h.char_start,h.char_start+h.header.length)===h.header&&source.slice(h.char_start+h.header.length,h.char_start+h.header.length+2)===":=");
    pin("header.identity."+h.name,h.header,h.header_identity);
  }
  for(const r of copyMap.rows){
    const b=read(r.copy_file),provider=read(r.provider_file);
    pin("copy.whole."+r.name,b,r);
    if(b!==null){check("copy.current_span."+r.name,source.slice(r.target_char_start,r.target_char_start+b.length)===b);check("copy.current_utf8_offset."+r.name,H.utf8(source.slice(0,r.target_char_start)).length===r.target_byte_start);check("copy.private."+r.name,b.startsWith("private theorem "+r.name+" ")||b.startsWith("private theorem "+r.name+"\n"));}
    if(b!==null&&provider!==null){pin("copy.provider_whole."+r.name,provider,r.provider_identity);check("copy.provider_span."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+b.length)===b);check("copy.provider_utf8_offset."+r.name,H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);}
  }
  const helperNames=["future_ten_thirteen_eight_impossible"];
  check("new_helpers.exact_names",same(newMap.rows.map(x=>x.name),helperNames));
  const helper={};
  for(const r of newMap.rows){const b=read(r.copy_file);helper[r.name]=b;pin("new_helper.whole."+r.name,b,r);if(b!==null){check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+b.length)===b);check("new_helper.offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);check("new_helper.private_and_uncompiled."+r.name,b.startsWith("private theorem "+r.name)&&r.compiled===false);const e=b.indexOf(":=");pin("new_helper.header."+r.name,b.slice(0,e),r.header_identity);}}
  check("api.fifteen_primary_headers",api.count===15&&api.headers.length===15);
  for(const a of api.headers){pin("api.header."+a.name,a.header,a.header_identity);const p=read(a.provider_file);if(p!==null){pin("api.provider."+a.name,p,a.provider_identity);check("api.exact_span."+a.name,p.slice(a.provider_char_start,a.provider_char_start+a.header.length)===a.header);check("api.offset."+a.name,H.utf8(p.slice(0,a.provider_char_start)).length===a.provider_byte_start);}}
  check("api.accepted_classifier_reused",api.accepted_classifier_reproved===false);
  const composition=json("SOURCE_COMPOSITION.json"),future=read("new_helpers/future_ten_thirteen_eight_impossible.lean.txt");
  check("composition.eight_exact_copies_one_new",composition.copied_private_count===8&&composition.new_private_helpers.length===1&&composition.incoming_private_frame_copies===0);
  check("composition.no_extra_public_premise",same(composition.new_public_assumptions,[])&&composition.source_only===true);
  check("composition.existing_classifier",composition.accepted_profile_api==="two_nongrowth_profile_adjacent"&&composition.accepted_classifier_reproved===false);
  check("composition.author_and_Root_roles",composition.source_author==="/root/uniform_gluing"&&typeof composition.Root_scope==="string");
  const proof=source.slice(se+" := by".length,source.indexOf("\n#print axioms",se));
  check("public.complete_parent_first_conjunct",proof.includes("refine ⟨hPrevious, ?_⟩")&&proof.includes(prior.endpoint.split(".").slice(-2).join(".")));
  check("public.no_omega",!/\bomega\b/.test(proof)&&composition.public_proof_omega_calls===0);
  check("public.exact_parent_projection",proof.includes("have hBase := hPrevious.1.1.1.1")&&proof.includes("have hL23 : 23 ≤ L := (hBase.2 hUten hU14 hU15 hQ17eight).1"));
  check("public.Q18_same_branch",proof.includes("(hBase.1.1.2 hUten hU14 hU15).2 hQ17eight")&&proof.includes("have hQ18 : Q (columnSum d L) L 18 = 10")&&proof.includes("exact hThree.2.2.2"));
  check("public.impossible_two_branch",proof.includes("exact False.elim ((by decide : (2 : Nat) ≠ 3) (hTwo.1.symm.trans hU18three))"));
  check("public.same_canonical_chain",proof.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan")&&proof.includes("NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad")&&proof.includes("NormalizationBridge.admissible_next (R (columnSum d L) L) L hRad"));
  check("public.same_future_small",proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("public.exact_future_application",proof.includes("exact future_ten_thirteen_eight_impossible (Q (columnSum d L) L) L\n    hQad hBad hL23 hg h0 h1 hSmall hQ18 hQ19 hQ20"));
  check("public.no_incoming_reconstruction",!source.includes("private theorem actual_grand_three_frame")&&!proof.includes("Classical.choice"));
  const futureTokens=[
    "(h18 : q 18 = 10) (h19 : q 19 = 13) (h20 : q 20 = 8) : False",
    "let B := nextColumns q L","let C := nextColumns B (L + 1)",
    "change Admissible (L + 1) B at hB","change carry B (L + 1) = 0 at hB0","change carry C (L + 1) = 0 at hC0",
    "NormalizationBridge.admissible_next B (L + 1) hB",
    "two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1",
    "have ql19 : carry q 19 = 1","have ql20 : carry q 20 = 1","have ql21 : carry q 21 = 0",
    "have qh20 : carry q (L - 20) = 0","have qh19 : carry q (L - 19) = 1",
    "have b19 : B 19 = 5","have b20 : B 20 = 12",
    "B 21 = q 21 % 10 + 8 + carry q (L - 21)",
    "compatible_twelve_next_large (B 21) b21lower hCompat12",
    "have bl20 : carry B 20 = 0","have bl21 : carry B 21 = 1",
    "have bh20 : carry B ((L + 1) - 20) = 1",
    "have c19 : C 19 = 11 + carry B 19",
    "(B 19 + carry B ((L + 1) - 20)) % 10",
    "row_ng B (L + 1) 19 hB","have cl20 : carry C 20 = 1",
    "have c20 : C 20 = 4 + carry B ((L + 1) - 21)",
    "have hcuts : carry B ((L + 1) - 21) = 0 ∧",
    "carry C ((L + 1) - 21) = 0",
    "rw [de20, c20, cl20] at d20",
    "rw [bh21zero, b21] at h","rw [b21, bl21, bh22zero] at h",
    "rw [ch21zero, c21] at h","rw [row_low C 20, c20four, cl20]",
    "have d21 : nextColumns C (L + 1) 21 = 18",
    "rw [c21, cl21zero, ch22zero] at h",
    "exact (by decide : ¬ ((18 : Nat) ≤ 9)) hbad"
  ];
  for(let i=0;i<futureTokens.length;i++)check("future.exact_join."+i,future.includes(futureTokens[i]),futureTokens[i]);
  check("future.no_new_q17_hypothesis",!future.includes("q 17")&&!future.includes("h17"));
  check("future.physical_width",future.includes("(hL : 23 ≤ L)")&&future.includes("hsmall 21 (by omega)"));
  const closure=json("EXACT_SOURCE_CLOSURE.json"),pendingDoc=json("PENDING_DEPENDENCIES.json"),resolution=json("NATIVE_ADMISSION_RESOLUTION.json");
  const accepted=json(closure.accepted_manifest.file),graph=closure.graph;
  pin("accepted.manifest_whole",read(closure.accepted_manifest.file),closure.accepted_manifest);
  check("accepted.original_count59",accepted.imports.length===59&&new Set(accepted.imports.map(x=>x.module)).size===59&&closure.accepted_inputs===59);
  check("accepted.no_proof_reexecution",resolution.accepted_replays===0&&resolution.accepted_source_recompilations===0&&closure.no_accepted_proof_reexecution===true);
  for(const r of accepted.imports)check("accepted.source_graph."+r.module,same(graph[r.module],r.imports));
  check("closure.counts",Object.keys(graph).length===66&&closure.total_nodes===66&&closure.pending_dependencies===6&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.project_edges",Object.values(graph).flat().filter(x=>Object.hasOwn(graph,x)).length===103&&closure.project_edges===103);
  check("closure.standard_edges",Object.values(graph).flat().filter(x=>x==="Std"||x.startsWith("Std.")).length===5&&closure.standard_edges===5);
  const unknown=Object.values(graph).flat().filter(x=>!Object.hasOwn(graph,x)&&x!=="Std"&&!x.startsWith("Std."));
  check("closure.no_unknown_project_import",unknown.length===0);
  const reached=new Set(),active=new Set();let cycle=false;
  function visit(m){if(active.has(m)){cycle=true;return;}if(reached.has(m)||!Object.hasOwn(graph,m))return;active.add(m);for(const n of graph[m])visit(n);active.delete(m);reached.add(m);}
  visit(c.module);
  check("closure.reachable_exact66",reached.size===66&&[...reached].every(x=>Object.hasOwn(graph,x))&&!cycle);
  check("closure.target_import",same(graph[c.module],[prior.module])&&closure.target.module===c.module);
  for(const p of closure.pending_sources){const s=read(p.file);pin("pending_source.whole."+p.module,s,p);if(s!==null)check("pending_source.actual_imports."+p.module,same([...s.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),graph[p.module]));}
  check("pending.six_records",pendingDoc.dependencies.length===6&&pendingDoc.accepted_inputs===59);
  for(const p of pendingDoc.dependencies)check("pending.no_admission."+p.module,p.native_acceptance===null&&p.new_object===null);
  const residue=pendingDoc.dependencies.find(x=>x.source_commit==="ec8af6e33c4765f73a6039b1ce47ee4ba35984e4");
  check("pending.residue_review_not_fabricated",!!residue&&residue.independent_review===null&&residue.status==="UNCOMPILED_SOURCE_AWAITING_INDEPENDENT_REVIEW");
  check("pending.target_not_admitted",pendingDoc.target_native_acceptance===null&&pendingDoc.target_new_object===null&&resolution.target_native_acceptance===null&&closure.native_admission_inferred===false);
  const parentStatus=json("PARENT_SOURCE_STATUS.json");
  check("parent.frozen_candidate",parentStatus.parent_candidate==="a902d3efcb919a4bfbf7346b7934964d24e34bd0"&&parentStatus.parent_packet==="f6c67fb431e5444c72909f6c8ba62a15f20cf9b0");
  check("parent.frozen_pending_label_preserved",parentStatus.parent_independent_review===null&&parentStatus.parent_native_acceptance===null&&parentStatus.parent_suites_reexecuted===false);
  pin("parent.saved_author_report",read(parentStatus.parent_report.file),parentStatus.parent_report);
  pin("parent.saved_publication_report",read(parentStatus.parent_publication_report.file),parentStatus.parent_publication_report);
  const parentAuthor=json(parentStatus.parent_report.file),parentPublication=json(parentStatus.parent_publication_report.file);
  check("parent.saved_reports_not_reexecuted",parentAuthor.check_count===3098&&parentAuthor.failed.length===0&&parentPublication.check_count===2823&&parentPublication.failed.length===0);
  const authority=input.later_parent;
  check("later_parent.exact_locator",authority.review.commit==="081cf8d0ac1eb6d16c954ca61aedec04d54a4eae"&&authority.readback.commit==="bb69313f3f1fdc221d1dac3a467109ab5f871515");
  const parentReview=JSON.parse(authority.files["INDEPENDENT_SOURCE_REVIEW.json"]),parentBindings=JSON.parse(authority.files["INDEPENDENT_BINDINGS.json"]),parentReadback=JSON.parse(authority.files["SOURCE_READBACK.json"]);
  check("later_parent.whole_main",H.fingerprint(authority.files["INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="4845c19f88420422de7ac5eec3d23351007eb4681712d8542cbb68887abb523f");
  check("later_parent.whole_readback",H.fingerprint(authority.files["SOURCE_READBACK.json"]).sha256==="e44c7cff1389112d291700fddb4aaa8ca9a1c89b0d78b5cb496c71381342fb9a");
  check("later_parent.genuine_schema",parentReview.schema===1&&parentReview.status==="PASS_UNCOMPILED"&&parentReview.candidate.commit===parentStatus.parent_candidate);
  check("later_parent.source_audit_identity",same(parentReview.source,prior.source)&&same(parentReview.audit,prior.audit));
  check("later_parent.full_source_type",parentReview.complete_source_type===prior.complete_source_type&&parentReview.full_type===prior.complete_source_type);
  check("later_parent.full_literal_type",parentReview.complete_literal_audit_type===prior.complete_literal_audit_type&&parentReview.full_literal_type===prior.complete_literal_audit_type);
  check("later_parent.original_boundary",parentReview.original_binders===17&&parentReview.original_premises===14&&parentReview.original_conclusion_implications===5&&parentReview.public_telescope===prior.public_telescope);
  check("later_parent.no_native_promotion",parentReview.compiled===false&&parentReview.native_acceptance===null&&parentReview.new_object===null);
  check("later_parent.companion_join",same(parentBindings.candidate,parentReview.candidate)&&same(parentBindings.source_review,H.fingerprint(authority.files["INDEPENDENT_SOURCE_REVIEW.json"])));
  check("later_parent.completed_readback",parentReadback.review.commit===authority.review.commit&&parentReadback.status==="PASS_COMPLETE_SAVED_REVIEW_READBACK"&&parentReadback.whole_readbacks.length===23);
  check("later_parent.original_source_frozen",pendingDoc.dependencies.find(x=>x.source_commit===parentStatus.parent_candidate).independent_review===null);
  const admitted=read(resolution.latest_admission.file);pin("accepted.latest_admission",admitted,resolution.latest_admission);
  if(admitted!==null){const a=JSON.parse(admitted);check("accepted.latest_actual_status",a.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL");}
  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json");
  check("role.source_author",role.source_author==="/root/uniform_gluing");
  for(const k of ["Lean_executions","accepted_proof_replays","controller_executions","models_executed","original_endpoint_requests","project_helper_executions","ref_updates"])check("role.zero."+k,role[k]===0);
  check("role.no_self_approval",role.current_independent_review===null&&role.native_acceptance===null&&role.portable_wrapper_executed===false);
  check("status.uncompiled",status.status==="COMPLETE_UNCOMPILED_SOURCE_READY_FOR_INDEPENDENT_REVIEW"&&status.current_source_independent_review===null&&status.current_native_acceptance===null&&status.current_object===null);
  check("status.scope",status.accepted_inputs===59&&status.pending_dependencies===6&&status.new_modules===1&&status.endpoints===1&&status.nodes===66&&status.project_edges===103&&status.standard_edges===5);
  const saved=read("AUTHOR_DATA_CHECKS.json");
  pin("author.saved_whole",saved,rowMap.get("AUTHOR_DATA_CHECKS.json"));
  const authorReport=JSON.parse(saved);
  check("author.current_2245",authorReport.check_count===2245&&authorReport.failed.length===0&&authorReport.status==="PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED");
  check("author.current_report_byte_exact",saved===input.author_reproduced_text);
  check("checks.unique",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_DATA":pending.length?"PENDING_WHOLE_INPUTS":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate:"0820a6fbce9f3c34ac51af6cfe98476846c153ab",check_count:checks.length,failed,pending,checks,coverage:{whole_recipe_inputs:55,actual_git_leaves:721,private_copies:8,new_private_helpers:1,full_public_endpoint:1,original_binders:17,original_premises:14,original_conclusion_implications:5},Lean_executions:0,models_executed:0,controller_executions:0,native_executions:0,original_requests:0,historical_suites_rerun:0};
}
