"use strict";
function verifyQ17ProfileSource(input,H){
 const {files,git,bindings,side}=input,checks=[];
 const add=(id,pass)=>checks.push({id,pass:pass===true}),eq=(a,b)=>H.canon(a)===H.canon(b),B=p=>{if(typeof files[p]!=="string")throw Error("Missing whole text "+p);return files[p];},J=p=>JSON.parse(B(p)),fp=s=>H.fingerprint(s);
 const root="research/checkpoints/f86-fourteen-three-nine-q17-eight-twentieth-profile-source-20261225";
 add("commit.current",git.raw.sha==="7e34a365d96038bbf8cc1e872f0b019872a005cb");
 add("commit.whole_tree",git.raw.tree.sha==="b6a535098287a78e16ea44bb045a947af3242d7f");
 add("commit.sole_early_parent",eq(git.raw.parents.map(x=>x.sha),["e54381bfd655c79121a5558790d26a19a9445ed7"]));
 add("packet.complete",git.packet.sha==="f47dcd1b26b125feda4c5d68f7c9b195ae53045a"&&git.packet.truncated===false);
 const actual=git.packet.tree.filter(x=>x.type==="blob"),manifest=J("SOURCE_MANIFEST.json");
 const all=[...manifest.rows,{path:"SOURCE_MANIFEST.json",...fp(B("SOURCE_MANIFEST.json"))}];
 add("packet.actual518",actual.length===518&&new Set(actual.map(x=>x.path)).size===518&&all.length===518&&new Set(all.map(x=>x.path)).size===518);
 for(const r of all){const a=actual.find(x=>x.path===r.path);add("actual_identity:"+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);}
 add("packet.reconstructed_whole",H.buildGitTree(all,H).sha===git.packet.sha);
 const body=J("BODY_BINDINGS.json");add("body_maps.self_exclusions",body.rows.length===516&&eq(body.excludes,["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]));
 add("body_maps.exact_projection",body.rows.every(r=>{const a=all.find(x=>x.path===r.path);return !!a&&r.bytes===a.bytes&&r.sha256===a.sha256&&r.git_blob_sha1===a.git_blob_sha1&&r.mode===a.mode;}));
 add("body_maps.actual_own_graft_counts",body.current_own_body_count===54&&body.graft_body_count===462);
 for(const r of bindings){const p=fp(B(r.path)),a=actual.find(x=>x.path===r.path);add("whole_body:"+r.path,!!a&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&a.sha===p.git_blob_sha1&&a.size===p.bytes&&a.mode===p.mode);}
 const grafts=J("INPUT_GRAFTS.json").grafts,gb=J("GRAFT_BODY_BINDINGS.json"),ge=J("GRAFT_ACTUAL_EVIDENCE.json");
 add("grafts.three_physical_trees",grafts.length===3&&gb.rows.length===462);
 for(const g of grafts){
   const a=git.packet.tree.find(x=>x.path===g.prefix),raw=git.graft_raw[g.prefix],spine=git.spines[g.prefix],er=ge[g.prefix].raw_commit;
   add("graft.physical_subtree:"+g.prefix,!!a&&a.type==="tree"&&a.sha===g.packet);
   add("graft.actual_commit:"+g.prefix,raw.sha===g.commit&&raw.tree.sha===er.tree.sha&&eq(raw.parents.map(x=>x.sha),er.parents.map(x=>x.sha)));
   add("graft.actual_path:"+g.prefix,spine.length===3&&spine.at(-1).child===g.packet);
   const rel=gb.rows.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({...x,path:x.path.slice(g.prefix.length+1)}));
   add("graft.exact_identity_reuse:"+g.prefix,rel.length===g.leaves&&H.buildGitTree(rel,H).sha===g.packet);
 }
 const curSp=git.spines.current,oldSp=git.spines.early;
 for(let i=0;i<3;i++)add("outside_packet_unchanged:"+i,eq(curSp[i].tree.filter(x=>x.path!==curSp[i].selected),oldSp[i].tree.filter(x=>x.path!==oldSp[i].selected)));
 add("current_path_spine",curSp.length===3&&curSp.at(-1).child===git.packet.sha);
 const early=J("EARLY_PUBLICATION.json"),old=early.actual_packet.tree.filter(x=>x.type==="blob");
 add("early.actual_commit_and_path",git.early_raw.sha===early.raw_commit.sha&&git.early_raw.tree.sha===early.raw_commit.tree.sha&&oldSp.at(-1).child===early.actual_packet.sha);
 add("early.seven_identity_rows",old.length===7&&H.buildGitTree(old.map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha})),H).sha===early.actual_packet.sha);
 const adds=actual.filter(x=>!old.some(y=>y.path===x.path)),mods=actual.filter(x=>old.some(y=>y.path===x.path&&(y.sha!==x.sha||y.mode!==x.mode||y.size!==x.size))),dels=old.filter(x=>!actual.some(y=>y.path===x.path));
 add("exact_current_delta",adds.length===511&&mods.length===1&&mods[0].path==="TYPE_RETENTION.json"&&dels.length===0);
 add("capped_normal_listing_qualified",git.normal.files.length===300&&actual.length>git.normal.files.length);
 const correction=J("TYPE_RETENTION_PATH_CORRECTION.json"),oldRet=J(correction.historical_file),ret=J("TYPE_RETENTION.json");
 add("type_locator_metadata_only",eq({...oldRet,prior_contract_file:"parent_source/EXACT_ENDPOINT_CONTRACT.json"},ret)&&correction.source_changes===0&&correction.audit_changes===0);
 add("type_locator_preserved_original",fp(B(correction.historical_file)).git_blob_sha1===old.find(x=>x.path==="TYPE_RETENTION.json").sha);
 add("early_source_audit_bytes_exact",["draft/OuterElevenTenEightSeventeenFourteenThreeNineQ17EightTwentiethProfileSupport.lean.txt","draft/FullTypeAudit.lean.txt"].every(p=>old.find(x=>x.path===p)?.sha===fp(B(p)).git_blob_sha1));
 const readback=JSON.parse(side["SOURCE_READBACK.json"]),sideGit=JSON.parse(side["ACTUAL_GIT_EVIDENCE.json"]),publication=JSON.parse(side["PUBLICATION_DATA_CHECKS.json"]);
 add("author_sidecar.actual_parent",git.side_raw.sha==="81c5e02d57c3231b4a1a369c2267a25ebc0d1b2b"&&eq(git.side_raw.parents.map(x=>x.sha),[git.raw.sha]));
 add("author_sidecar.exact_eight_additions",git.side_normal.files.length===8&&git.side_normal.files.every(x=>x.status==="added"&&x.filename.startsWith(root.replace("-source-20261225","-source-readback-20261225")+"/")));
 add("author_sidecar.complete_bytes",git.side_normal.files.every(x=>{const p=x.filename.split("/").at(-1);return typeof side[p]==="string"&&fp(side[p]).git_blob_sha1===x.sha;}));
 add("author_sidecar.actual_packet_join",eq(sideGit.actual_packet.tree,git.packet.tree)&&sideGit.actual_packet.sha===git.packet.sha&&sideGit.raw_commit.sha===git.raw.sha);
 add("author_sidecar.full_tree_claims",readback.all_actual_file_identities===518&&readback.all_actual_tree_identities===90&&readback.current_native_acceptance===null);
 add("author_sidecar.recorded_publication_not_rerun",publication.check_count===2203&&publication.failed.length===0);

 const c=J("EXACT_ENDPOINT_CONTRACT.json"),prior=J("parent_source/EXACT_ENDPOINT_CONTRACT.json"),source=B(c.source.file),audit=B(c.audit.file),priorSource=B("parent_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineQ17EightTwentiethSupport.lean.txt"),priorAudit=B("parent_source/draft/FullTypeAudit.lean.txt");
 const short=c.endpoint.split(".").at(-1),sourceMark="theorem "+short,si=source.indexOf(sourceMark)+sourceMark.length,se=source.indexOf(" := by",si),ai=audit.indexOf("\nexample")+8,ae=audit.indexOf(" := by",ai);
 const oldMark="theorem "+prior.endpoint.split(".").at(-1),osi=priorSource.indexOf(oldMark)+oldMark.length,ose=priorSource.indexOf(" := by",osi),oai=priorAudit.indexOf("\nexample")+8,oae=priorAudit.indexOf(" := by",oai);
 add("source.exact_26273",fp(source).bytes===26273&&fp(source).sha256==="084d8977604c24096f5e38bb4922865c065ba6d29e1d66f75fb7dec6694af7ce");
 add("audit.exact_18863",fp(audit).bytes===18863&&fp(audit).sha256==="f7236129bb8a02fe899a5e72a4da61239377b3b1e373af50bc73ec18f85e5ee3");
 add("source.actual_full_type",source.slice(si,se)===c.complete_source_type);
 add("audit.actual_full_literal_type",audit.slice(ai,ae)===c.complete_literal_audit_type);
 add("prior.actual_complete_source_type",priorSource.slice(osi,ose)===prior.complete_source_type);
 add("prior.actual_complete_literal_type",priorAudit.slice(oai,oae)===prior.complete_literal_audit_type);
 add("types.complete_prior_source_retained",c.complete_source_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.wrap_prefix+ret.prior_source_conclusion+ret.wrap_suffix+ret.new_conclusion&&prior.complete_source_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.prior_source_conclusion);
 add("types.complete_prior_literal_retained",c.complete_literal_audit_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.wrap_prefix+ret.prior_literal_conclusion+ret.wrap_suffix+ret.new_conclusion&&prior.complete_literal_audit_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.prior_literal_conclusion);
 add("types.same_original_telescope",c.public_telescope===prior.public_telescope&&c.public_telescope===ret.unchanged_telescope&&c.public_telescope.startsWith("\n")&&c.public_telescope.endsWith(" :\n"));
 const names=[...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+) :/g)].map(x=>x[1]);
 add("types.actual17_binders",eq(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 add("types.14_proof_premises",names.length-3===14&&c.original_premises===14&&c.original_binders===17);
 add("types.five_implications",ret.five_implication_prefix==="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"&&c.original_conclusion_implications===5);
 const addition="    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →\n      Q (columnSum d L) L 17 = 8 →\n      (Q (columnSum d L) L 19 = 12 → Q (columnSum d L) L 20 ≠ 9) ∧\n      (Q (columnSum d L) L 19 = 13 → Q (columnSum d L) L 20 ≠ 18) ∧\n      (columnSum d L 18 = 3 → Q (columnSum d L) L 19 = 13 →\n        columnSum d L 20 = 10 ∨ columnSum d L 20 = 11))";
 add("types.exact_new_conclusion",ret.new_conclusion===addition&&c.new_conclusion===addition);
 add("types.no_new_public_premise",Array.isArray(c.additional_public_premises)&&c.additional_public_premises.length===0);
 add("source.sole_actual_parent_import",eq([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[prior.module]));
 add("audit.imported_current_target",audit.startsWith("import "+c.module+"\n")&&audit.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 add("audit.single_full_example",audit.split("\nexample").length===2&&!audit.includes("intro t ht"));
 add("source.no_proof_escape",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b)/.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(source));
 add("source.strict_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!source.includes("linter.unusedVariables false"));
 add("source.qualified_decimal_output",!/(?<![.A-Za-z0-9_])output\s*\(/.test(source));
 const headers=J("DECLARATION_HEADERS.json"),actualDecl=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
 add("declarations.exact14_13_1",actualDecl.length===14&&actualDecl.filter(x=>x[1]).length===13&&headers.count===14&&headers.private_theorems===13&&headers.public_theorems===1);
 for(const r of headers.headers){const h=source.slice(r.char_start,source.indexOf(":=",r.char_start));add("declaration_header:"+r.name,h===r.header&&fp(h).sha256===r.header_identity.sha256);}
 const copies=J("EXACT_PRIVATE_COPIES.json");
 add("copies.exact_seven_names",eq(copies.rows.map(x=>x.name),["seven_index","actual_growing_data","row_bit","row_high","row_low","row_ng","row_grow"]));
 for(const r of copies.rows){const b=B(r.copy_file),provider=B(r.provider_file);add("private_copy.source_and_provider:"+r.name,source.slice(r.target_char_start,r.target_char_start+b.length)===b&&provider.slice(r.provider_char_start,r.provider_char_start+b.length)===b);add("private_copy.whole_identity:"+r.name,fp(b).sha256===r.sha256&&fp(b).git_blob_sha1===r.git_blob_sha1);}
 const newer=J("NEW_LEMMA_BINDINGS.json"),newNames=["compatible_two_next_small","future_twelve_nine_impossible","future_thirteen_eighteen_impossible","one_low_high_zero_zero_support","thirteen_row_selection","actual_thirteen_twenty_support"];
 add("new_helpers.exact_six_names",eq(newer.rows.map(x=>x.name),newNames));
 for(const r of newer.rows){const b=B(r.copy_file);add("new_helper.full_span:"+r.name,source.slice(r.char_start,r.char_start+b.length)===b&&fp(b).sha256===r.sha256&&fp(b).git_blob_sha1===r.git_blob_sha1&&r.compiled===false);}
 const api=J("CURRENT_API_BINDINGS.json");add("API.exact16",api.count===16&&api.headers.length===16);
 for(const r of api.headers){const provider=B(r.provider_file);add("API.whole_provider:"+r.name,fp(provider).sha256===r.provider_identity.sha256&&fp(provider).bytes===r.provider_identity.bytes);add("API.exact_header:"+r.name,provider.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header&&fp(r.header).sha256===r.header_identity.sha256);}
 const profile=J("ACCEPTED_PROFILE_API.json"),accepted=J(profile.accepted_manifest);
 add("accepted.exact59_manifest",accepted.imports.length===59&&fp(B(profile.accepted_manifest)).sha256==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
 for(const r of profile.accepted_records){const record=accepted.imports.find(x=>x.module===r.module),s=profile.whole_sources.find(x=>x.module===r.module);add("accepted.original_API_record:"+r.module,eq(record,r)&&fp(B(s.file)).sha256===r.source.sha256&&fp(B(s.file)).bytes===r.source.bytes&&r.object.bytes>0&&r.original_acceptance.new_ledger_membership===false);}
 add("accepted.no_classifier_rederivation",profile.classification_reproved===false&&profile.accepted_proofs_reexecuted===false&&profile.accepted_records.length===2);

 const closure=J("EXACT_SOURCE_CLOSURE.json"),oldClosure=J("parent_source/EXACT_SOURCE_CLOSURE.json");
 const graph=closure.graph,nodes=Object.keys(graph),project=Object.values(graph).flat().filter(x=>Object.hasOwn(graph,x)),standard=Object.values(graph).flat().filter(x=>!Object.hasOwn(graph,x));
 add("closure.exact63_100_5",nodes.length===63&&project.length===100&&standard.length===5&&standard.every(x=>x==="Std")&&closure.total_nodes===63&&closure.project_edges===100&&closure.standard_edges===5);
 add("closure.accepted59_pending3_target1",closure.accepted_inputs===59&&closure.pending_dependencies===3&&closure.new_modules===1&&closure.endpoints===1&&Object.keys(closure.accepted_graph).length===59&&Object.keys(closure.pending_graph).length===3);
 for(const r of accepted.imports)add("closure.accepted_imports:"+r.module,eq(graph[r.module],r.imports)&&eq(closure.accepted_graph[r.module],r.imports));
 add("closure.prior_graph_unchanged",Object.keys(oldClosure.graph).length===62&&Object.entries(oldClosure.graph).every(([m,imports])=>eq(graph[m],imports)));
 add("closure.only_new_target_edge",eq(Object.keys(graph).filter(x=>!Object.hasOwn(oldClosure.graph,x)),[c.module])&&eq(graph[c.module],[prior.module]));
 const seen=new Set(),active=new Set();let cycle=false;function visit(m){if(active.has(m)){cycle=true;return;}if(seen.has(m))return;seen.add(m);active.add(m);for(const x of graph[m]||[])if(Object.hasOwn(graph,x))visit(x);active.delete(m);}visit(c.module);
 add("closure.fully_reachable_acyclic",seen.size===63&&!cycle);
 for(const r of closure.pending_sources){const s=B(r.file);add("closure.pending_whole_source:"+r.module,fp(s).sha256===r.sha256&&fp(s).git_blob_sha1===r.git_blob_sha1&&eq([...s.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),graph[r.module]));}
 const pending=J("PENDING_DEPENDENCIES.json"),resolution=J("NATIVE_ADMISSION_RESOLUTION.json");
 add("pending.no_objects_or_native_promotion",pending.dependencies.length===3&&pending.dependencies.every(x=>x.native_acceptance===null&&x.new_object===null)&&pending.target_native_acceptance===null&&pending.target_new_object===null&&closure.native_admission_inferred===false);
 add("accepted.latest_original_authority_exact",resolution.accepted_count===59&&resolution.latest_admission.commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad"&&fp(B(resolution.latest_admission.file)).sha256===resolution.latest_admission.sha256&&fp(B(resolution.latest_admission.file)).git_blob_sha1===resolution.latest_admission.git_blob_sha1);
 add("accepted.restore_only_boundary",resolution.accepted_replays===0&&resolution.accepted_source_recompilations===0&&resolution.original_endpoint_requests===0&&resolution.target_native_acceptance===null&&closure.no_accepted_proof_reexecution===true);
 const parentReview=J("parent_review/INDEPENDENT_SOURCE_REVIEW.json"),parentBinding=J("CURRENT_PARENT_REVIEW_BINDING.json");
 add("parent.genuine_current_receipt",parentReview.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED"&&parentReview.candidate==="f576785cac084762f8e871f856298e1219d0fa58"&&parentBinding.authority.commit===git.graft_raw.parent_review.sha&&fp(B(parentBinding.authority.report_file)).sha256===parentBinding.authority.sha256);
 add("parent.actual_whole_source_audit_types",parentReview.complete_source_type===prior.complete_source_type&&parentReview.complete_literal_audit_type===prior.complete_literal_audit_type&&parentReview.source.sha256===fp(priorSource).sha256&&parentReview.audit.sha256===fp(priorAudit).sha256);
 add("parent.original_contract_same",parentReview.original_binders===17&&parentReview.original_premises===14&&parentReview.original_conclusion_implications===5&&parentReview.public_telescope===c.public_telescope&&parentReview.additional_public_premises.length===0);
 add("parent.historical_suites_not_reexecuted",parentBinding.independent_checks===77&&parentBinding.author_checks_reproduced_by_Root===1541&&parentBinding.current_author_reexecuted_parent_suites===false);
 add("parent.latest_case_qualification_separate",parentBinding.latest_separate_Case_status.Case_current_changed_source==="a223cfcb0f566c413e8e4d089dd08f42aa564d7f"&&parentBinding.latest_separate_Case_status.Case_genuine_source_review==="ff9289c85543b7c981d1df0e3806e03d834065e9"&&parentBinding.latest_separate_Case_status.Case_Root_authentication==="c6d9a34677281d485aa4c463891a9e193bb87335"&&parentBinding.latest_separate_Case_status.Case_native_acceptance===null&&pending.dependencies[0].source_commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");

 const helper=n=>B("new_helpers/"+n+".lean.txt");
 for(const n of ["future_twelve_nine_impossible","future_thirteen_eighteen_impossible"]){const s=helper(n),h=s.slice(0,s.indexOf(" := by"));add("math.same_q_B_C_D_frame:"+n,h.includes("(hB : Admissible (L + 1) (nextColumns q L))")&&h.includes("(hB0 : carry (nextColumns q L) (L + 1) = 0)")&&h.includes("(hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)")&&h.includes("nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9"));add("math.internal_width_no_q18_premise:"+n,h.includes("(hL : 23 ≤ L)")&&!/q 18|h18/.test(h));add("math.exact_profile_at_grown_width:"+n,s.includes("two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1")&&s.includes("hB0 hC0 hsmall 20 (by omega)"));add("math.explicit_B_aliases:"+n,s.includes("change Admissible (L + 1) B at hB")&&s.includes("change carry B (L + 1) = 0 at hB0")&&s.includes("change carry (nextColumns B (L + 1)) (L + 1) = 0 at hC0"));}
 const small=helper("compatible_two_next_small"),twelve=helper("future_twelve_nine_impossible"),thirteen=helper("future_thirteen_eighteen_impossible"),scalar=helper("one_low_high_zero_zero_support"),actualScalar=helper("actual_thirteen_twenty_support"),select=helper("thirteen_row_selection");
 add("math.accepted_compatible_classifier",small.includes("(h : Compatible 2 x) : x ≤ 7")&&small.includes("change labelClass x = 0 ∨ labelClass x = 1 at hc")&&small.includes("all_goals revert hc")&&small.includes("all_goals decide"));
 add("math.twelve_nine_reflected_cut",twelve.includes("have b20 : B 20 = 2 + carry q (L - 20)")&&twelve.includes("have qh20 : carry q (L - 20) = 0")&&twelve.includes("have qh21 : carry q (L - 21) = 0")&&twelve.includes("have b21 : B 21 = (q 21 + 1) % 10 + 9")&&twelve.includes("compatible_two_next_small (B 21) hCompat"));
 add("math.thirteen_eighteen_residue",thirteen.includes("have b20 : B 20 = 13")&&thirteen.includes("have hmod : B 20 % 5 ≠ 3 := hCompat.2.2.1")&&thirteen.includes("exact hmod (by decide)"));
 const scalarHeader=scalar.slice(0,scalar.indexOf(" := by"));
 add("math.scalar_no_hidden_bound",scalarHeader.includes("(u v w q a b c : Nat)")&&scalarHeader.includes("(ha : a ≤ 1)")&&!/b ≤ 1|c ≤ 1|u ≤ 18/.test(scalarHeader));
 add("math.scalar_concrete_modulo_reduction",scalar.includes("rw [Nat.mod_eq_of_lt hvLow, Nat.mod_eq_of_lt hvHigh] at hw")&&scalar.includes("have hNotNine : v ≠ 9")&&scalar.includes("have hv3 : v ≤ 3")&&scalar.includes("exact False.elim (hq18 hqeq)"));
 add("math.row_selection_exact_nine_cases",select.includes("EightThreeNineteenthRows x v w q a b c")&&select.includes("x = 6 ∧ v = 13 ∧ w = 6 ∧ a = 1 ∧ b = 0 ∧ c = 0")&&select.includes("rcases hs with h | h | h | h | h | h | h | h | h"));
 add("math.actual_scalar_three_same_rows",actualScalar.includes("(hU : Admissible L U) (hT : Admissible L (T U L))")&&actualScalar.includes("(hR : Admissible L (R U L))")&&actualScalar.includes("row_high U L 20")&&actualScalar.includes("row_high (T U L) L 20")&&actualScalar.includes("row_high (R U L) L 20"));
 add("math.actual_scalar_low_and_reflected_indices",actualScalar.includes("(hUl : carry U 20 = 0) (hTl : carry (T U L) 20 = 1)")&&actualScalar.includes("(hRl : carry (R U L) 20 = 0)")&&actualScalar.includes("(L - 20)")&&actualScalar.includes("(L - 21)")&&actualScalar.includes("exact one_low_high_zero_zero_support"));
 const proof=source.slice(se+7,source.indexOf("\n#print axioms",se));
 add("public.entire_previous_proof_retained",proof.includes("refine ⟨hPrevious, ?_⟩")&&proof.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&proof.includes("hUfour hUfive hUseven hUeight hUnine"));
 add("public.width_derived_from_previous",proof.includes("obtain ⟨hL23, _hRowsTwo, hRowsThree⟩ := hOld.2 hUten hU14 hU15 hQ17eight"));
 add("public.same_actual_growing_history",proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal")&&proof.includes("(Q (columnSum d L) L) L hQad hBad hL23 hg h0 h1 hSmall h19 h20"));
 add("public.low20_derived_from_same19",proof.includes("change (columnSum d L 19 + carry (columnSum d L) 19) / 10 = 0")&&proof.includes("change (T (columnSum d L) L 19 + carry (T (columnSum d L) L) 19) / 10 = 1")&&proof.includes("change (R (columnSum d L) L 19 + carry (R (columnSum d L) L) 19) / 10 = 0"));
 add("public.no_strengthened_or_independent_witness",proof.includes("(hNoEighteen hQ19) hUl20 hTl20 hRl20 hUh20 hTh20 hRh20")&&!/\bClassical\.choose\b|\baxiom\b|\bsorry\b/.test(proof));

 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),report=J("AUTHOR_DATA_CHECKS.json"),reproduction=input.author_reproduction;
 add("author.current_exact1868",report.check_count===1868&&report.failed.length===0&&reproduction.whole_report_exact===true&&reproduction.check_count===1868&&reproduction.identity.sha256===fp(B("AUTHOR_DATA_CHECKS.json")).sha256&&fp(B("AUTHOR_DATA_CHECKS.json")).sha256==="754933e0085837767b5b1397c9a68a4e100850a4a6b9040ea61c05611210182a");
 add("author.current_recipe62_plus_recipe",recipe.rows.length===62&&recipe.recipe_read_separately===true&&recipe.rows.every(r=>typeof files[r.path||r.file]==="string"));
 const selector=J("author_history/AXIOM_SELECTOR_CORRECTION.json"),initial=J(selector.initial_report);
 add("history.actual_initial_selector_failure",initial.check_count===1853&&initial.failed.length===1&&initial.failed[0].name==="source.full_axiom_command"&&selector.source_changes===0&&selector.audit_changes===0);
 add("history.valid_namespace_axiom_command",source.includes("namespace "+c.module)&&source.includes("#print axioms "+short+"\n")&&selector.after.includes("source.local_axiom_command_in_current_namespace"));
 const role=J("ROLE_AND_EXECUTION_BOUNDARY.json"),ownership=J("CURRENT_OWNERSHIP.json"),claim=J("CURRENT_CLAIM_SNAPSHOT.json"),final=J("FINAL_STATUS.json");
 add("roles.independent_source_only",role.author==="/root/uniform_gluing"&&role.root_owns_native_and_original_intake===true&&role.independent_review===null&&role.native_acceptance===null&&input.reviewer==="/root/audit_existing");
 add("execution.zero_project_native_model_original_ref",["accepted_proof_replays","accepted_source_compilations","controller_executions","lean_executions","model_evaluations","original_endpoint_requests","project_helper_executions","ref_updates"].every(k=>role[k]===0)&&role.portable_wrappers_executed===false);
 add("ownership.historical_issuance_not_live",ownership.current_fence===2&&ownership.frozen_snapshot_is_not_live_assertion===true&&ownership.native_authority_delegated===false&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.taskId===ownership.task);
 add("final.no_native_or_control_approval",final.native_acceptance===null&&final.new_object===null&&final.source_review===null&&parentReview.compiled===false&&parentBinding.compiled===false);
 add("checks.unique_ids",new Set(checks.map(x=>x.id)).size===checks.length);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_Q17_EIGHT_PROFILE_INDEPENDENT_SOURCE_DATA":"PASS_Q17_EIGHT_PROFILE_INDEPENDENT_SOURCE_DATA",candidate:git.raw.sha,reviewer:input.reviewer,phase:"STATIC_SOURCE_REVIEW_ONLY",check_count:checks.length,failed,checks,scope:{accepted_inputs:59,pending_dependencies:3,new_modules:1,endpoints:1,total_nodes:63,project_edges:100,standard_edges:5},compiled:false,native_acceptance:null};
}
