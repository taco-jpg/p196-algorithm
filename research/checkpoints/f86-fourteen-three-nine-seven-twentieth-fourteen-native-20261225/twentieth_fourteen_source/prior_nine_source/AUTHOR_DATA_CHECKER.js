"use strict";
function verifyTwentiethNinePacket(files,H){
 const checks=[],ok=(id,x)=>checks.push({id,passed:x===true}),eq=(id,a,b)=>ok(id,H.canon(a)===H.canon(b)),J=p=>JSON.parse(files[p]);
 const pin=(id,s,b)=>{const x=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(b[k]!==undefined)eq(id+"_"+k,x[k],b[k]);};
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),bindings=J("DATA_INPUT_BINDINGS.json");
 eq("exact_input_order",Object.keys(files),recipe.paths);eq("unique_input_paths",new Set(recipe.paths).size,recipe.paths.length);
 for(const p of recipe.paths){ok("whole_text:"+p,typeof files[p]==="string");if(bindings.files[p])pin("input:"+p,files[p],bindings.files[p]);}
 const types=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json"),s=files[types.source.file],a=files[types.audit.file],prior=J("twentieth_source/PUBLIC_TYPES.json"),review=J("twentieth_review/INDEPENDENT_SOURCE_REVIEW.json");
 pin("current_source",s,types.source);pin("current_audit",a,types.audit);
 eq("frozen_source_sha",H.fingerprint(s).sha256,"a4989ec3d475ef8902d1ac25b1949cabd11fa62eb9ad43f5a40f8a369da753be");eq("frozen_audit_sha",H.fingerprint(a).sha256,"e570be2242d9c7839a6183407f655f6bfb8d172f3f1f5ccddd1b792cc6c73d97");
 const sn=types.endpoint.split(".").at(-1),ss=s.indexOf("theorem "+sn),aa=a.indexOf("\nexample");
 eq("actual_complete_source_type",s.slice(ss+("theorem "+sn).length,s.indexOf(" := by",ss)),types.complete_source_type);
 eq("actual_complete_literal_type",a.slice(aa+8,a.indexOf(" := by",aa)),types.complete_literal_audit_type);
 eq("original_telescope_exact",types.public_telescope,prior.public_telescope);eq("genuine_prior_telescope",types.public_telescope,review.public_telescope);
 const prefix=types.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n    ";
 eq("prior_source_full",types.prior_complete_source_type,prior.complete_source_type);eq("prior_literal_full",types.prior_complete_literal_audit_type,prior.complete_literal_audit_type);
 eq("whole_source_extension",types.complete_source_type,prefix+"(\n    "+prior.complete_source_type.slice(prefix.length)+"\n    ) ∧\n    "+types.new_appendix);
 eq("whole_literal_extension",types.complete_literal_audit_type,prefix+"(\n    "+prior.complete_literal_audit_type.slice(prefix.length)+"\n    ) ∧\n    "+types.new_literal_appendix);
 eq("same_added_conclusion",types.new_appendix,types.new_literal_appendix);
 eq("exact_selected_exclusion",types.new_appendix,"(columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →\n      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →\n      columnSum d L 20 ≠ 9 ∧\n      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)");
 let depth=0,start=0;const names=[];for(let i=0;i<types.public_telescope.length;i++){if(types.public_telescope[i]==="("){if(!depth)start=i+1;depth++;}else if(types.public_telescope[i]===")"){depth--;if(!depth)names.push(types.public_telescope.slice(start,i).split(":")[0].trim());}}
 eq("full17_binder_order",names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);eq("proof_premises14",names.filter(x=>x.startsWith("h")).length,14);
 eq("counts17_14_5_0",[types.original_binders,types.original_premises,types.conclusion_implications,types.additional_public_premises],[17,14,5,0]);
 eq("scope_counts",[scope.original_binders,scope.original_premises,scope.conclusion_implications,scope.additional_public_premises],[17,14,5,0]);

 eq("one_import",s.split("\n").filter(x=>x.startsWith("import ")),["import "+prior.module]);ok("audit_imports_current",a.startsWith("import "+types.module+"\n"));
 ok("audit_complete_application",a.includes(" := by\n  exact "+types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));ok("no_duplicate_audit_intro",!/\n\s*intro\b/.test(a));
 for(const [label,body]of [["source",s],["audit",a]])eq(label+"_print_axioms",[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[types.endpoint]);
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms[^\n]*/gm,"");
 ok("no_holes_custom_axioms_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(code));ok("no_unqualified_output",!/(?<![A-Za-z0-9_.])output\s/.test(code));ok("strict_options_retained",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));
 const copies=J("EXACT_PRIVATE_COPIES.json");eq("copies29",copies.copies.length,29);
 for(const x of copies.copies){const from=files[x.supplier_file],cb=s.slice(x.current_char_start,x.current_char_end),ob=from.slice(x.supplier_char_start,x.supplier_char_end);eq("copy_exact:"+x.name,cb,ob);pin("copy_pin:"+x.name,cb,x);eq("copy_current_byte_start:"+x.name,H.utf8(s.slice(0,x.current_char_start)).length,x.current_byte_start);eq("copy_supplier_byte_start:"+x.name,H.utf8(from.slice(0,x.supplier_char_start)).length,x.supplier_byte_start);ok("copy_current_unique:"+x.name,s.split(cb).length===2);}
 const headers=J("DECLARATION_HEADERS.json");eq("all32_declarations",headers.headers.length,32);eq("actual_names",[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),headers.headers.map(x=>x.name));
 for(const x of headers.headers){ok("actual_header:"+x.name,s.split(x.header+" :=").length===2);pin("header:"+x.name,x.header,x.header_identity);}
 const api=J("CURRENT_API_BINDINGS.json");eq("API18",api.headers.length,18);for(const x of api.headers){const b=files[x.current_provider_file];pin("API_provider:"+x.name,b,x.current_provider_identity);eq("API_header:"+x.name,b.slice(x.current_provider_char_start,x.current_provider_char_start+x.header.length),x.header);eq("API_byte_offset:"+x.name,H.utf8(b.slice(0,x.current_provider_char_start)).length,x.current_provider_byte_start);pin("API_header_pin:"+x.name,x.header,x.header_identity);}
 const composition=J("SOURCE_COMPOSITION.json"),norm=J("history/AUTHOR_PREPUBLICATION_INDEX_NORMALIZATION.json");let inverse=s;
 eq("normalization_eight",norm.operations.length,8);for(const x of norm.operations.slice().reverse()){ok("normalization_after_unique:"+x.id,inverse.split(x.after).length===2);inverse=inverse.replace(x.after,x.before);}
 pin("prepublication_inverse",inverse,composition.prepublication_index_annotations.before_source_identity);let forward=inverse;for(const x of norm.operations)forward=forward.replace(x.before,x.after);eq("normalization_exact_forward",forward,s);
 const generic=J("GENERIC_API_REUSE.json"),ad=J("authority/GenericMirrorTail_NATIVE_ACCEPTANCE.json"),gm=generic.module,gt=ad.targets.find(x=>x.module===gm);
 eq("genuine_generic_receipt",H.fingerprint(files["authority/GenericMirrorTail_NATIVE_ACCEPTANCE.json"]).sha256,"452f4541cbfc80857650e75844b45e45605e5a744abeff5f9ce30491a837023e");eq("generic_shared_counts",[ad.accepted_modules,ad.accepted_endpoints],[2,2]);ok("generic_target_exists",!!gt);eq("generic_original_counts",[gt.original_binders,gt.original_premises,gt.conclusion_implications],[16,11,0]);
 pin("generic_source",files["reference/GenericMirrorTail.lean.txt"],gt.source);pin("generic_audit",files["reference/GenericMirrorTailAudit.lean.txt"],gt.audit);eq("generic_endpoint",generic.endpoint,gt.endpoints[0]);eq("generic_application_s",generic.actual_application.s,21);
 eq("one_generic_call",s.split("ZeroGapGrowingNineMirrorTailForcesHighCut.growing_nine_mirror_boundary_forces_high_output_cut").length,2);
 ok("generic_exact_same_args",s.includes("P U W L 21 hP hU hGrowP hLW.symm"));ok("generic_exact_head_cuts",s.includes("(by decide) (by omega) (by omega) hP20 hPl21 hPh21"));ok("generic_not_rederived",!s.includes("have hprop : ∀ j, s+j ≤ V"));

 const graft=J("INPUT_GRAFTS.json"),rowMap=new Map(graft.rows.map(x=>[x.path,x]));eq("two_exact_grafts",graft.grafts.length,2);eq("211_graft_leaves",graft.rows.length,211);eq("unique_graft_paths",rowMap.size,211);
 for(const g of graft.grafts){const rs=graft.rows.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({...x,path:x.path.slice(g.prefix.length+1)}));eq("graft_count:"+g.prefix,rs.length,g.files);eq("graft_bytes:"+g.prefix,rs.reduce((n,x)=>n+x.bytes,0),g.bytes);eq("graft_tree:"+g.prefix,H.buildGitTree(rs,H).sha,g.packet_tree);}
 for(const [prefix,path]of [["twentieth_source","SOURCE_MANIFEST.json"],["twentieth_review","REVIEW_MANIFEST.json"]]){const m=J(prefix+"/"+path);for(const x of m.rows)eq("exact_inherited_row:"+prefix+"/"+x.path,rowMap.get(prefix+"/"+x.path),{...x,path:prefix+"/"+x.path});pin("graft_manifest:"+prefix,files[prefix+"/"+path],rowMap.get(prefix+"/"+path));}
 const oldg=J("twentieth_source/EXACT_SOURCE_CLOSURE.json"),g=J("EXACT_SOURCE_CLOSURE.json"),graph=new Map(g.graph),accepted=J("twentieth_source/current_context/accepted_imports.json");
 eq("exact_accepted_manifest",H.fingerprint(files["twentieth_source/current_context/accepted_imports.json"]).sha256,"64d73c9cf96ae122490e0a317cdc2c7b5246b12ebfe828b3dde65d8d5ab76bd8");eq("accepted58",accepted.imports.length,58);
 eq("exact_graph_scope",[g.accepted_inputs,g.pending_dependencies,g.new_modules,g.endpoints,g.total_nodes,g.project_edges,g.standard_edges],[58,3,1,1,62,99,5]);eq("unique62_nodes",graph.size,62);eq("full_old_graph_unchanged",g.graph.slice(0,-1),oldg.graph);eq("sole_new_graph_edge",g.graph.at(-1),[types.module,[prior.module]]);
 for(const x of accepted.imports)eq("accepted_edges:"+x.module,graph.get(x.module),x.imports);
 const ext=[];let edgeCount=0;for(const [m,ds]of g.graph)for(const d of ds){if(graph.has(d))edgeCount++;else ext.push([m,d]);}
 eq("99_actual_project_edges",edgeCount,99);eq("exact5_Std_edges",ext,g.standard_import_edges);ok("only_Std_externals",ext.length===5&&ext.every(x=>x[1]==="Std"));
 const seen=new Set(),active=new Set(),order=[];let cycle=false;function walk(m){if(seen.has(m))return;if(active.has(m)){cycle=true;return;}active.add(m);for(const d of graph.get(m)||[])if(graph.has(d))walk(d);active.delete(m);seen.add(m);order.push(m);}walk(types.module);ok("acyclic",!cycle);eq("all62_reachable",seen.size,62);eq("topological_order",order,g.topological_order);
 eq("pending3",g.pending.length,3);eq("pending_map",J("PENDING_DEPENDENCIES.json").pending,g.pending);
 for(const d of g.pending){ok("pending_not_accepted:"+d.module,!accepted.imports.some(x=>x.module===d.module));pin("pending_source:"+d.module,files[d.source.file],d.source);pin("pending_audit:"+d.module,files[d.audit.file],d.audit);const r=J(d.source_review_file);eq("pending_review_commit:"+d.module,r.candidate.commit,d.source_commit);eq("pending_review_status:"+d.module,r.status,"PASS_UNCOMPILED");eq("pending_review_source:"+d.module,r.source.sha256,d.source.sha256);eq("pending_review_audit:"+d.module,r.audit.sha256,d.audit.sha256);ok("pending_native_null:"+d.module,d.native_acceptance===null&&d.object===null);}
 eq("genuine_twentieth_review_sha",H.fingerprint(files["twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256,"11b6d6e2e1224eb5c169bc34c646faf88a4f5523f6a5c043359aea9a4fc60ac6");eq("genuine_twentieth_review_candidate",review.candidate.commit,"f1300886f27fab2d29a6f47121249655cf0d967f");
 eq("generic_record_source",accepted.imports.find(x=>x.module===gm).source.sha256,gt.source.sha256);eq("generic_record_object",accepted.imports.find(x=>x.module===gm).object.sha256,gt.object.sha256);
 const accepted17=accepted.imports.find(x=>x.module.endsWith(".OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport"));
 eq("future_bridge_source_is_accepted",H.fingerprint(files["twentieth_source/case_source/seventeenth/Source.lean.txt"]).sha256,accepted17.source.sha256);eq("future_bridge_native_admission",accepted17.original_acceptance.commit,"2b87e5f6ae0bf995a6d8a9b14704b3c1905f4fe3");
 const early=J("EARLY_PUBLICATION.json");eq("early_actual_commit",early.raw_commit.sha,"5c364e126e419adfefdd8f13f0b2a76535f9800e");eq("early_actual_parent",early.raw_commit.parents.map(x=>x.sha),["f5d5e3635d49b5fc9d4288e2cc999fe4aa2f390d"]);eq("early_six_bodies",early.complete_body_bindings.length,6);
 for(const x of early.complete_body_bindings)pin("early_body_unchanged:"+x.path,files[x.path],x);
 const own=J("SOURCE_OWNERSHIP.json");eq("source_owner_claim",scope.task,own.claim);eq("claimed_task",own.claim.taskId,"p196-r64-fourteen-three-nine-seven-twentieth-nine-exclusion-source");eq("claimed64_f1",[own.claim.agentNumber,own.claim.fence,own.claim.updatedAt,own.claim.expiresAt],[64,1,1798352455986,1798353355986]);
 eq("current_author",J("ROLE_AND_EXECUTION_BOUNDARY.json").author,"Uniform");eq("current_reviewer",J("CURRENT_REVIEW_ROUTING.json").assigned_independent_reviewer,"Root");ok("current_approval_pending",scope.current_independent_source_approval===null&&scope.current_native_acceptance===null);
 const proof=s.slice(s.indexOf(" := by",ss));ok("entire_prior_result_retained",proof.includes("refine ⟨hOld, ?_⟩"));ok("same_actual_witness_extracted_once",proof.split("actual_grand_three_frame t ht d L").length===2);ok("width_from_prior_endpoint",proof.includes("have hL23 : 23 ≤ L := hBounds.1"));ok("same_future_history_supplied",proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 ok("B_C_aliases_normalized",s.includes("change carry B (L + 1) = 0 at hB0")&&s.includes("change carry C (L + 1) = 0 at hC0")&&s.includes("change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall"));
 ok("D19_obstruction_explicit",s.includes("have ed19 : nextColumns C (L + 1) 19 = 10")&&s.includes("have hd19 := hsmall 19"));
 ok("final_support_uses_prior",proof.includes("rcases hBounds.2.2 with hNine | hInterval")&&proof.includes("exact False.elim (hNotNine hNine)"));
 if(new Set(checks.map(x=>x.id)).size!==checks.length)throw new Error("Duplicate DATA id");
 const failed=checks.filter(x=>!x.passed);
 return{schema:1,status:failed.length?"FAIL":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",module:types.module,endpoint:types.endpoint,check_count:checks.length,failed_count:failed.length,checks,failed,scope:[58,3,1,62,99,5],execution:"Pure Cloud JavaScript DATA; no Lean, model, native, project helper, controller, original endpoint, or ref action.",qualification:"Structural proof/type/provider/closure evidence, not kernel compilation or independent source approval."};
}
