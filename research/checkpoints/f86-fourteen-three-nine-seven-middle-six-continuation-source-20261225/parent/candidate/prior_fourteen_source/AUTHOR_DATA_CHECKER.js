"use strict";
function verifyTwentiethFourteenPacket(files,H){
 const checks=[],ok=(id,x)=>checks.push({id,passed:x===true}),eq=(id,a,b)=>ok(id,H.canon(a)===H.canon(b)),J=p=>JSON.parse(files[p]);
 const pin=(id,text,b)=>{const x=H.fingerprint(text);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(b[k]!==undefined)eq(id+":"+k,x[k],b[k]);};
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),input=J("DATA_INPUT_BINDINGS.json");
 eq("exact_ordered_inputs",Object.keys(files),recipe.paths);eq("unique_input_paths",new Set(recipe.paths).size,recipe.paths.length);
 for(const p of recipe.paths){ok("whole_text:"+p,typeof files[p]==="string");if(input.files[p])pin("bound_input:"+p,files[p],input.files[p]);}
 const ty=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json"),s=files[ty.source.file],a=files[ty.audit.file],prior=J("prior_nine_source/PUBLIC_TYPES.json"),review=J("prior_nine_review/INDEPENDENT_SOURCE_REVIEW.json");
 pin("source",s,ty.source);pin("audit",a,ty.audit);
 eq("frozen_source_sha",H.fingerprint(s).sha256,"8323921dfc9f6650f025d49b689407b0eb98b35dc744ff1f5ea1a24f8c1614f8");
 eq("frozen_audit_sha",H.fingerprint(a).sha256,"ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8");
 const sn=ty.endpoint.split(".").at(-1),ss=s.indexOf("theorem "+sn),aa=a.indexOf("\nexample");
 eq("actual_complete_source_type",s.slice(ss+("theorem "+sn).length,s.indexOf(" := by",ss)),ty.complete_source_type);
 eq("actual_complete_literal_type",a.slice(aa+8,a.indexOf(" := by",aa)),ty.complete_literal_audit_type);
 eq("prior_telescope_exact",ty.public_telescope,prior.public_telescope);eq("genuine_prior_telescope",ty.public_telescope,review.public_telescope);
 eq("prior_full_source_type",ty.prior_complete_source_type,prior.complete_source_type);eq("prior_full_literal_type",ty.prior_complete_literal_audit_type,prior.complete_literal_audit_type);
 eq("genuine_prior_full_source_type",review.complete_source_type,prior.complete_source_type);eq("genuine_prior_full_literal_type",review.complete_literal_audit_type,prior.complete_literal_audit_type);
 const prefix=ty.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n    ";
 eq("entire_source_conclusion_preserved",ty.complete_source_type,prefix+"(\n    "+prior.complete_source_type.slice(prefix.length)+"\n    ) ∧\n    "+ty.new_appendix);
 eq("entire_literal_conclusion_preserved",ty.complete_literal_audit_type,prefix+"(\n    "+prior.complete_literal_audit_type.slice(prefix.length)+"\n    ) ∧\n    "+ty.new_literal_appendix);
 eq("same_new_literal_result",ty.new_appendix,ty.new_literal_appendix);
 eq("precise_new_selected_result",ty.new_appendix,"(columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →\n      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →\n      columnSum d L 20 ≠ 14 ∧\n      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 13)");
 let depth=0,start=0;const names=[];for(let i=0;i<ty.public_telescope.length;i++){if(ty.public_telescope[i]==="("){if(!depth)start=i+1;depth++;}else if(ty.public_telescope[i]===")"){depth--;if(!depth)names.push(ty.public_telescope.slice(start,i).split(":")[0].trim());}}
 eq("full17_binder_order",names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);
 eq("proof_premises14",names.filter(x=>x.startsWith("h")).length,14);eq("types17_14_5_0",[ty.original_binders,ty.original_premises,ty.conclusion_implications,ty.additional_public_premises],[17,14,5,0]);eq("scope17_14_5_0",[scope.original_binders,scope.original_premises,scope.conclusion_implications,scope.additional_public_premises],[17,14,5,0]);
 eq("only_import_prior",s.split("\n").filter(x=>x.startsWith("import ")),["import "+prior.module]);ok("audit_import_current",a.startsWith("import "+ty.module+"\n"));
 ok("audit_exact_application",a.includes(" := by\n  exact "+ty.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));ok("audit_no_duplicate_intro",!/\n\s*intro\b/.test(a));
 for(const [label,body]of [["source",s],["audit",a]])eq(label+"_axiom_print",[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ty.endpoint]);
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms[^\n]*/gm,"");
 ok("no_holes_custom_axioms_unsafe_or_unavailable_tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(code));
 ok("no_unqualified_output",!/(?<![A-Za-z0-9_.])output\s/.test(code));
 ok("strict_options",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));

 const copies=J("EXACT_PRIVATE_COPIES.json"),adapt=J("PRIVATE_TRANSFER_ADAPTATIONS.json"),headers=J("DECLARATION_HEADERS.json"),newLemmas=J("NEW_LEMMA_BINDINGS.json"),composition=J("SOURCE_COMPOSITION.json");
 eq("exact32_private_copies",copies.copies.length,32);eq("exact2_private_adaptations",adapt.adaptations.length,2);
 eq("copy29_from_Nine",copies.copies.filter(x=>x.supplier_commit==="8116aece4109f227756450cec7b0d808813494a1").length,29);
 eq("copy3_from_accepted_transfer",copies.copies.filter(x=>x.supplier_native_admission_blob==="843341ce19440a8b31a97a131303cd599ebe20ca").length,3);
 for(const x of copies.copies){const p=files[x.supplier_file],cb=s.slice(x.current.char_start,x.current.char_end),ob=p.slice(x.supplier.char_start,x.supplier.char_end);eq("exact_copy:"+x.name,cb,ob);pin("copy_identity:"+x.name,cb,x);
  eq("copy_current_byte_start:"+x.name,H.utf8(s.slice(0,x.current.char_start)).length,x.current.byte_start);eq("copy_current_byte_end:"+x.name,H.utf8(s.slice(0,x.current.char_end)).length,x.current.byte_end);
  eq("copy_supplier_byte_start:"+x.name,H.utf8(p.slice(0,x.supplier.char_start)).length,x.supplier.byte_start);eq("copy_supplier_byte_end:"+x.name,H.utf8(p.slice(0,x.supplier.char_end)).length,x.supplier.byte_end);
  ok("private_copy_header:"+x.name,cb.startsWith("private theorem "+x.name));eq("unique_current_copy:"+x.name,s.split(cb).length,2);
 }
 for(const x of adapt.adaptations){const p=files[x.supplier_file],cb=s.slice(x.current.char_start,x.current.char_end),ob=p.slice(x.supplier.char_start,x.supplier.char_end);eq("adapt_exact_original:"+x.name,ob,x.original);eq("adapt_exact_current:"+x.name,cb,x.current_text);pin("adapt_original_pin:"+x.name,ob,x.original_identity);pin("adapt_current_pin:"+x.name,cb,x.current_identity);
  let forward=ob,back=cb;for(const o of x.operations){eq("adapt_before_count:"+x.name,forward.split(o.before).length-1,o.count);forward=forward.split(o.before).join(o.after);}for(const o of [...x.operations].reverse()){eq("adapt_after_count:"+x.name,back.split(o.after).length-1,o.count);back=back.split(o.after).join(o.before);}eq("adapt_forward:"+x.name,forward,cb);eq("adapt_inverse:"+x.name,back,ob);
  eq("adapt_only_output:"+x.name,x.operations,[{before:x.name==="growth_identity"?"output q i":"output e i",after:x.name==="growth_identity"?"DecimalDigits.output q i":"DecimalDigits.output e i",count:1}]);
 }
 eq("all41_declarations",headers.headers.length,41);eq("forty_private_one_public",[headers.private_count,headers.public_count],[40,1]);
 const actualNames=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)].map(x=>x[3]);eq("exact_declaration_order",actualNames,headers.headers.map(x=>x.name));
 for(const x of headers.headers){eq("header_exact:"+x.name,s.slice(x.char_start,x.char_end),x.header);pin("header_pin:"+x.name,x.header,x);eq("header_byte_start:"+x.name,H.utf8(s.slice(0,x.char_start)).length,x.byte_start);eq("header_byte_end:"+x.name,H.utf8(s.slice(0,x.char_end)).length,x.byte_end);}
 eq("six_new_helpers",newLemmas.bindings.map(x=>x.name),["grand_twentieth_lower","future_fourteen_collapse","fourteen_row_scalar","twentyfirst_row_scalar","three_high_small_impossible","incoming_twentyone_bounds"]);
 for(const x of newLemmas.bindings){const b=s.slice(x.char_start,x.char_end);pin("new_helper_pin:"+x.name,b,x);ok("new_helper_header:"+x.name,b.startsWith("private theorem "+x.name));eq("new_helper_byte_start:"+x.name,H.utf8(s.slice(0,x.char_start)).length,x.byte_start);eq("new_helper_byte_end:"+x.name,H.utf8(s.slice(0,x.char_end)).length,x.byte_end);}
 const oldSource=files["prior_nine_source/"+prior.source.file],seed=composition.public_seed_reuse;ok("seed_original_exists",oldSource.includes(seed.before));ok("seed_current_exists",s.includes(seed.after));eq("seed_four_operations",seed.operations.length,4);
 let seedForward=seed.before,seedBack=seed.after;for(const o of seed.operations){eq("seed_before_unique:"+o.before,seedForward.split(o.before).length,2);seedForward=seedForward.replace(o.before,o.after);}for(const o of [...seed.operations].reverse()){eq("seed_after_unique:"+o.after,seedBack.split(o.after).length,2);seedBack=seedBack.replace(o.after,o.before);}eq("seed_forward_exact",seedForward,seed.after);eq("seed_inverse_exact",seedBack,seed.before);
 ok("low20_exact_old",oldSource.includes(composition.exact_public_low_reuse));ok("low20_exact_current",s.includes(composition.exact_public_low_reuse));
 const api=J("CURRENT_API_BINDINGS.json");eq("nineteen_exact_API_headers",api.headers.length,19);
 for(const x of api.headers){const p=files[x.current_provider_file];pin("API_provider:"+x.name,p,x.current_provider_identity);eq("API_header:"+x.name,p.slice(x.current_provider_char_start,x.current_provider_char_start+x.header.length),x.header);pin("API_header_identity:"+x.name,x.header,x.header_identity);eq("API_byte_start:"+x.name,H.utf8(p.slice(0,x.current_provider_char_start)).length,x.current_provider_byte_start);if(x.current_provider_byte_end!==undefined)eq("API_byte_end:"+x.name,H.utf8(p.slice(0,x.current_provider_char_start+x.header.length)).length,x.current_provider_byte_end);}
 const transfer=J("MATCHED_TRANSFER_PROVENANCE.json"),transferAd=J(transfer.genuine_admission.file);
 pin("transfer_source",files[transfer.current_file],transfer.source);pin("transfer_admission",files[transfer.genuine_admission.file],transfer.genuine_admission);
 eq("actual_transfer_admission_blob",H.fingerprint(files[transfer.genuine_admission.file]).git_blob_sha1,"843341ce19440a8b31a97a131303cd599ebe20ca");eq("actual_transfer_status",transferAd.status,"ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM");
 eq("actual_transfer_source_owner",transferAd.source_owner,"eb858255619becdea31314ffc2a64b1bebcdc62b");eq("actual_transfer_source_sha",transferAd.source.sha256,H.fingerprint(files[transfer.current_file]).sha256);eq("actual_transfer_source_blob",transferAd.source.git_blob,H.fingerprint(files[transfer.current_file]).git_blob_sha1);
 eq("no_external_transfer_import",transfer.new_module_import,false);eq("no_private_cross_module_API",copies.private_cross_module_API_assumed,false);eq("no_generic_induction_rederived",adapt.generic_induction_rederived,false);

 const closure=J("EXACT_SOURCE_CLOSURE.json"),oldClosure=J("prior_nine_source/EXACT_SOURCE_CLOSURE.json"),resolution=J("NATIVE_ADMISSION_RESOLUTION.json"),accepted=J(closure.prior_exact_58_imports_file),ad=J(closure.accepted59_resolution_file),ag=J(closure.accepted59_graph_file),graph=new Map(closure.graph);
 eq("scope59_3_1_63_100_5",[closure.accepted_inputs,closure.pending_dependencies,closure.new_modules,closure.total_nodes,closure.project_edges,closure.standard_edges],[59,3,1,63,100,5]);
 eq("all63_unique_nodes",graph.size,63);eq("project_edges100",closure.graph.reduce((n,[m,ds])=>n+ds.filter(x=>x.startsWith("P196.")).length,0),100);eq("Std_edges5",closure.graph.reduce((n,[m,ds])=>n+ds.filter(x=>x==="Std").length,0),5);
 eq("old_graph_exact_prefix",closure.graph.slice(0,-1),oldClosure.graph);eq("one_new_project_edge",closure.graph.at(-1),[ty.module,[prior.module]]);
 const color=new Map(),reachable=new Set();let cycle=false;function visit(m){if(m==="Std")return;if(color.get(m)===1){cycle=true;return;}if(color.get(m)===2)return;color.set(m,1);reachable.add(m);for(const d of graph.get(m)||[])visit(d);color.set(m,2);}visit(ty.module);
 eq("acyclic",cycle,false);eq("all63_reachable",reachable.size,63);eq("no_unresolved_project_nodes",[...reachable].filter(x=>!graph.has(x)),[]);
 eq("topological_order63",new Set(closure.topological_order).size,63);const pos=new Map(closure.topological_order.map((m,i)=>[m,i]));for(const [m,ds]of closure.graph)for(const d of ds)if(d!=="Std")ok("topological_edge:"+m+"<-"+d,pos.get(d)<pos.get(m));
 eq("accepted_manifest58",accepted.imports.length,58);eq("actual_empty_records_field",accepted.records,[]);eq("unchanged58_manifest_sha",H.fingerprint(files[closure.prior_exact_58_imports_file]).sha256,"64d73c9cf96ae122490e0a317cdc2c7b5246b12ebfe828b3dde65d8d5ab76bd8");
 eq("old58_modules",accepted.imports.map(x=>x.module).sort(),oldClosure.accepted_modules.slice().sort());eq("current59_modules",closure.accepted_modules.slice().sort(),[...oldClosure.accepted_modules,ad.source.module].sort());
 for(const r of accepted.imports){eq("accepted_import_edges:"+r.module,graph.get(r.module),r.imports);ok("accepted_source_identity:"+r.module,typeof r.source.sha256==="string"&&/^[a-f0-9]{64}$/.test(r.source.sha256));ok("accepted_object_record_preserved:"+r.module,r.object!==null&&typeof r.object==="object");}
 eq("actual59_graph_nodes",ag.nodes,59);eq("actual59_graph_edges",ag.project_edges,96);eq("actual59_graph_Std",ag.standard_edges,5);eq("actual59_graph_modules",Object.keys(ag.graph).sort(),closure.accepted_modules.slice().sort());
 for(const [m,ds]of Object.entries(ag.graph))eq("admitted59_graph_edge:"+m,graph.get(m),ds);
 eq("actual_Eighteenth_status",ad.status,"ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL");eq("actual_Eighteenth_scope",ad.scope,{accepted_inputs_before:58,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:59,native_stages:3});
 eq("actual_Eighteenth_receipt_sha",H.fingerprint(files[closure.accepted59_resolution_file]).sha256,"602885ef3574d22310267f5690bb1c99d1ba0d6fdaf2eb214c414e9b9fdb9990");eq("actual_Eighteenth_receipt_blob",H.fingerprint(files[closure.accepted59_resolution_file]).git_blob_sha1,"322207d6840513e16a092f7a8ef7939ada15ed53");
 const added=closure.added_accepted_dependency;pin("accepted_Eighteenth_source_exact",files[added.source.file],ad.source);pin("accepted_Eighteenth_audit_exact",files[added.audit.file],ad.audit);
 eq("accepted_Eighteenth_admission_commit",added.native_acceptance.commit,"d8bffbc9d22b4c529aeb0799afa286e3b28e38ad");eq("accepted_Eighteenth_new_object",added.object,ad.new_object);eq("accepted_Eighteenth_object_not_refetched",added.object_body_fetched_here,false);
 eq("original_source_modes",[ad.source.original_zip_mode_raw,ad.source.original_permission_mode],[33188,420]);eq("original_audit_modes",[ad.audit.original_zip_mode_raw,ad.audit.original_permission_mode],[33188,420]);eq("original_object_modes",[ad.new_object.original_zip_mode_raw,ad.new_object.original_permission_mode],[33188,420]);
 eq("separate_resolution_preserves_history",resolution.original_frozen_source_metadata_rewritten,false);eq("separate_resolution_descriptor",resolution.current_descriptor,added);eq("historical_Eighteenth_still_null",oldClosure.pending[0].native_acceptance,null);
 eq("three_pending",closure.pending.length,3);eq("pending_file_exact",J("PENDING_DEPENDENCIES.json").pending,closure.pending);
 for(const d of closure.pending){pin("pending_source:"+d.module,files[d.source.file],d.source);pin("pending_audit:"+d.module,files[d.audit.file],d.audit);const r=J(d.source_review_file);eq("pending_genuine_status:"+d.module,r.status,"PASS_UNCOMPILED");eq("pending_review_source:"+d.module,r.source.sha256,d.source.sha256);eq("pending_review_audit:"+d.module,r.audit.sha256,d.audit.sha256);eq("pending_native_and_object_null:"+d.module,[d.native_acceptance,d.object],[null,null]);}
 eq("current_target_null",[closure.target.native_acceptance,closure.target.object],[null,null]);eq("target_module",closure.target.module,ty.module);
 eq("genuine_Nine_candidate",review.candidate.commit,"8116aece4109f227756450cec7b0d808813494a1");eq("genuine_Nine_status",review.status,"PASS_UNCOMPILED");eq("genuine_Nine_receipt_sha",H.fingerprint(files["prior_nine_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256,"8563968d5c0d6d412a91efb2bbed4ef7285ca967f22c9dad69921760b0775317");
 const graft=J("INPUT_GRAFTS.json");eq("three_exact_grafts",graft.grafts.length,3);eq("all267_graft_leaves",graft.rows.length,267);eq("unique_graft_paths",new Set(graft.rows.map(x=>x.path)).size,267);
 for(const g of graft.grafts){const rows=graft.rows.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({...x,path:x.path.slice(g.prefix.length+1)}));eq("graft_files:"+g.prefix,rows.length,g.files);eq("graft_bytes:"+g.prefix,rows.reduce((n,r)=>n+r.bytes,0),g.bytes);eq("graft_tree:"+g.prefix,H.buildGitTree(rows,H).sha,g.packet_tree);}
 for(const r of graft.rows){eq("graft_mode:"+r.path,r.mode,"100644");ok("graft_identity:"+r.path,/^[a-f0-9]{40}$/.test(r.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(r.sha256)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0);if(files[r.path]!==undefined)pin("held_graft_text:"+r.path,files[r.path],r);}

 const early=J("EARLY_PUBLICATION.json");
 eq("early_commit",early.commit,"8bd2cac54ac8539c54d860ef281608a35d83e89d");eq("early_parent",early.raw_commit.parents.map(x=>x.sha),["c3320cea812c668adeb47f1fb1f4fad5476f18c7"]);eq("early_raw_tree",early.raw_commit.tree.sha,early.tree);eq("six_early_full_bodies",early.complete_body_bindings.length,6);
 for(const r of early.complete_body_bindings)pin("early_body_unchanged:"+r.path,files[r.path],r);
 eq("early_packet_hash",H.buildGitTree(early.complete_body_bindings,H).sha,early.packet_tree);
 const own=J("SOURCE_OWNERSHIP.json");eq("owned_task",own.claim.taskId,"p196-r64-fourteen-three-nine-seven-twentieth-fourteen-exclusion-source");eq("exact_issued_claim_fields",[own.claim.agentNumber,own.claim.fence,own.claim.updatedAt,own.claim.expiresAt],[64,1,1798354179868,1798355079868]);eq("only_supplied_claim_fields",Object.keys(own.claim).sort(),["taskId","agentNumber","fence","updatedAt","expiresAt"].sort());
 const roles=J("ROLE_AND_EXECUTION_BOUNDARY.json");eq("author_role",roles.source_author,"/root/uniform_gluing");eq("current_review_pending",roles.current_independent_source_review,null);eq("current_source_scope_uncompiled",[scope.current_independent_review,scope.current_native_acceptance],[null,null]);eq("new_public_premises_forbidden",scope.extra_public_width_carry_witness_or_realizability_premise,false);
 for(const k of ["Lean","native","model","AST","controller","project_helpers","original_endpoint","ref_action"])eq("no_execution:"+k,roles.execution[k],false);
 const proof=s.slice(s.indexOf(" := by",ss));
 ok("retained_entire_old_conjunct",proof.includes("refine ⟨hOld, ?_⟩"));eq("same_actual_AP_extraction_once",proof.split("actual_grand_three_frame t ht d L").length,2);eq("same_actual_future_extraction_once",proof.split("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal").length,2);
 ok("internal_width_W23",proof.includes("have hW23 : 23 ≤ W := by")&&proof.includes("have hw22 : W = 22 := by omega"));ok("same_P20_four",proof.includes("have hP20 : columnSum p W 20 = 4 := by"));
 ok("grand_transfer_calls_present",s.includes("matched_e_step A V 12 2 3")&&s.includes("matched_e_step A V 20 2 2"));
 ok("future_explicit_BC_aliases",s.includes("change carry B (L + 1) = 0 at hB0")&&s.includes("change carry C (L + 1) = 0 at hC0")&&s.includes("change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall"));
 ok("required_B21_lower_bound_explicit",s.includes("have b21lo : 5 ≤ B 21 := by")&&s.includes("have eb21 : B 21 = (q 21 + 1) % 10 +"));ok("B21_nine_not_assumed",s.includes("have b21 : B 21 = 9 := by"));
 ok("U21_four_incoming_obstruction",s.includes("4 ≤ U 21 ∧ U 21 ≠ 4 ∧")&&proof.includes("hIncoming.2.1"));ok("U21_five_to_U22_upper",proof.includes("have hU22hi : columnSum d L 22 ≤ 11 := hIncoming.2.2 hU21"));
 ok("final_U22_contradiction_uses_actual_rows",proof.includes("exact three_high_small_impossible")&&proof.includes("hU22hi (ub 23) (tb 23) (rb 23) ru22 rt22 rr22 et22 er22"));
 ok("final_bound_from_prior",proof.includes("refine ⟨hNotFourteen, hBounds.2.1, ?_⟩")&&proof.includes("have hUpper := hBounds.2.2"));
 if(new Set(checks.map(x=>x.id)).size!==checks.length)throw new Error("Duplicate DATA check identifier");
 const failed=checks.filter(x=>!x.passed);
 return{schema:1,status:failed.length?"FAIL":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",module:ty.module,endpoint:ty.endpoint,check_count:checks.length,failed_count:failed.length,checks,failed,scope:[59,3,1,63,100,5],execution:"Pure Cloud JavaScript on retained UTF-8 source, metadata and Git identity rows only.",qualification:"No Lean elaboration, linter, kernel/native/model execution, original endpoint, controller, project helper or ref action; this author DATA report is not independent source approval."};
}
