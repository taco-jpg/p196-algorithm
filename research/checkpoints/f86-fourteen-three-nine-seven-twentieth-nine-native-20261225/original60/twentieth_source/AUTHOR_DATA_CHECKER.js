"use strict";
function verifySevenTwentiethPacket(files,H){
 const checks=[],eq=(id,a,b)=>checks.push({id,passed:H.canon(a)===H.canon(b)}),ok=(id,x)=>checks.push({id,passed:x===true});
 const J=p=>JSON.parse(files[p]),one=(s,x)=>typeof x==="string"&&x.length>0&&s.split(x).length===2;
 const pin=(id,s,p)=>{const x=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==undefined)eq(id+"_"+k,x[k],p[k]);};
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),inputs=J("DATA_INPUT_BINDINGS.json");
 eq("input_order",Object.keys(files),recipe.paths);ok("unique_recipe",new Set(recipe.paths).size===recipe.paths.length);
 for(const p of recipe.paths){ok("whole_text_"+p,typeof files[p]==="string");if(inputs.files[p])pin("bound_"+p,files[p],inputs.files[p]);else ok("self_metadata_"+p,["DATA_INPUT_BINDINGS.json","AUTHOR_DATA_INPUT_RECIPE.json"].includes(p));}
 eq("binding_set",Object.keys(inputs.files).sort(),recipe.paths.filter(x=>!["DATA_INPUT_BINDINGS.json","AUTHOR_DATA_INPUT_RECIPE.json"].includes(x)).sort());
 const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport";
 const name="actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_support",endpoint=module+"."+name;
 const sp="draft/"+module.split(".").at(-1)+".lean.txt",s=files[sp],a=files["draft/FullTypeAudit.lean.txt"],t=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json");
 const pp="case_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt",prior=files[pp],review=J("case_review/INDEPENDENT_SOURCE_REVIEW.json");
 pin("current_source",s,{bytes:67892,sha256:"834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b",git_blob_sha1:"477b8873ee6fbc856dafba6f28c75eed31e14683",mode:"100644"});
 pin("current_audit",a,{bytes:14176,sha256:"d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e",git_blob_sha1:"e1cd2c6e29a4319d44bb55565a1dd90f80f56d1d",mode:"100644"});
 eq("module",t.module,module);eq("endpoint",t.endpoint,endpoint);
 eq("public_counts",[t.original_binders,t.original_premises,t.conclusion_implications,t.additional_public_premises],[17,14,5,0]);
 pin("types_source",s,t.source);pin("types_audit",a,t.audit);pin("scope_source",s,scope.source);pin("scope_audit",a,scope.audit);
 const names=[...t.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]);
 eq("literal_binders",names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);
 eq("literal_premises",names.filter(x=>x.startsWith("h")).length,14);
 eq("same_telescope",t.public_telescope,review.public_telescope);
 eq("prior_full_type",t.prior_complete_source_type,review.complete_source_type);
 eq("prior_full_literal_type",t.prior_complete_literal_audit_type,review.complete_literal_audit_type);
 ok("source_full_type",one(s,"theorem "+name+t.complete_source_type+" := by"));
 ok("audit_full_type",one(a,"example"+t.complete_literal_audit_type+" := by"));

 const five="columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
 for(const [label,current,old,appendix] of [["source",t.complete_source_type,t.prior_complete_source_type,t.new_appendix],["audit",t.complete_literal_audit_type,t.prior_complete_literal_audit_type,t.new_literal_appendix]]){
  ok(label+"_initial_LF",current.startsWith("\n"));ok(label+"_telescope",current.startsWith(t.public_telescope+" :\n"));
  ok(label+"_original_five",current.includes(five));ok(label+"_entire_old_conclusion",current.includes(old.slice(old.indexOf(five)+five.length)));
  ok(label+"_new_appendix",current.includes(appendix));ok(label+"_L23",current.includes("23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧"));
  ok(label+"_upper14",current.includes("(11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)"));
 }
 eq("source_imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[review.module]);
 eq("audit_imports",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
 for(const [label,text] of [["source",s],["audit",a]])eq(label+"_axiom_print",[...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]);
 ok("complete_audit_application",a.includes("exact "+endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 ok("audit_no_extra_intro",!/\n\s*intro\b/.test(a));
 for(const x of ["sorry","admit","unsafe","native_decide","implemented_by"])ok("no_token_"+x,!new RegExp("\\b"+x+"\\b").test(s));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ok("option_"+x,s.includes(x));
 const copies=J("EXACT_PRIVATE_COPIES.json");
 eq("copy_count",copies.count,32);eq("copy_rows",copies.copies.length,32);eq("private_api_assumed",copies.private_cross_module_API_assumed,false);
 for(const x of copies.copies){
  const c=s.slice(x.current_char_start,x.current_char_end),p=prior.slice(x.supplier_char_start,x.supplier_char_end);
  eq("exact_copy_"+x.name,c,p);pin("copy_pin_"+x.name,c,x);ok("copy_unique_"+x.name,one(s,c));ok("copy_header_"+x.name,c.startsWith(x.header));
  eq("copy_byte_start_"+x.name,H.utf8(prior.slice(0,x.supplier_char_start)).length,x.supplier_byte_start);
  eq("copy_byte_end_"+x.name,H.utf8(prior.slice(0,x.supplier_char_end)).length,x.supplier_byte_end);
 }
 const headers=J("DECLARATION_HEADERS.json");eq("header_count",headers.declaration_count,35);
 eq("actual_header_names",[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),headers.headers.map(x=>x.name));
 eq("private_header_count",headers.headers.filter(x=>x.private).length,34);
 for(const x of headers.headers){ok("header_present_"+x.name,one(s,x.header+" :="));pin("header_pin_"+x.name,x.header,x.header_identity);}
 const frame=J("PRIVATE_FRAME_RETURN_DELTA.json");eq("frame_group_count",frame.groups.length,4);
 ok("frame_prior_literal",one(prior,frame.before));ok("frame_current_literal",one(s,frame.after));
 let forward=frame.before;for(const [i,x] of frame.groups.entries()){ok("frame_forward_unique_"+i,one(forward,x.before));forward=forward.replace(x.before,x.after);}
 eq("frame_full_forward",forward,frame.after);
 let inverse=frame.after;for(const [i,x] of frame.groups.slice().reverse().entries()){ok("frame_inverse_unique_"+i,one(inverse,x.after));inverse=inverse.replace(x.after,x.before);}
 eq("frame_full_inverse",inverse,frame.before);

 const corr=J("STATIC_TACTIC_CORRECTION.json"),early=files["history/early_source/Source.lean.txt"],et=J("history/early_source/PUBLIC_TYPES.json");
 pin("preserved_early_source",early,corr.before_source);pin("corrected_source",s,corr.after_source);
 ok("tactic_forward_unique",one(early,corr.before));ok("tactic_inverse_unique",one(s,corr.after));
 eq("tactic_full_forward",early.replace(corr.before,corr.after),s);eq("tactic_full_inverse",s.replace(corr.after,corr.before),early);
 eq("tactic_not_native_failure",corr.actual_Lean_failure,false);ok("no_by_contra",!s.includes("by_contra"));
 for(const k of ["public_telescope","complete_source_type","complete_literal_audit_type","prior_complete_source_type","prior_complete_literal_audit_type","audit"])eq("unchanged_early_"+k,et[k],t[k]);
 const proof=s.slice(s.indexOf(t.complete_source_type)+t.complete_source_type.length);
 for(const [id,x] of [
 ["one_same_witness","actual_grand_three_frame t ht d L"],["same_A","canonical_admissible (orbit 196 (t - 2)) a V ha"],
 ["same_P","canonical_admissible (orbit 196 (t - 1)) p W hp"],
 ["same_extended_frame","grand_predecessor_nineteen_frame (columnSum a V) (columnSum p W) V"],
 ["same_P19","have hP19 : columnSum p W 19 = 9 := by"],
 ["width22","have hW22 : 22 ≤ W := by"],["W21_symmetry","simpa only [hW21] using hPad.2.2.2.1 1 (by omega)"],
 ["width21","have hV21 : 21 ≤ V := by omega"],["width23","have hL23 : 23 ≤ L := by omega"],
 ["same_positive","grand_predecessor_twenty_positive (columnSum a V) (columnSum p W) V"],
 ["same_emission20","have ep20 : columnSum d L 20 = (columnSum p W 20 + 1) % 10 + 9 := by"],
 ["lowP20","have hPl20 : carry (columnSum p W) 20 = 1 := by"],
 ["highP20","have hPh20 : carry (columnSum p W) (W - 20) = 0 := by"],
 ["T20_upper","have hT20upper : T (columnSum d L) L 20 ≤ 9 := by omega"],
 ["old_first_conjunct","refine ⟨hOld, ?_⟩"],["new_final_conclusion","refine ⟨hL23, ?_, ?_⟩"]
 ])ok("source_join_text_"+id,proof.includes(x));
 ok("one_actual_witness_call",one(proof,"actual_grand_three_frame t ht d L"));
 ok("width_before_P20_interior",proof.indexOf("have hW22")<proof.indexOf("have rp20"));
 ok("V21_before_positive",proof.indexOf("have hV21")<proof.indexOf("grand_predecessor_twenty_positive"));
 const positive=s.slice(s.indexOf("private theorem grand_predecessor_twenty_positive"),s.indexOf("theorem "+name));
 for(const x of ["(hV : 21 ≤ V)","(hA18 : A 18 = 7 + 9 * carry A (V - 18))","(hLow19 : carry A 19 = carry A (V - 18))","matched_e_step A V 19 7 2","growth_identity A V 20 hA hGrowA","DecimalDigits.output A 20","1 ≤ P 20 := by"])ok("positive_helper_text_"+x,positive.includes(x));
 const apis=J("CURRENT_API_BINDINGS.json");eq("API_count",apis.count,16);
 for(const x of apis.headers){const b=files[x.current_provider_file];pin("API_provider_"+x.name,b,x.current_provider_identity);pin("API_header_"+x.name,x.header,x.header_identity);eq("API_exact_start_"+x.name,b.slice(x.current_provider_char_start,x.current_provider_char_start+x.header.length),x.header);eq("API_byte_start_"+x.name,H.utf8(b.slice(0,x.current_provider_char_start)).length,x.current_provider_byte_start);}
 ok("qualified_output_definition",files["case_source/history/f2ae/reference/Foundation.lean.txt"].includes(apis.qualified_output_definition));

 eq("case_status",review.status,"PASS_UNCOMPILED");
 eq("case_candidate",review.candidate.commit,"47a745402c0fea72bf5bfaea94250811aace412b");
 eq("case_scope",review.exact_source_scope,{new_modules:1,endpoints:1});eq("case_native_pending",review.native_acceptance,null);
 pin("case_source_binding",prior,review.source);pin("case_audit_binding",files["case_source/draft/FullTypeAudit.lean.txt"],review.audit);
 const root=J("case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 eq("case_root_status",root.status,"PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION");eq("case_root_compiled",root.compiled,false);eq("case_root_native_approved",root.approved_for_native,false);
 eq("case_root_historical_reproductions",root.reproduction.results.map(x=>[x.name,x.check_count,x.failed,x.byte_exact]),[["independent",5084,0,true],["author",2673,0,true],["schema",34,0,true]]);
 eq("case_historical_scope",[review.scope.accepted_inputs,review.scope.pending_inputs,review.scope.total_nodes,review.scope.project_edges,review.scope.standard_edges],[57,2,60,97,5]);
 const er=J("case_source/supplier_review/INDEPENDENT_SOURCE_REVIEW.json"),era=J("case_source/supplier_root/ROOT_SOURCE_AUTHENTICATION.json");
 eq("eighteenth_status",er.status,"PASS_UNCOMPILED");eq("eighteenth_candidate",er.candidate.commit,"725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad");
 eq("eighteenth_pending",er.native_acceptance,null);eq("eighteenth_object_pending",er.new_object,null);eq("eighteenth_root_source_only",era.native_acceptance,false);
 eq("eighteenth_root_review",era.genuine_source_review.commit,"162e23ed71123373490e8d21679669442ff24fcc");
 pin("eighteenth_source",files["case_source/supplier/EighteenthSource.lean.txt"],er.source);pin("eighteenth_audit",files["case_source/supplier/EighteenthAudit.lean.txt"],er.audit);
 const oldM=J("case_source/current_context/accepted_imports.json"),m=J("current_context/accepted_imports.json"),ad=J("accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json");
 eq("old57_count",oldM.imports.length,57);eq("current58_count",m.imports.length,58);ok("unique_accepted",new Set(m.imports.map(x=>x.module)).size===58);
 eq("old_providers",m.providers,oldM.providers);eq("old_records",m.records,oldM.records);
 for(let i=0;i<57;i++)eq("old_complete_record_"+i,m.imports[i],oldM.imports[i]);
 for(const [i,x] of m.imports.entries())for(const k of ["source","object"])ok("accepted_pin_"+k+"_"+i,x[k].bytes>0&&/^[a-f0-9]{64}$/.test(x[k].sha256));
 eq("admission_status",ad.status,"ROOT_ACCEPTED_EXACT_SEVENTEENTH_CARRY_MODULO_NATIVE_ORIGINAL");eq("native_admitted",ad.native_acceptance,true);
 eq("admitted_scope",ad.scope,{accepted_inputs_before:57,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:58,native_stages:3});
 eq("admitted_public_counts",[ad.original_binders,ad.original_premises,ad.conclusion_implications,ad.additional_public_premises],[17,14,5,0]);
 const last=m.imports[57];eq("admitted_module",last.module,ad.source.module);eq("admitted_commit",last.original_acceptance.commit,"2b87e5f6ae0bf995a6d8a9b14704b3c1905f4fe3");
 pin("admission_receipt",files["accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json"],last.original_acceptance.receipt);
 for(const k of ["bytes","sha256","git_blob_sha1"]){eq("admitted_source_"+k,last.source[k],ad.source[k]);eq("admitted_object_"+k,last.object[k],ad.new_object[k]);}
 eq("admitted_raw_mode",last.object.original_zip_mode_raw,33188);eq("admitted_permission_mode",last.object.original_permission_mode,420);
 pin("admitted_source_same_historical",files["case_source/seventeenth/Source.lean.txt"],ad.source);pin("admitted_audit_same_historical",files["case_source/seventeenth/FullTypeAudit.lean.txt"],ad.audit);
 eq("old_proof_compilations",ad.prior_accepted_source_compilations,0);eq("old_replays",ad.prior_accepted_replays,0);
 const ag=J("accepted58_admission/ADMITTED_SOURCE_GRAPH.json");eq("admitted_graph",[ag.nodes,ag.project_edges,ag.standard_edges,ag.reachable_nodes],[58,95,5,58]);

 const g=J("EXACT_SOURCE_CLOSURE.json"),og=J("case_source/EXACT_SOURCE_CLOSURE.json"),gm=new Map(g.graph);
 eq("current_graph_counts",[g.accepted_inputs,g.pending_dependencies,g.new_modules,g.endpoints,g.total_nodes,g.project_edges,g.standard_edges],[58,2,1,1,61,98,5]);
 eq("unique_graph_nodes",gm.size,61);eq("target_import",gm.get(module),[review.module]);
 for(const [n,d] of og.graph)eq("old_graph_"+n,gm.get(n),d);
 for(const x of m.imports)eq("accepted_graph_"+x.module,gm.get(x.module),x.imports);
 let edges=0;const external=[];for(const [n,deps] of g.graph)for(const d of deps){if(gm.has(d))edges++;else external.push([n,d]);}
 eq("actual_project_edges",edges,98);eq("actual_standard_edges",external.length,5);eq("standard_edge_rows",external,g.standard_import_edges);
 const seen=new Set(),active=new Set(),order=[];let cycle=false;
 function visit(n){if(seen.has(n))return;if(active.has(n)){cycle=true;return;}active.add(n);for(const d of gm.get(n)||[])if(gm.has(d))visit(d);active.delete(n);seen.add(n);order.push(n);}
 visit(module);ok("acyclic",!cycle);eq("reachable",seen.size,61);eq("topological_order",order,g.topological_order);
 eq("accepted_graph_modules",g.accepted_modules,m.imports.map(x=>x.module));eq("pending_names",g.pending.map(x=>x.module),[er.module,review.module]);
 for(const x of g.pending){eq("pending_native_"+x.module,x.native_acceptance,null);eq("pending_object_"+x.module,x.object,null);pin("pending_source_"+x.module,files[x.source.file],x.source);pin("pending_audit_"+x.module,files[x.audit.file],x.audit);}
 pin("graph_source",s,g.target.source);pin("graph_audit",a,g.target.audit);
 const grafts=J("INPUT_GRAFTS.json");
 eq("graft_count",grafts.grafts.length,4);eq("graft_rows",grafts.rows.length,158);ok("graft_unique_rows",new Set(grafts.rows.map(x=>x.path)).size===158);
 const expected=[
 ["case_source","47a745402c0fea72bf5bfaea94250811aace412b","0a192944614b37753091e6901964ea5825857536",128],
 ["case_review","27d140de8d040acb94331bbaf7a340e48f72e326","5031d5c7cc6c1d175de60e4202cc9e24db12364c",18],
 ["case_root_authentication","d5ad7f58dec19dd4b90d2bff9424d108067a3ace","840f66444376e02ebc7d79b83a2bc2b5d53b4037",6],
 ["accepted58_admission","2b87e5f6ae0bf995a6d8a9b14704b3c1905f4fe3","5fc5d49781027b829a3236be64f608681eefb706",6]];
 for(let i=0;i<expected.length;i++){const [prefix,commit,tree,count]=expected[i],x=grafts.grafts[i];eq("graft_identity_"+i,[x.prefix,x.commit,x.packet_tree,x.files],[prefix,commit,tree,count]);
  const rows=grafts.rows.filter(r=>r.path.startsWith(prefix+"/")).map(r=>({...r,path:r.path.slice(prefix.length+1)}));eq("graft_count_"+i,rows.length,count);eq("graft_tree_"+i,H.buildGitTree(rows,H).sha,tree);
  for(const r of rows){const p=prefix+"/"+r.path;eq("graft_mode_"+p,r.mode,"100644");ok("graft_hash_format_"+p,/^[a-f0-9]{64}$/.test(r.sha256)&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1));if(files[p]!==undefined)pin("graft_whole_"+p,files[p],r);}
 }
 const claim=J("ACTUAL_SOURCE_CLAIM.json");
 eq("source_claim",claim,{taskId:"p196-r64-fourteen-three-nine-seven-twentieth-source",agentNumber:64,owner:"bowen",fence:1,updatedAt:1798349533084,expiresAt:1798350433084});
 eq("scope_claim",scope.task,claim);eq("scope_status",scope.status,"SOURCE_ONLY_UNCOMPILED_AWAITING_INDEPENDENT_REVIEW");
 eq("scope_counts",scope.scope,{accepted_inputs:58,pending_dependencies:2,new_modules:1,endpoints:1,nodes:61,project_edges:98,standard_edges:5});
 for(const k of ["proof_execution","arithmetic_enumeration","model_execution","original_acquisitions","ref_updates"])eq("zero_"+k,scope[k],0);
 eq("review_pending",scope.current_independent_source_approval,null);eq("native_pending",scope.current_native_acceptance,null);eq("global_closure_not_claimed",scope.global_K3_closure_claimed,false);
 ok("unique_check_ids",new Set(checks.map(x=>x.id)).size===checks.length);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",module,endpoint,check_count:checks.length,failed_count:failed.length,failed,checks,scope:{accepted_inputs:58,pending_dependencies:2,new_modules:1,endpoints:1,nodes:61,project_edges:98,standard_edges:5},execution:{pure_JavaScript_DATA:true,proof_execution:0,arithmetic_enumeration:0,model_execution:0,controller_execution:0,original_acquisitions:0,ref_updates:0},qualification:"Bounded source text, exact bytes, complete types, graph and provenance only. No Lean elaboration or independent source approval is asserted. Historical supplier checker suites were not rerun."};
}
