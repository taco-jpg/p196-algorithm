function checkTwentiethText(files,H){
 const c=[],ok=(id,x)=>c.push({id,passed:!!x}),eq=(id,x,y)=>ok(id,H.canon(x)===H.canon(y)),J=p=>JSON.parse(files[p]);
 const t=J("PUBLIC_TYPES.json"),sp="draft/"+t.module.split(".").at(-1)+".lean.txt",s=files[sp],a=files["draft/FullTypeAudit.lean.txt"],prior=files["case_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"],pr=J("case_review/INDEPENDENT_SOURCE_REVIEW.json");
 eq("exact_current_source",H.fingerprint(s).sha256,"834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b");eq("exact_current_audit",H.fingerprint(a).sha256,"d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
 const name=t.endpoint.split(".").at(-1),p=s.indexOf("theorem "+name),q=a.indexOf("\nexample"),st=s.slice(p+("theorem "+name).length,s.indexOf(" := by",p)),at=a.slice(q+8,a.indexOf(" := by",q));
 eq("actual_full_source_type",st,t.complete_source_type);eq("actual_full_literal_type",at,t.complete_literal_audit_type);eq("exact_prior_telescope",t.public_telescope,pr.public_telescope);
 const names=[];let depth=0,start=0;for(let i=0;i<t.public_telescope.length;i++){if(t.public_telescope[i]==="("){if(!depth)start=i+1;depth++;}else if(t.public_telescope[i]===")"){depth--;if(!depth)names.push(t.public_telescope.slice(start,i).split(":")[0].trim());}}
 eq("full17_binder_order",names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);eq("proof_premises14",names.filter(n=>n.startsWith("h")).length,14);eq("public_counts",[t.original_binders,t.original_premises,t.conclusion_implications,t.additional_public_premises],[17,14,5,0]);
 const prefix=t.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n    ";
 eq("prior_source_type",t.prior_complete_source_type,pr.complete_source_type);eq("prior_literal_type",t.prior_complete_literal_audit_type,pr.complete_literal_audit_type);
 eq("whole_source_conclusion_extension",st,prefix+"(\n    "+pr.complete_source_type.slice(prefix.length)+"\n    ) ∧\n    "+t.new_appendix);
 eq("whole_literal_conclusion_extension",at,prefix+"(\n    "+pr.complete_literal_audit_type.slice(prefix.length)+"\n    ) ∧\n    "+t.new_literal_appendix);
 eq("identical_added_source_literal_conclusion",t.new_appendix,t.new_literal_appendix);ok("exact_required_U20_support",t.new_appendix==="(columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →\n      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →\n      23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧\n      (columnSum d L 20 = 9 ∨\n        (11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)))");
 const cor=J("STATIC_TACTIC_CORRECTION.json"),old=files["history/early_source/Source.lean.txt"];
 ok("unique_correction_before",old.split(cor.before).length===2);ok("unique_correction_after",s.split(cor.after).length===2);eq("whole_tactic_forward",old.replace(cor.before,cor.after),s);eq("whole_tactic_inverse",s.replace(cor.after,cor.before),old);ok("available_core_by_cases",cor.after.includes("by_cases hSmall")&&!/\bby_contra\b/.test(s));eq("correction_is_static",cor.actual_Lean_failure,false);
 const frame=J("PRIVATE_FRAME_RETURN_DELTA.json");let fw=frame.before,iv=frame.after;
 for(const g of frame.groups){ok("frame_unique_"+g.id,fw.split(g.before).length===2);fw=fw.replace(g.before,g.after);}for(const g of frame.groups.slice().reverse())iv=iv.replace(g.after,g.before);
 eq("frame_four_edits",frame.groups.length,4);eq("frame_full_forward",fw,frame.after);eq("frame_full_inverse",iv,frame.before);ok("actual_supplier_frame",prior.includes(frame.before));ok("current_extended_frame",s.includes(frame.after));
 const copies=J("EXACT_PRIVATE_COPIES.json");eq("literal_copy_count",copies.copies.length,32);
 for(const x of copies.copies){const current=s.slice(x.current_char_start,x.current_char_end),old=prior.slice(x.supplier_char_start,x.supplier_char_end);eq("copy_bytes:"+x.name,current,old);eq("copy_identity:"+x.name,H.fingerprint(current),{bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode});ok("copy_unique:"+x.name,s.split(current).length===2);eq("copy_provider:"+x.name,x.supplier_commit,"47a745402c0fea72bf5bfaea94250811aace412b");}
 const headers=J("DECLARATION_HEADERS.json");eq("all35_declarations",headers.headers.length,35);eq("actual_declaration_names",[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),headers.headers.map(x=>x.name));
 for(const x of headers.headers){ok("header_actual:"+x.name,s.split(x.header+" :=").length===2);eq("header_identity:"+x.name,H.fingerprint(x.header),x.header_identity);}
 const api=J("CURRENT_API_BINDINGS.json");eq("API_headers16",api.headers.length,16);
 for(const x of api.headers){const body=files[x.current_provider_file];eq("API_body:"+x.name,H.fingerprint(body),x.current_provider_identity);eq("API_exact_header:"+x.name,body.slice(x.current_provider_char_start,x.current_provider_char_start+x.header.length),x.header);eq("API_UTF8_offset:"+x.name,H.utf8(body.slice(0,x.current_provider_char_start)).length,x.current_provider_byte_start);eq("API_header_identity:"+x.name,H.fingerprint(x.header),x.header_identity);}
 ok("sole_current_import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+pr.module);ok("audit_import_current",a.startsWith("import "+t.module+"\n"));
 ok("audit_direct_application",a.includes(" := by\n  exact "+t.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n")&&!/\n\s*intro\b/.test(a));
 for(const [label,b]of [["source",s],["audit",a]])eq(label+"_one_print_axioms",[...b.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[t.endpoint]);
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms[^\n]*/gm,"");
 ok("no_proof_holes_custom_axioms_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));ok("no_unqualified_output",!/(?<![A-Za-z0-9_.])output\s/.test(code));
 const proof=s.slice(s.indexOf(" := by",p));ok("one_actual_witness_extraction",proof.split("actual_grand_three_frame t ht d L").length===2);ok("retained_original_hypotheses_passed",proof.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));ok("internally_derived_width_before_column20",proof.indexOf("have hW22")<proof.indexOf("have hP20lower"));
 ok("positive_predecessor_explicit",proof.includes("have hP20lower : 1 ≤ columnSum p W 20"));ok("W21_boundary_explicit",proof.includes("simpa only [hW21] using hPad.2.2.2.1 1"));ok("T20_bound_explicit",proof.includes("have hT20upper : T (columnSum d L) L 20 ≤ 9"));ok("prior_first_conjunct_retained",proof.includes("refine ⟨hOld, ?_⟩"));
 return c;
}

function checkTwentiethPacket({files,rows,evidence},H){
 const c=[],ok=(id,x)=>c.push({id,passed:!!x}),eq=(id,x,y)=>ok(id,H.canon(x)===H.canon(y)),J=p=>JSON.parse(files[p]),rm=new Map(rows.map(x=>[x.path,x]));
 eq("exact_candidate_commit",evidence.raw_commit.sha,"f1300886f27fab2d29a6f47121249655cf0d967f");eq("exact_candidate_tree",evidence.raw_commit.tree.sha,"57573931e9d591020d7f7c8413aae52c5cccdd44");eq("sole_preexecution_parent",evidence.raw_commit.parents.map(x=>x.sha),["37e8c8f0eaac755e1889ec3f5bbe5759c83570dd"]);eq("preexecution_parent_corrected",evidence.provenance_commit.parents.map(x=>x.sha),["29a86dcd0d1ab2d02000a7b3ca860af0b62abd33"]);
 eq("complete194_bindings",rows.length,194);eq("unique194",rm.size,194);eq("complete_raw_tree",evidence.packet_tree.truncated,false);eq("raw_tree_identity",evidence.packet_tree.sha,"90890a0608a34cf8e12af2615bab3d723d62f6a5");
 const raw=new Map(evidence.packet_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));eq("raw194_leaves",raw.size,194);
 for(const x of rows){const y=raw.get(x.path);eq("actual_git:"+x.path,y&&[y.mode,y.size,y.sha],["100644",x.bytes,x.git_blob_sha1]);ok("sha256_format:"+x.path,/^[a-f0-9]{64}$/.test(x.sha256));}
 const built=H.buildGitTree(rows,H);eq("computed_packet",built.sha,evidence.packet_tree.sha);eq("computed_tree_count",built.tree_count,35);
 for(const t of built.trees)if(t.path)eq("actual_subtree:"+t.path,evidence.packet_tree.tree.find(x=>x.path===t.path)?.sha,t.sha);
 for(const [path,body]of Object.entries(files))eq("complete_read:"+path,H.fingerprint(body),((x)=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode}))(rm.get(path)));
 const manifest=J("SOURCE_MANIFEST.json"),body=J("BODY_BINDINGS.json");eq("manifest193",manifest.rows.length,193);eq("body192",body.rows.length,192);
 for(const x of manifest.rows)eq("manifest_row:"+x.path,x,rm.get(x.path));for(const x of body.rows)eq("body_row:"+x.path,x,rm.get(x.path));
 const graft=J("INPUT_GRAFTS.json");eq("four_grafts",graft.grafts.length,4);eq("all158_graft_records",graft.rows.length,158);
 for(const g of graft.grafts){const r=rows.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({...x,path:x.path.slice(g.prefix.length+1)}));eq("graft_count:"+g.prefix,r.length,g.files);eq("graft_tree:"+g.prefix,H.buildGitTree(r,H).sha,g.packet_tree);eq("graft_bytes:"+g.prefix,r.reduce((a,b)=>a+b.bytes,0),g.bytes);eq("actual_graft_subtree:"+g.prefix,evidence.packet_tree.tree.find(x=>x.path===g.prefix)?.sha,g.packet_tree);}
 for(const x of graft.rows)eq("graft_exact_row:"+x.path,x,rm.get(x.path));
 const prior=J("case_source/SOURCE_MANIFEST.json");for(const x of prior.rows)eq("prior_source_manifest:"+x.path,rm.get("case_source/"+x.path),{...x,path:"case_source/"+x.path});
 const old=J("case_source/current_context/accepted_imports.json"),current=J("current_context/accepted_imports.json"),ad=J("accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json");
 eq("original57_records",current.imports.slice(0,57),old.imports);eq("original_providers_unchanged",current.providers,old.providers);eq("original_runtime_records_unchanged",current.records,old.records);eq("current58_records",current.imports.length,58);
 eq("genuine_supplier_receipt_hash",H.fingerprint(files["accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256,"1dfc62a00e8232cce4e87e4effbcb73f5c8229a386383b5f3f66d8d25128c793");ok("supplier_accepted",ad.native_acceptance===true);eq("supplier_scope",ad.scope,{accepted_inputs_before:57,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:58,native_stages:3});
 const last=current.imports[57];eq("new_accepted_module",last.module,ad.source.module);eq("new_accepted_commit",last.original_acceptance.commit,"2b87e5f6ae0bf995a6d8a9b14704b3c1905f4fe3");
 for(const k of ["bytes","sha256","git_blob_sha1"]){eq("new_source_"+k,last.source[k],ad.source[k]);eq("new_object_"+k,last.object[k],ad.new_object[k]);}
 eq("raw_posix_mode",last.object.original_zip_mode_raw,33188);eq("permission_mode",last.object.original_permission_mode,420);
 for(const p of ["case_source/history/f2ae/reference/Foundation.lean.txt","reference/Profiles.lean.txt"])ok("accepted_API_provider:"+p,current.imports.some(x=>x.source.sha256===H.fingerprint(files[p]).sha256));
 const g=J("EXACT_SOURCE_CLOSURE.json"),og=J("case_source/EXACT_SOURCE_CLOSURE.json"),gm=new Map(g.graph),scope=J("SOURCE_SCOPE.json");
 eq("scope61_98_5",[g.accepted_inputs,g.pending_dependencies,g.new_modules,g.endpoints,g.total_nodes,g.project_edges,g.standard_edges],[58,2,1,1,61,98,5]);eq("unique61_nodes",gm.size,61);
 for(const [n,d]of og.graph)eq("retained_graph:"+n,gm.get(n),d);for(const x of current.imports)eq("accepted_import_edges:"+x.module,gm.get(x.module),x.imports);
 const expectedExternal=[];let edges=0;for(const [n,ds]of g.graph)for(const d of ds)gm.has(d)?edges++:expectedExternal.push([n,d]);eq("actual98_project_edges",edges,98);eq("actual5_Std_edges",expectedExternal,g.standard_import_edges);ok("only_Std_external_edges",expectedExternal.length===5&&expectedExternal.every(x=>x[1]==="Std"));
 const seen=new Set(),active=new Set(),order=[];let cycle=false;function walk(n){if(seen.has(n))return;if(active.has(n)){cycle=true;return;}active.add(n);for(const x of gm.get(n)||[])if(gm.has(x))walk(x);active.delete(n);seen.add(n);order.push(n);}walk(scope.module);ok("graph_acyclic",!cycle);eq("all61_reachable",seen.size,61);eq("exact_topological_order",order,g.topological_order);
 eq("sole_new_graph_edge",gm.get(scope.module),[J("case_review/INDEPENDENT_SOURCE_REVIEW.json").module]);eq("pending2_exact",J("PENDING_DEPENDENCIES.json").pending,g.pending);
 for(const p of g.pending){ok("pending_status:"+p.module,p.native_acceptance===null&&p.object===null);eq("pending_source_pin:"+p.module,H.fingerprint(files[p.source.file]).sha256,p.source.sha256);eq("pending_audit_pin:"+p.module,H.fingerprint(files[p.audit.file]).sha256,p.audit.sha256);}
 eq("source_review_role",J("CURRENT_REVIEW_ROUTING.json").current_assigned_independent_source_reviewer,"Uniform");ok("target_uncompiled",J("FINAL_STATUS.json").native_acceptance===null&&scope.current_native_acceptance===null);
 return c;
}

function checkTwentiethEvidence({files,rows,evidence},H){
 const c=[],ok=(id,x)=>c.push({id,passed:!!x}),eq=(id,x,y)=>ok(id,H.canon(x)===H.canon(y)),J=p=>JSON.parse(files[p]),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode}),rm=new Map(rows.map(x=>[x.path,x]));
 eq("corrected_sole_early_parent",evidence.corrected_raw.parents.map(x=>x.sha),["ba0f4b503ea6a6191871d18df35e0b5b094b2a80"]);
 eq("early_root_auth_parent",evidence.early_raw.parents.map(x=>x.sha),["d5ad7f58dec19dd4b90d2bff9424d108067a3ace"]);
 eq("corrected_frozen_count",Object.keys(evidence.corrected_bindings).length,9);
 for(const [p,b] of Object.entries(evidence.corrected_bindings))eq("corrected_path_unchanged:"+p,pin(rm.get(p)),b);
 eq("exact185_additions",rows.filter(x=>!Object.hasOwn(evidence.corrected_bindings,x.path)).length,185);
 const sp=evidence.spine,leaf="f86-fourteen-three-nine-seven-twentieth-source-20261225",normal=x=>x.map(y=>({path:y.path,mode:y.mode,type:y.type,sha:y.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 for(const [level,child]of [["root","research"],["research","checkpoints"],["checkpoints",leaf]]){
  const a=sp["current_"+level],b=sp["corrected_"+level];
  ok("complete_spine:"+level,a.truncated===false&&b.truncated===false);
  eq("exact_outside_packet:"+level,normal(a.tree.filter(x=>x.path!==child)),normal(b.tree.filter(x=>x.path!==child)));
  eq("computed_current_spine:"+level,H.hashEntries(a.tree,H),a.sha);eq("computed_prior_spine:"+level,H.hashEntries(b.tree,H),b.sha);
 }
 eq("current_root_raw",sp.current_root.sha,evidence.raw_commit.tree.sha);eq("prior_root_raw",sp.corrected_root.sha,evidence.corrected_raw.tree.sha);
 for(const side of ["current","corrected"]){eq("root_research_link:"+side,sp[side+"_root"].tree.find(x=>x.path==="research").sha,sp[side+"_research"].sha);eq("research_checkpoints_link:"+side,sp[side+"_research"].tree.find(x=>x.path==="checkpoints").sha,sp[side+"_checkpoints"].sha);}
 eq("current_packet_link",sp.current_checkpoints.tree.find(x=>x.path===leaf).sha,evidence.packet_tree.sha);
 eq("prior_packet_reconstruction",H.buildGitTree(Object.entries(evidence.corrected_bindings).map(([path,b])=>({path,...b})),H).sha,sp.corrected_checkpoints.tree.find(x=>x.path===leaf).sha);
 const authoritative=[
 ["case_review/INDEPENDENT_SOURCE_REVIEW.json","c21294d5bcaed1dea989063b3bf7e9f4fa3ac7f9915a2d5c5cb558c918c58d8f"],
 ["case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json","60e95004543298e89619efb1822d7bf273f9c4b5120894ee1088135ba071c8c0"],
 ["case_source/supplier_review/INDEPENDENT_SOURCE_REVIEW.json","4ee1a7ae794133f712dd4be88179f4bc58788bcdd7fd2aee36a63885660f60b4"],
 ["case_source/supplier_root/ROOT_SOURCE_AUTHENTICATION.json","0c9e6755f68f902ced5ee7b2397595b4543fd86ee30be5d1eddb3bd80e32ca2e"],
 ["accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json","1dfc62a00e8232cce4e87e4effbcb73f5c8229a386383b5f3f66d8d25128c793"]];
 for(const [p,sha]of authoritative)eq("genuine_whole_authority:"+p,H.fingerprint(files[p]).sha256,sha);
 const cr=J("case_review/INDEPENDENT_SOURCE_REVIEW.json"),er=J("case_source/supplier_review/INDEPENDENT_SOURCE_REVIEW.json"),ca=J("case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),ea=J("case_source/supplier_root/ROOT_SOURCE_AUTHENTICATION.json");
 eq("Case_review_current_commit",cr.candidate.commit,"47a745402c0fea72bf5bfaea94250811aace412b");eq("Case_root_current_commit",ca.candidate.commit,cr.candidate.commit);eq("Case_root_genuine",ca.genuine.commit,"27d140de8d040acb94331bbaf7a340e48f72e326");
 eq("Eighteenth_review_current_commit",er.candidate.commit,"725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad");eq("Eighteenth_root_current_commit",ea.source.commit,er.candidate.commit);eq("Eighteenth_root_genuine",ea.genuine_source_review.commit,"162e23ed71123373490e8d21679669442ff24fcc");
 for(const [label,r]of [["Case",cr],["Eighteenth",er]]){eq(label+"_source_only_schema",[r.schema,r.status,r.exact_source_scope.new_modules,r.exact_source_scope.endpoints],[1,"PASS_UNCOMPILED",1,1]);eq(label+"_original17_14_5",[r.original_binders,r.original_premises,r.conclusion_implications],[17,14,5]);ok(label+"_no_native_inferred",r.native_acceptance===null);}
 for(const [prefix,commit]of [["case_source","47a745402c0fea72bf5bfaea94250811aace412b"],["case_review","27d140de8d040acb94331bbaf7a340e48f72e326"],["case_root_authentication","d5ad7f58dec19dd4b90d2bff9424d108067a3ace"]]){
  const o=evidence.origin_commits[prefix],g=J("INPUT_GRAFTS.json").grafts.find(x=>x.prefix===prefix);eq("origin_actual_commit:"+prefix,o.sha,commit);
  for(const x of o.files||[]){if(x.filename.startsWith(g.root+"/")){const path=prefix+"/"+x.filename.slice(g.root.length+1);ok("origin_added_body_exists:"+path,rm.has(path));eq("origin_exact_blob:"+path,rm.get(path)?.git_blob_sha1,x.sha);}}
 }
 const ad=J("accepted58_admission/ROOT_NATIVE_ACCEPTANCE.json"),compat=J("DEPENDENCY_SELECTION_COMPATIBILITY.json");
 eq("accepted_supplier_exact_source",H.fingerprint(files["case_source/seventeenth/Source.lean.txt"]).sha256,ad.source.sha256);
 eq("accepted_supplier_exact_audit",H.fingerprint(files["case_source/seventeenth/FullTypeAudit.lean.txt"]).sha256,ad.audit.sha256);
 eq("actual_original_stages",ad.stages.map(x=>[x.stage,x.status,x.returncode]),[["compile","passed",0],["official_replay","passed",0],["imported_audit","passed",0]]);
 eq("accepted_exact_object",ad.new_object.sha256,"ca0ccd1f9a151564161e46ffc5b220cec07ec8832407b2f9085cdb2169c75d3c");eq("accepted_object_bytes",ad.new_object.bytes,7418200);
 eq("historical_current_scope_separate",[compat.historical_scope,compat.current_scope],[[57,2,1,60,97,5],[58,2,1,61,98,5]]);ok("historical_receipts_preserved",compat.unchanged_historical_receipts===true&&compat.no_old_proof_rerun===true);
 const claim=J("ACTUAL_SOURCE_CLAIM.json");eq("frozen_issuance",claim,{taskId:"p196-r64-fourteen-three-nine-seven-twentieth-source",agentNumber:64,owner:"bowen",fence:1,updatedAt:1798349533084,expiresAt:1798350433084});eq("scope_issuance",J("SOURCE_SCOPE.json").task,claim);
 eq("current_author_role",J("ROLE_AND_EXECUTION_BOUNDARY.json").author,"Cap");eq("current_reviewer_route",J("CURRENT_REVIEW_ROUTING.json").current_assigned_independent_source_reviewer,"Uniform");
 const cov=evidence.coverage;eq("whole71_current_texts",Object.keys(files).length,71);eq("whole71_coverage_records",Object.keys(cov).length,71);for(const [p,x]of Object.entries(cov))eq("whole_read_coverage_identity:"+p,pin(x),pin(rm.get(p)));
 const graft=J("INPUT_GRAFTS.json"),gp=new Set(graft.rows.map(x=>x.path));eq("whole_current_authored36",Object.keys(files).filter(p=>!gp.has(p)).length,36);eq("selected_graft_whole35",Object.keys(files).filter(p=>gp.has(p)).length,35);eq("tree_prior_custody_only123",rows.filter(x=>!Object.hasOwn(files,x.path)).length,123);
 const side=evidence.author_sidecar,read=JSON.parse(side.bodies["SOURCE_READBACK.json"]),actual=JSON.parse(side.bodies["ACTUAL_GIT_READBACK.json"]),normalSide=side.normal;
 eq("author_sidecar_actual_commit",side.raw.sha,"6ca94e84cd0cd117694da1e9a53f9b72d85707c1");eq("author_sidecar_sole_parent",side.raw.parents.map(x=>x.sha),[evidence.raw_commit.sha]);eq("author_sidecar_exact_three_adds",normalSide.files.map(x=>x.status),["added","added","added"]);
 eq("author_sidecar_same_candidate",read.candidate.commit,evidence.raw_commit.sha);eq("author_sidecar194",read.current_files,194);eq("author_sidecar_byte_total",read.current_bytes,rows.reduce((a,x)=>a+x.bytes,0));
 for(const [p,b]of Object.entries(side.bodies)){const r=normalSide.files.find(x=>x.filename.endsWith("/"+p));eq("author_sidecar_whole_blob:"+p,H.fingerprint(b).git_blob_sha1,r?.sha);}
 eq("author_readback_known_sha",H.fingerprint(side.bodies["SOURCE_READBACK.json"]).sha256,"61b87c05e54099016eee9594694d5e15e0ec2f3a65f24c6c8ab9cfb0a9e73dfc");
 eq("author_actual_rows",actual.rows,rows);eq("author_exact185_delta",read.exact_delta_from_corrected,{base:"29a86dcd0d1ab2d02000a7b3ca860af0b62abd33",added:185,modified:0,deleted:0,outside:0,complete_compare:true});
 const repro=evidence.author_reproduction;eq("current_author1889_exact",[repro.check_count,repro.failed_count,repro.byte_exact],[1889,0,true]);eq("current_author_report_identity",repro.identity,H.fingerprint(files["AUTHOR_DATA_CHECKS.json"]));ok("historical_suites_not_rerun",repro.historical_supplier_suites_reexecuted===false&&repro.wrapper_executed===false);
 return c;
}

function verifyIndependentSevenTwentieth(input,H){
 const checks=[...checkTwentiethText(input.files,H),...checkTwentiethPacket(input,H),...checkTwentiethEvidence(input,H)];
 const failed=checks.filter(x=>!x.passed);
 if(new Set(checks.map(x=>x.id)).size!==checks.length)throw new Error("Duplicate independent check id");
 return {schema:1,status:failed.length?"FAIL":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate_commit:"f1300886f27fab2d29a6f47121249655cf0d967f",check_count:checks.length,failed_count:failed.length,checks,failed,execution:"Actual pure Cloud JavaScript DATA; no Lean, model, controller, project helper, original endpoint, or ref action."};
}