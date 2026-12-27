"use strict";
/* Independent source-text DATA only. Does not execute Lean, controller, model, native helpers or providers. */
function verifyCaseTimeoutRepairReview(input,H) {
 const F=input.files,G=input.git,fp=H.fingerprint,same=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]);
 const checks=[],ids=new Set();function ck(name,pass,detail){if(ids.has(name))throw Error("duplicate "+name);ids.add(name);const r={name,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);}
 const T=J("PUBLIC_TYPES.json"),D=J("SOURCE_DELTA.json"),B=J("BODY_BINDINGS.json"),M=J("SOURCE_MANIFEST.json"),U=J("IMMUTABLE_REUSE_BINDINGS.json"),scope=J("SOURCE_SCOPE.json"),context=J("CURRENT_SOURCE_CONTEXT.json");
 const s=F[T.source.file],old=F["prior_source/"+T.source.file],audit=F[T.audit.file],oldAudit=F["prior_source/"+T.audit.file],oldTypes=J("prior_source/PUBLIC_TYPES.json");
 const oldReview=J("prior_review/INDEPENDENT_SOURCE_REVIEW.json"),oldRoot=J("prior_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 const rows=M.rows.concat([{path:"SOURCE_MANIFEST.json",...fp(F["SOURCE_MANIFEST.json"])}]),actual=G.recursive_packet.tree.filter(x=>x.type==="blob");
 ck("actual.candidate_commit",G.raw_commit.sha==="282f9f6f4d76dcd70af709928f0813f8f0c4558e"&&G.raw_commit.tree.sha==="1114d7f3c85915665a6fd8b9f1536df1880a4c77"&&same(G.raw_commit.parents.map(p=>p.sha),["0babc7ae77a7714a041c7bc9dd86afc429c5bf54"]));
 ck("actual.early_actual_failure_parent",G.early_raw.sha==="0babc7ae77a7714a041c7bc9dd86afc429c5bf54"&&same(G.early_raw.parents.map(p=>p.sha),["cc11e035c0a1c4d20760e5dfadf71dbc8a6f722d"]));
 ck("actual.packet_complete",G.recursive_packet.sha==="60f54b31d629f4b2e9101adb6e1a7820f1b397ad"&&G.recursive_packet.truncated===false&&G.recursive_packet.tree.length===244&&actual.length===202&&rows.length===202);
 ck("actual.full_packet_tree_reconstruction",H.buildGitTree(rows,H).sha===G.recursive_packet.sha);
 for(const r of rows){
  const a=actual.find(x=>x.path===r.path);
  ck("actual.leaf:"+r.path,a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);
 }
 ck("manifest.body_map_self_exclusion",B.rows.length===200&&same(B.rows,rows.filter(r=>!["BODY_BINDINGS.json","SOURCE_MANIFEST.json"].includes(r.path))));
 for(const [p,text]of Object.entries(F)){const r=rows.find(x=>x.path===p);ck("whole.current_input:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(text)[k]===r[k]));}
 ck("publication.exact_196_additions_two_metadata_modifications",G.final_changes.length===198&&G.final_changes.filter(x=>x.status==="added").length===196&&same(G.final_changes.filter(x=>x.status==="modified").map(x=>x.path.split("/").at(-1)).sort(),["README.md","SOURCE_SCOPE.json"]));
 ck("publication.all_final_paths_current",G.final_changes.every(x=>x.path.startsWith(G.candidate_root+"/")&&rows.some(r=>G.candidate_root+"/"+r.path===x.path&&r.git_blob_sha1===x.sha)));
 ck("publication.early_exact_six_additions",G.early_changes.length===6&&G.early_changes.every(x=>x.status==="added"&&x.path.startsWith(G.candidate_root+"/")));
 const unchangedEarly=G.early_changes.filter(x=>!["README.md","SOURCE_SCOPE.json"].includes(x.path.split("/").at(-1)));
 ck("publication.four_proof_type_early_bodies_exact",unchangedEarly.length===4&&unchangedEarly.every(x=>rows.some(r=>G.candidate_root+"/"+r.path===x.path&&r.git_blob_sha1===x.sha)));
 const spine=G.base_failure_spine,newName=G.candidate_root.split("/").at(-1);
 ck("publication.new_root_absent_from_failure_parent",!spine[2].entries.some(x=>x.path===newName)&&G.base_failure_commit.sha==="cc11e035c0a1c4d20760e5dfadf71dbc8a6f722d");
 let tree=H.hashEntries(spine[2].entries.concat([{path:newName,type:"tree",mode:"040000",sha:G.recursive_packet.sha}]),H);
 for(let i=1;i>=0;i--)tree=H.hashEntries(spine[i].entries.map(x=>x.path===spine[i].segment?{...x,sha:tree}:x),H);
 ck("publication.entire_repository_only_new_root",tree===G.raw_commit.tree.sha);
 for(const g of U.grafts){
  ck("graft.complete_tree:"+g.prefix,H.buildGitTree(g.rows,H).sha===g.packet_tree&&g.rows.length===g.file_count);
  const projected=actual.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({path:x.path.slice(g.prefix.length+1),mode:x.mode,bytes:x.size,git_blob_sha1:x.sha}));
  ck("graft.actual_subtree:"+g.prefix,H.buildGitTree(projected,H).sha===g.packet_tree&&projected.length===g.file_count);
 }
 ck("graft.expected_128_18_6_14_6",same(U.grafts.map(g=>g.file_count),[128,18,6,14,6]));
 ck("source.current_full_identity",fp(s).bytes===96298&&fp(s).sha256==="250b3248ac27a5f1b9e9fad7ba653c626c6dd9f96ce4c537ad139cc1a2268a10"&&fp(s).git_blob_sha1==="f886d3fef98dcb75fd167a6f285e3f4e12e92d90");
 ck("source.original_failed_full_identity",fp(old).bytes===96184&&fp(old).sha256==="551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a");
 ck("audit.unchanged_full_bytes",audit===oldAudit&&fp(audit).bytes===13914&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
 ck("delta.exact_four_operation_ids",same(D.groups.map(g=>g.id),["private_width_successor_term","drop_projected_ancestor_aggregates","drop_used_fourth_column_aggregate","drop_used_same_history_plateau_aggregates"]));
 let forward=old;
 for(const g of D.groups){ck("delta.original_anchor:"+g.id,forward.split(g.before).length===2&&same(fp(g.before),g.before_identity)&&same(fp(g.after),g.after_identity));forward=forward.replace(g.before,g.after);}
 ck("delta.entire_forward",forward===s);
 let inverse=s;for(const g of D.groups.slice().reverse()){ck("delta.inverse_anchor:"+g.id,inverse.split(g.after).length===2);inverse=inverse.replace(g.after,g.before);}
 ck("delta.entire_inverse",inverse===old&&fp(s).bytes-fp(old).bytes===114);
 function declarations(text){
  const matches=[...text.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
  return matches.map((m,i)=>{const whole=text.slice(m.index,matches[i+1]?.index??text.length),split=whole.indexOf(":=");return{name:m[3],kind:m[2],private:!!m[1],offset:m.index,header:whole.slice(0,split),body:whole.slice(split),whole};});
 }
 const od=declarations(old),nd=declarations(s),bind=J("DECLARATION_BINDINGS.json"),changed=[];
 ck("declarations.exact_44",od.length===44&&nd.length===44&&bind.rows.length===44);
 for(let i=0;i<nd.length;i++){
  const a=od[i],b=nd[i],r=bind.rows[i];
  ck("declaration.header_unchanged:"+b.name,a.name===b.name&&a.kind===b.kind&&a.private===b.private&&a.header===b.header&&same(fp(b.header),r.header));
  ck("declaration.body_binding:"+b.name,same(fp(a.body),r.old_body)&&same(fp(b.body),r.current_body)&&(a.body!==b.body)===r.body_changed);
  if(a.body!==b.body)changed.push(b.name);
 }
 const endpointShort=T.endpoint.split(".").at(-1),pub=nd.find(x=>x.name===endpointShort),oldPub=od.find(x=>x.name===endpointShort),frame=nd.find(x=>x.name==="actual_grand_three_frame");
 ck("declarations.only_two_changed_bodies_42_exact",same(changed,["actual_grand_three_frame",endpointShort])&&bind.bodies_unchanged===42);
 ck("declarations.imports_options_open_namespaces_exact",old.slice(0,od[0].offset)===s.slice(0,nd[0].offset));
 const sourceType=s.split("theorem "+endpointShort)[1]?.split(" := by")[0],auditType=audit.split("\nexample")[1]?.split(" :=")[0];
 ck("types.full_source_exact",sourceType===T.complete_source_type&&sourceType===oldTypes.complete_source_type&&sourceType===oldReview.complete_source_type&&sourceType===oldReview.full_type);
 ck("types.full_literal_audit_exact",auditType===T.complete_literal_audit_type&&auditType===oldTypes.complete_literal_audit_type&&auditType===oldReview.complete_literal_audit_type&&auditType===oldReview.full_literal_type);
 ck("types.original17_14_five_and_LF",T.original_binders===17&&T.original_premises===14&&T.conclusion_implications===5&&sourceType.startsWith("\n")&&auditType.startsWith("\n")&&sourceType.startsWith(oldReview.public_telescope)&&auditType.startsWith(oldReview.public_telescope)&&same(oldReview.new_public_premises,[]));
 ck("types.old_entire_conclusion_and_appendix_retained",["prior_complete_source_type","prior_complete_literal_audit_type","new_appendix","new_literal_appendix","predicate_definition","predicate_call","predicate_literal_expansion"].every(k=>T[k]===oldTypes[k]));
 ck("types.explicit_full_audit_application",audit.includes(T.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 ck("types.no_new_public_premises",same(scope.original_boundary,{binders:17,premises:14,conclusion_implications:5,additional_public_premises:[]})&&same(D.scope.new_public_premises,[]));

 const width=D.groups[0];
 ck("math.width_exact_successor_term",width.after==="      have hW16 : 16 ≤ W := by\n        rw [hWV]\n        exact Nat.succ_le_succ hV15\n");
 ck("math.same_width_suppliers",frame.header.includes("15 ≤ V ∧ W = V + 1 ∧ L = W + 1")&&frame.body.includes("have hV15 : 15 ≤ V := grand_width_fifteen")&&frame.body.indexOf("have hV15 : 15 ≤ V")<frame.body.indexOf(width.after.trimStart()));
 ck("math.width_supplier_witnesses_preserved",frame.header===od.find(x=>x.name===frame.name).header&&frame.body.includes("a, p, V, W, ha, hp, hV15, hWV, hLW, hGrowA, hGrowP"));
 ck("math.no_core_import_or_axiom_added",!D.groups.map(g=>g.after).join("\n").match(/\b(?:sorry|admit|axiom|unsafe)\b/)&&old.slice(0,od[0].offset)===s.slice(0,nd[0].offset));
 const clearGroups=D.groups.slice(1),last=J("REMOVED_IDENTIFIER_LAST_USES.json"),expectedNames=["hFifth","hBase","hSev","hOld","hFourth","hTwo","hThird"];
 ck("math.exact_seven_proof_names",same(last.rows.map(r=>r.name),expectedNames)&&clearGroups.length===3);
 for(const row of last.rows){
  const g=clearGroups.find(x=>x.id===row.clear_group),endOld=old.indexOf(g.before)+g.before.length,endNew=s.indexOf(g.after)+g.after.length,re=new RegExp("\\b"+row.name+"\\b","g"),oldHits=[...old.slice(0,endOld).matchAll(re)];
  ck("math.last_use:"+row.name,oldHits.length>0&&oldHits.at(-1).index===row.last_original_offset&&old.slice(0,row.last_original_offset).split("\n").length===row.last_original_line);
  ck("math.no_later_dependency_name:"+row.name,!new RegExp("\\b"+row.name+"\\b").test(old.slice(endOld))&&!new RegExp("\\b"+row.name+"\\b").test(s.slice(endNew))&&row.later_occurrences===0);
 }
 ck("math.only_three_explicit_clear_insertions",clearGroups.every(g=>g.after.replace(/^  clear [^\n]+\n/m,"")===g.before)&&same(clearGroups.flatMap(g=>[...g.after.matchAll(/^  clear ([^\n]+)$/gm)].map(x=>x[1])),["hFifth hBase hSev hOld","hFourth","hTwo hThird"]));
 ck("math.old_conjunct_supplied_before_clear",pub.body.indexOf("refine ⟨hOld, ?_⟩")<pub.body.indexOf("clear hFifth hBase hSev hOld")&&pub.body.includes("have hEighteen := hOld.2 hUten hU14 hU15\n  clear hFifth hBase hSev hOld"));
 ck("math.extracted_required_ancestor_facts_retained",["have hTwo := hFifth.1.1.1.1.2 hUten","have hThird := hFifth.1.1.1.2 hUten","have hFourth := hFifth.1.1.2 hUten"].every(x=>pub.body.includes(x)&&pub.body.indexOf(x)<pub.body.indexOf("clear hFifth hBase hSev hOld")));
 ck("math.Qnine_retained_before_clear",pub.body.includes("    · exact hThree.2.1\n  clear hFourth\n  have hQ12")&&pub.body.indexOf("have hQnine")<pub.body.indexOf("clear hFourth"));
 const call="    actual_grand_three_frame t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine hTwo hThird hUten hU14\n";
 ck("math.exact_SAME_frame_call_retained",pub.body.includes(call+"  clear hTwo hThird\n")&&oldPub.body.includes(call)&&pub.body.split(call).length===2);
 const witness="obtain ⟨a, p, V, W, ha, hp, hV15, hWV, hLW, hGrowA, hGrowP,\n      hAP, hPU, hA1, hA11, hAl12, hP12, hP0, hP1,\n      hP13, hP14, hPl15, hPh15, _hLower15⟩ :=";
 ck("math.SAME_incoming_witness_projection_unchanged",pub.body.includes(witness)&&oldPub.body.includes(witness));
 ck("math.frame_named_hypotheses_are_propositions",frame.header.includes("Canonical (orbit 196 (t - 2)) a V")&&frame.header.includes("Canonical (orbit 196 (t - 1)) p W")&&frame.header.includes("(∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i)")&&frame.header.includes("(∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i)"));
 ck("math.no_reflected_index_or_finite_row_edit",clearGroups.every(g=>g.after.replace(/^  clear [^\n]+\n/m,"")===g.before)&&width.before==="      have hW16 : 16 ≤ W := by omega\n");
 ck("math.public_automation_not_expanded",(pub.body.match(/\bomega\b/g)||[]).length===48&&(oldPub.body.match(/\bomega\b/g)||[]).length===48&&(frame.body.match(/\bomega\b/g)||[]).length===0);
 const cost=J("COST_DIAGNOSIS.json");
 ck("math.no_measured_runtime_improvement_claim",cost.diagnosis.classification==="STATIC_COST_HYPOTHESIS_ONLY"&&cost.diagnosis.measured_hotspot===null&&cost.diagnosis.performance_improvement_measured===false&&scope.hotspot_identified===false&&scope.performance_improvement_measured===false);
 const runPath="original_failure/original/r64-eighteenth-case-exclusion-native/evidence/run.json",run=J(runPath),stage=run.stages[0],failure=J("original_failure/FAILURE_ASSESSMENT.json");
 ck("actual_failure.exact_failed_original_source",F["original_failure/original/r64-eighteenth-case-exclusion-native/lean/P196/Actual196NongrowthAdjacency/"+T.module.split(".").at(-1)+".lean"]===old);
 ck("actual_failure.exact_audit",F["original_failure/original/r64-eighteenth-case-exclusion-native/lean/Audits/"+T.module.split(".").at(-1)+".lean"]===audit);
 ck("actual_failure.timeout_not_diagnostic",run.status==="failed"&&run.source_commit==="d115e80eb59ea19bcaf54b9acd0de6490143a257"&&run.stages.length===1&&stage.returncode===124&&stage.timeout===true&&stage.seconds===1200.0193989709999&&stage.log_sha256===fp("").sha256);
 ck("actual_failure.empty_log_no_object",F["original_failure/original/r64-eighteenth-case-exclusion-native/evidence/"+T.module.split(".").at(-1)+".compile.log"]===""&&same(run.targets,[])&&same(stage.postcheck.new_object_hashes,{})&&failure.new_object===null);
 ck("actual_failure.no_prefix_rerun",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
 const im=J("accepted_context/accepted_imports.json"),cl=J("accepted_context/EXACT_SOURCE_CLOSURE.json"),ad=J("accepted_context/eighteenth_admission/ROOT_NATIVE_ACCEPTANCE.json"),graph=cl.graph;
 ck("authority.accepted59_unchanged",im.imports.length===59&&new Set(im.imports.map(x=>x.module)).size===59&&context.current_accepted_authority.count===59&&scope.current_accepted_inputs===59);
 for(const x of im.imports){const op=x.module.replaceAll(".","/")+".olean";ck("authority.exact_accepted_object:"+x.module,run.accepted_import_snapshot[op]===x.object.sha256&&run.accepted_import_links[op].object_sha256===x.object.sha256&&same(graph[x.module],x.imports));}
 ck("authority.current_accepted_supplier",ad.native_acceptance===true&&context.current_accepted_authority.commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad"&&im.imports.find(r=>r.module===graph[T.module][0]).object.sha256===ad.new_object.sha256);
 const nodes=Object.keys(graph),project=nodes.reduce((a,k)=>a+graph[k].filter(x=>Object.hasOwn(graph,x)).length,0),std=nodes.reduce((a,k)=>a+graph[k].filter(x=>x==="Std").length,0),seen=new Set();
 function walk(n){if(seen.has(n))return;seen.add(n);for(const d of graph[n]||[])if(Object.hasOwn(graph,d))walk(d);}walk(T.module);
 ck("closure.exact_60_97_5_reachable",nodes.length===60&&project===97&&std===5&&seen.size===60&&same(graph,run.source_graph));
 ck("closure.single_current_target_and_import",same(nodes.filter(n=>n!==T.module).sort(),im.imports.map(r=>r.module).sort())&&same([...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),graph[T.module]));
 ck("history.prior_source_review_stays_old",oldReview.candidate.commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&oldReview.native_acceptance===null&&oldReview.compiled===false&&context.previous_genuine_review.current_repair_covered===false);
 ck("history.old_root_not_current_approval",oldRoot.native_acceptance===null&&oldRoot.compiled===false&&oldRoot.approved_for_native===false&&context.previous_root_authentication.current_repair_covered===false);
 ck("scope.current_still_uncompiled",scope.current_source_approval===null&&scope.current_native_object===null&&context.current_native_acceptance===null&&context.current_new_object===null);
 ck("scope.original_contract_no_resource_change",scope.runtime_and_resources.changed===false&&scope.runtime_and_resources.wall_timeout_seconds===1200&&scope.runtime_and_resources.old_proof_reexecutions===0);
 const correction=J("DATA_SCHEMA_CORRECTION.json"),initial=J("history/initial_data/failed_report.json");
 ck("history.author_selector_failure_preserved",initial.check_count===480&&initial.failed===1&&initial.records.filter(r=>!r.pass).length===1&&initial.records.find(r=>!r.pass).name==="prior_root_not_current_repair_approval");
 const edit=correction.exact_checker_delta;
 ck("history.exact_author_checker_inverse",F["AUTHOR_DATA_CHECKER.js"].split(edit.after).length===2&&F["AUTHOR_DATA_CHECKER.js"].replace(edit.after,edit.before)===F[edit.original_file]&&correction.source_changed===false&&correction.audit_changed===false&&correction.old_authority_edited===false);
 ck("author.actual_484_report_reproduced",input.author_report_text===F["AUTHOR_DATA_CHECKS.json"]&&JSON.parse(input.author_report_text).check_count===484&&JSON.parse(input.author_report_text).failed===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_SOURCE_DATA":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate:G.raw_commit.sha,source:fp(s),audit:fp(audit),check_count:checks.length,checks,failed,scope:{accepted_inputs:59,new_modules:1,endpoints:1,original_binders:17,original_premises:14,conclusion_implications:5,total_nodes:60,project_edges:97,standard_edges:5},proof_delta:{groups:4,unchanged_headers:44,unchanged_bodies:42,changed_bodies:2,removed_proof_names:7},native_acceptance:false,compiled:false,performance_improvement_measured:false,hotspot:null,execution:{Lean:0,controller:0,project_helper:0,model:0,original_endpoint:0,ref:0}};
}
