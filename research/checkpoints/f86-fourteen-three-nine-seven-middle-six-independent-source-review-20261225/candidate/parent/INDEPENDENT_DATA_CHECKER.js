function verifyMiddle9Independent(I,H){
 const F=I.files,E=I.evidence,checks=[],J=p=>JSON.parse(F[p]);
 const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const pin=(b,p)=>{if(typeof b!=="string"||!p)return false;const h=H.fingerprint(b);return ["bytes","sha256","git_blob_sha1"].every(k=>h[k]===p[k])&&(!p.mode||p.mode==="100644");};
 const c=J("EXACT_ENDPOINT_CONTRACT.json"),s=F[c.source.file],a=F[c.audit.file],cl=J("EXACT_SOURCE_CLOSURE.json"),comp=J("SOURCE_COMPOSITION.json");
 const rows=E.current_rows,rm=new Map(rows.map(r=>[r.path,r])),raw=E.raw_packet.tree.filter(r=>r.type==="blob"),rawMap=new Map(raw.map(r=>[r.path,r]));
 ck("candidate_exact_commit",E.raw_commit.sha==="db6e4467fc313230eab2f78f0a9ac14e44dce26e");
 ck("candidate_exact_whole_tree",E.raw_commit.tree.sha==="8e050fd24bf08d4281286cab8c6c5aadc0e4f334");
 ck("candidate_actual_parent",eq(E.raw_commit.parents.map(x=>x.sha),["59c935340d2bab8cbd351e4549355bc9954cf0f5"]));
 ck("candidate_recursive_tree_complete",E.raw_packet.sha==="683328b86629fa7030a9906b7f51cc8397f4dbbb"&&E.raw_packet.truncated===false&&raw.length===376);
 ck("candidate_rows_unique",rows.length===376&&rm.size===376);
 for(const r of rows){const q=rawMap.get(r.path);ck("actual_git_row:"+r.path,!!q&&q.sha===r.git_blob_sha1&&q.mode===r.mode&&q.size===r.bytes);}
 ck("whole_packet_tree_reconstruction",H.buildGitTree(rows,H).sha===E.raw_packet.sha);
 for(const b of E.whole_bindings){ck("whole_text:"+b.file,pin(F[b.file],b));if(!b.file.startsWith("root_evidence/"))ck("whole_text_actual_leaf:"+b.file,eq({bytes:b.bytes,sha256:b.sha256,git_blob_sha1:b.git_blob_sha1,mode:b.mode},{bytes:rm.get(b.file)?.bytes,sha256:rm.get(b.file)?.sha256,git_blob_sha1:rm.get(b.file)?.git_blob_sha1,mode:rm.get(b.file)?.mode}));}
 for(const g of [{prefix:"prior_fourteen_source",tree:E.prior_source_tree,count:312,sha:"be547d6a98c255b92564d924c2b4cafda4e59777"},{prefix:"prior_fourteen_review",tree:E.prior_review_tree,count:18,sha:"47391380fcfe07c3dc6fee96f5e34b3811d2e784"}]){
  const rr=g.tree.tree.filter(x=>x.type==="blob");ck("graft_tree:"+g.prefix,g.tree.sha===g.sha&&g.tree.truncated===false&&rr.length===g.count);
  for(const r of rr){const q=rawMap.get(g.prefix+"/"+r.path);ck("exact_graft:"+g.prefix+"/"+r.path,!!q&&q.sha===r.sha&&q.mode===r.mode&&q.size===r.size);}
 }
 ck("genuine_fourteen_review_parent",E.prior_review_raw.sha==="b400f0074812602f0a8f442375197496b4e49e7f"&&eq(E.prior_review_raw.parents.map(x=>x.sha),["31fe343186785a6c3eea9e1e48a870f563d1a8d5"]));
 for(const b of E.whole_bindings.filter(x=>x.file.startsWith("root_evidence/"))){const q=E.root_evidence_directory.find(x=>x.path===b.source_path);ck("root_evidence_actual_leaf:"+b.file,!!q&&q.sha===b.git_blob_sha1&&q.size===b.bytes);}
 for(const r of E.sidecar_bindings)ck("candidate_sidecar_whole:"+r.file,pin(I.sidecar_files[r.file],r));
 ck("candidate_sidecar_parent",eq(E.sidecar_raw.parents.map(x=>x.sha),["db6e4467fc313230eab2f78f0a9ac14e44dce26e"]));
 const rb=JSON.parse(I.sidecar_files["SOURCE_READBACK.json"]);
 ck("candidate_sidecar_status",rb.status==="PASS_COMPLETE_SOURCE_PACKET_READBACK_UNCOMPILED");
 const ar=J("AUTHOR_DATA_INPUT_RECIPE.json"),author=J("AUTHOR_DATA_CHECKS.json"),rr=J("root_evidence/MIDDLE_NINE_ROOT_AUTHOR_REPRODUCTION.json");
 ck("author_recipe_current",ar.paths.length===85&&new Set(ar.paths).size===85&&ar.entrypoint==="verifyTwentiethMiddlePacket(files,H)");
 ck("author_recipe_whole_input_bytes",ar.paths.reduce((n,p)=>n+H.fingerprint(F[p]).bytes,0)===3695661);
 ck("author_results_exact_saved_root_bytes",F["AUTHOR_DATA_CHECKS.json"]===F["root_evidence/MIDDLE_NINE_REPRODUCED_AUTHOR_DATA.json"]);
 ck("author_results_all_pass",author.check_count===2917&&Array.isArray(author.failed)&&author.failed.length===0&&author.checks.length===2917&&author.checks.every(x=>x.pass===true));
 ck("root_reproduction_binding",rr.candidate===E.raw_commit.sha&&rr.check_count===2917&&rr.input_count===85&&rr.input_bytes===3695661&&rr.exact_parsed_report===true&&rr.exact_serialized_report===true&&rr.checker===H.fingerprint(F["AUTHOR_DATA_CHECKER.js"]).git_blob_sha1);
 ck("author_suite_not_reexecuted",E.author_suite_rerun===false);
 ck("source_exact_identity",pin(s,c.source)&&c.source.bytes===104128&&c.source.sha256==="27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57");
 ck("audit_exact_identity",pin(a,c.audit)&&c.audit.bytes===17716&&c.audit.sha256==="6f125b4523b6457808e21db8f24a49143b29d14d08dcd0f40c4fc2ea39c9f103");
 const extract=(body,name,example=false)=>{const start=example?body.search(/^example\b/m)+7:body.indexOf("theorem "+name)+("theorem "+name).length;const end=body.indexOf(" := by",start);return body.slice(start,end).trimEnd();};
 ck("complete_source_type_exact",extract(s,c.endpoint_short)===c.complete_source_type);
 ck("complete_literal_audit_type_exact",extract(a,null,true)===c.complete_literal_audit_type);
 ck("leading_LF_preserved",c.complete_source_type.startsWith("\n")&&c.complete_literal_audit_type.startsWith("\n")&&c.public_telescope.startsWith("\n"));
 const binderNames=[];let depth=0,start=-1;for(let i=0;i<c.public_telescope.length;i++){const z=c.public_telescope[i];if(z==="("){if(depth===0)start=i;depth++;}else if(z===")"){depth--;if(depth===0)binderNames.push(c.public_telescope.slice(start+1,i).split(":")[0].trim());}}
 ck("original_public_binders_exact",eq(binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 ck("original_counts_no_new_premise",c.original_binders===17&&c.original_premises===14&&c.conclusion_implications===5&&c.additional_public_premises===0);
 const lead=c.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n    ";
 const pr=J("prior_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"),pfile=cl.pending[3].source.file,paudit=cl.pending[3].audit.file;
 ck("prior_complete_source_type_actual",extract(F[pfile],cl.pending[3].endpoint.split(".").pop())===c.prior_complete_source_type&&pr.complete_source_type===c.prior_complete_source_type);
 ck("prior_complete_literal_type_actual",extract(F[paudit],null,true)===c.prior_complete_literal_audit_type&&pr.complete_literal_audit_type===c.prior_complete_literal_audit_type);
 ck("entire_prior_source_conclusion_preserved",c.prior_complete_source_type.startsWith(lead)&&c.complete_source_type===lead+"(\n    "+c.prior_complete_source_type.slice(lead.length)+"\n    ) ∧\n    "+c.new_appendix);
 ck("entire_prior_literal_conclusion_preserved",c.prior_complete_literal_audit_type.startsWith(lead)&&c.complete_literal_audit_type===lead+"(\n    "+c.prior_complete_literal_audit_type.slice(lead.length)+"\n    ) ∧\n    "+c.new_literal_appendix);
 const auditProof=a.slice(a.indexOf(" := by",a.search(/^example\b/m))+7).split("\n\n#print")[0].trim();
 ck("audit_exact_full_endpoint_application",auditProof==="exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree");
 ck("full_source_and_audit_axiom_prints",(s.match(/^#print axioms /gm)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1&&s.includes("namespace "+c.module)&&s.includes("#print axioms "+c.endpoint_short)&&a.includes("#print axioms "+c.endpoint));
 ck("no_new_gap_or_unsafe_commands",!/\b(?:sorry|admit|native_decide)\b|^axiom\b|^unsafe\b|^#eval\b/m.test(s)&&!/\b(?:sorry|admit)\b/.test(a));
 ck("source_options_preserved",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));
 const headers=J("DECLARATION_HEADERS.json"),starts=[...s.matchAll(/^(private )?(theorem|def) ([^\s(:]+)/gm)];
 ck("declaration_partition",starts.length===49&&headers.count===49&&comp.total_declarations===49&&comp.new_private_lemmas===13&&comp.exact_private_copies===34);
 for(let i=0;i<headers.headers.length;i++){const h=headers.headers[i],z=starts[i],end=(()=>{let j=s.indexOf(":=",z.index);while(/^\s+let\s+[A-Za-z_][A-Za-z0-9_]*\s*$/.test(s.slice(s.lastIndexOf("\n",j)+1,j)))j=s.indexOf(":=",j+2);return j;})(),actual=s.slice(z.index,end);ck("declaration_header:"+h.name,z[3]===h.name&&actual===h.header&&z.index===h.char_start&&end===h.char_end&&H.utf8(s.slice(0,z.index)).length===h.byte_start&&H.utf8(s.slice(0,end)).length===h.byte_end&&pin(actual,h));}
 const cp=J("EXACT_PRIVATE_COPIES.json"),nl=J("NEW_LEMMA_BINDINGS.json");
 ck("exact_copy_count",cp.count===34&&cp.copies.length===34);
 for(const q of cp.copies){const cur=s.slice(q.current.char_start,q.current.char_end),old=F[q.supplier_file].slice(q.supplier.char_start,q.supplier.char_end);ck("whole_private_copy:"+q.name,cur===old&&pin(cur,q)&&H.utf8(s.slice(0,q.current.char_start)).length===q.current.byte_start&&H.utf8(s.slice(0,q.current.char_end)).length===q.current.byte_end&&q.supplier_commit==="31fe343186785a6c3eea9e1e48a870f563d1a8d5"&&q.supplier_genuine_source_review==="b400f0074812602f0a8f442375197496b4e49e7f");}
 ck("new_private_count",nl.count===13&&nl.lemmas.length===13);
 for(const q of nl.lemmas){ck("whole_new_proof:"+q.name,s.slice(q.current.char_start,q.current.char_end)===q.body&&pin(q.body,q)&&H.utf8(s.slice(0,q.current.char_start)).length===q.current.byte_start&&H.utf8(s.slice(0,q.current.char_end)).length===q.current.byte_end);ck("complete_new_proof_read:"+q.name,E.mathematical_review.lemmas.some(x=>x.name===q.name&&x.complete_body_read===true&&x.source_sha256===q.sha256));}
 const ad=comp.grand_prefix_adaptation,one=nl.lemmas.find(x=>x.name===ad.current_name).body;
 ck("grand_transfer_prefix_actual",one.includes(ad.current_header)&&one.includes(ad.exact_prefix)&&s.includes(ad.current_tail)&&one.includes(ad.current_tail.trimEnd())&&F[pfile].includes(ad.original_header)&&F[pfile].includes(ad.exact_prefix)&&F[pfile].includes(ad.replaced_tail));
 ck("grand_transfer_positive_c_domain_explicit",ad.current_header.includes("(hP20 : P 20 = 1)")&&ad.original_header.includes("(hP20 : P 20 = 4)")&&ad.current_tail.includes("middle_predecessor_scalar")&&ad.current_tail.includes("DecimalDigits.output"));
 const seed=comp.public_same_witness_seed;let transformed=seed.shared_frame_before_context_changes;
 for(const op of seed.context_operations){ck("public_seed_unique:"+op.label,transformed.split(op.before).length===2);transformed=transformed.replace(op.before,op.after);}
 ck("public_same_witness_seed_forward",F[seed.prior_file].includes(seed.shared_frame_before_context_changes.split("\n").map(x=>x?"  "+x:x).join("\n"))&&s.includes(transformed));
 ck("public_row_frame_exact",s.includes(seed.shared_row_frame)&&F[seed.prior_file].includes(seed.shared_row_frame.split("\n").map(x=>x?"  "+x:x).join("\n")));
 ck("public_retains_old_conclusion_first",s.includes("refine ⟨hOld, ?_⟩"));
 const st=J("NINE_ROW_STRENGTHENING.json");
 for(const part of ["source","audit"]){const oldFile="history/ten_rows/"+c[part].file,old=F[oldFile],now=part==="source"?s:a,ops=st[part+"_operations"];let t=old;
  for(const op of ops){ck("strengthening_forward_span:"+part+":"+op.label,t.slice(op.char_start,op.char_start+op.before.length)===op.before&&H.utf8(t.slice(0,op.char_start)).length===op.byte_start);t=t.slice(0,op.char_start)+op.after+t.slice(op.char_start+op.before.length);}
  ck("strengthening_whole_forward:"+part,t===now);let z=now;
  for(const op of [...ops].reverse()){ck("strengthening_inverse_span:"+part+":"+op.label,z.slice(op.char_start,op.char_start+op.after.length)===op.after);z=z.slice(0,op.char_start)+op.before+z.slice(op.char_start+op.after.length);}
  ck("strengthening_whole_inverse:"+part,z===old&&pin(old,st[part+"_before"])&&pin(now,st[part+"_after"]));
 }
 ck("exact_strengthening_scope",st.source_operations.length===5&&st.audit_operations.length===1&&st.public_telescope_unchanged===true&&st.prior_entire_fourteen_conclusion_unchanged===true);
 const expectedRows=[[11,16,11,0,1,0],[11,16,12,0,1,1],[11,16,13,1,0,0],[12,16,9,0,1,0],[12,16,18,0,0,1],[12,17,1,1,0,0],[12,17,2,1,0,1],[13,17,6,0,0,1],[13,17,10,1,0,1]];
 const def="def TwentiethMiddleRows (u20 q19 q20 cu ct cr : Nat) : Prop :=\n  "+expectedRows.map(r=>"(u20 = "+r[0]+" ∧ q19 = "+r[1]+" ∧ q20 = "+r[2]+" ∧ cu = "+r[3]+" ∧ ct = "+r[4]+" ∧ cr = "+r[5]+")").join(" ∨\n  ")+"\n";
 ck("exact_nine_correlated_rows",eq(c.rows,expectedRows)&&s.includes(def)&&comp.row_definition===def);
 const expr=["(columnSum d L 20)","(Q (columnSum d L) L 19)","(Q (columnSum d L) L 20)","(carry (columnSum d L) (L - 21))","(carry (T (columnSum d L) L) (L - 21))","(carry (R (columnSum d L) L) (L - 21))"];
 const literal=expectedRows.map(r=>"("+r.map((n,i)=>expr[i]+" = "+n).join(" ∧ ")+")").join(" ∨\n        ");
 ck("exact_nine_literal_audit_rows",c.new_literal_appendix.includes("("+literal+") ∧"));
 ck("unconditional_zero_cut_obstruction",nl.lemmas.find(x=>x.name==="middle_row_support").body.includes("(hNotZero : ¬ (a = 0 ∧ b = 0 ∧ c = 0))")&&s.includes("have hNotZero : ¬ (carry (columnSum d L) (L - 21) = 0 ∧")&&!s.includes("intro _h11 hZero"));
 ck("P21_zero_survivor_not_deleted",s.includes("The P20=3, P21=0 edge is retained.")&&expectedRows.some(r=>r[0]===13&&r[2]===6));
 const api=J("CURRENT_API_BINDINGS.json");ck("imported_API_count",api.count===20&&api.headers.length===20);
 for(const q of api.headers){const body=F[q.current_provider_file];ck("API_full_header:"+q.name,pin(body,q.current_provider_identity)&&body.slice(q.current_provider_char_start,q.current_provider_char_start+q.header.length)===q.header&&pin(q.header,q.header_identity)&&H.utf8(body.slice(0,q.current_provider_char_start)).length===q.current_provider_byte_start);}
 const imports=b=>[...b.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const old58=J(cl.prior_exact_58_imports_file),admitted=J(cl.accepted59_graph_file),admission=J(cl.accepted59_resolution_file);
 ck("accepted58_original_manifest",old58.imports.length===58&&new Set(old58.imports.map(r=>r.module)).size===58);
 const graph=Object.fromEntries(old58.imports.map(r=>[r.module,r.imports]));
 const e18=cl.added_accepted_dependency;graph[e18.module]=imports(F[e18.source.file]);
 ck("eighteenth_genuine_admission_exact",pin(F[cl.accepted59_resolution_file],e18.native_acceptance)&&e18.native_acceptance.commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad"&&admission.native_acceptance===true&&admission.source.sha256===e18.source.sha256&&admission.new_object.sha256===e18.object.sha256&&admission.additional_public_premises===0);
 ck("accepted59_current_graph_exact",eq(graph,admitted.graph)&&admitted.nodes===59&&admitted.project_edges===96&&admitted.standard_edges===5&&admitted.reachable_nodes===59&&admitted.unreachable.length===0);
 ck("accepted59_list_exact",eq(Object.keys(graph).sort(),[...cl.accepted_modules].sort()));
 for(const q of cl.pending){const r=J(q.source_review_file);graph[q.module]=imports(F[q.source.file]);
  ck("pending_source_and_audit:"+q.module,pin(F[q.source.file],q.source)&&pin(F[q.audit.file],q.audit)&&r.source.sha256===q.source.sha256&&r.audit.sha256===q.audit.sha256);
  ck("pending_genuine_source_only:"+q.module,r.status==="PASS_UNCOMPILED"&&r.candidate.commit===q.source_commit&&r.module===q.module&&r.endpoint===q.endpoint&&r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5&&r.native_acceptance===null&&q.object===null&&q.native_acceptance===null);
  ck("pending_full_types_actual:"+q.module,r.complete_source_type===extract(F[q.source.file],q.endpoint.split(".").pop())&&r.complete_literal_audit_type===extract(F[q.audit.file],null,true));
 }
 graph[c.module]=imports(s);
 ck("current_full_graph_exact",eq(Object.fromEntries(cl.graph),graph)&&cl.total_nodes===64&&cl.pending_dependencies===4&&cl.accepted_inputs===59&&cl.new_modules===1&&cl.endpoints===1);
 let pe=0,se=0,external=[];for(const [n,ds]of Object.entries(graph))for(const d of ds){if(graph[d])pe++;else{se++;external.push([n,d]);}}
 ck("current_exact_edge_counts",pe===101&&se===5&&eq(external.sort((a,b)=>H.canon(a).localeCompare(H.canon(b))),[...cl.standard_import_edges].sort((a,b)=>H.canon(a).localeCompare(H.canon(b)))));
 const seen=new Set(),visiting=new Set();let cyclic=false;function visit(n){if(!graph[n]||seen.has(n))return;if(visiting.has(n)){cyclic=true;return;}visiting.add(n);graph[n].forEach(visit);visiting.delete(n);seen.add(n);}visit(c.module);
 ck("entire_current_cone_reachable",seen.size===64&&!cyclic);
 const pos=new Map(cl.topological_order.map((x,i)=>[x,i]));ck("current_topological_order",pos.size===64&&Object.entries(graph).every(([m,ds])=>ds.every(d=>!graph[d]||pos.get(d)<pos.get(m))));
 const status=J("FINAL_STATUS.json"),scope=J("SOURCE_SCOPE.json");
 ck("current_status_source_only",status.status==="COMPLETE_SOURCE_PACKET_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"&&scope.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===null&&status.new_object===null&&cl.native_acceptance===null);
 ck("historical_metadata_not_relabelled",status.superseded_early_status_files.includes("ROOT_SCOPE.json")&&status.superseded_early_status_files.includes("AUTHOR_EARLY_CHECKS.json"));
 ck("later_case_repair_not_silently_substituted",cl.pending[0].source_commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&scope.pending_dependencies===4);
 ck("root_strengthening_request_disclosed",J("root_evidence/MIDDLE_NINE_INITIAL_MATHEMATICAL_REVIEW.json").requested_strengthening.remove_row.join(",")==="12,16,17,0,0,0"&&E.mathematical_review.roles.root_requested_strengthening===true&&E.mathematical_review.roles.current_source_author==="Uniform"&&E.mathematical_review.roles.current_reviewer==="Cap");
 ck("root_inverse_selector_history_preserved",J("root_evidence/MIDDLE_NINE_ROOT_STRENGTHENING_HISTORY.json").initial_failed_predicates.some(x=>x.name==="whole_inverse_source"&&x.pass===false));
 ck("current_review_is_independent_source_only",E.mathematical_review.current_source_edits_by_reviewer===0&&E.mathematical_review.complete_public_proof_read===true&&E.mathematical_review.complete_literal_audit_read===true&&E.mathematical_review.math_gap_found===false);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_MIDDLE9_SOURCE_DATA":"FAIL_INDEPENDENT_MIDDLE9_SOURCE_DATA",candidate:E.raw_commit.sha,check_count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,scope:{accepted_inputs:59,pending_dependencies:4,new_modules:1,endpoints:1,nodes:64,project_edges:101,standard_edges:5,original_binders:17,original_premises:14,original_conclusion_implications:5},execution:{pure_JavaScript_DATA:true,author_suite_reexecuted:false,source_execution:false,Lean:false,native:false,controller:false,helper:false,original_request:false,ref:false},qualification:"Static source and exact-body review only. Mathematical proof reading is separately bound; no native success, realizability, or global leaf closure is claimed."};
}
