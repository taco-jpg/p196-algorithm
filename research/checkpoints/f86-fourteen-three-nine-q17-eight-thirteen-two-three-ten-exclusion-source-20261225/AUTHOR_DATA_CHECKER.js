function verifyTwoThreeTenPacket(files,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b);
 const read=p=>{if(typeof files[p]!=="string")throw Error("Missing whole DATA text: "+p);return files[p];},json=p=>JSON.parse(read(p));
 const pin=(n,b,r)=>{const p=H.fingerprint(b);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck(n+"."+k,p[k]===r[k]);};
 const recipe=json("AUTHOR_DATA_INPUT_RECIPE.json");
 ck("recipe_unique",new Set(recipe.rows.map(x=>x.path)).size===recipe.rows.length);
 for(const r of recipe.rows)pin("whole_input."+r.path,read(r.path),r);
 const c=json("EXACT_ENDPOINT_CONTRACT.json"),ret=json("TYPE_RETENTION.json"),old=json("parent_source/EXACT_ENDPOINT_CONTRACT.json");
 const source=read(c.source.file),audit=read(c.audit.file),short=c.endpoint.split(".").at(-1);
 pin("source",source,c.source);pin("audit",audit,c.audit);
 const marker="theorem "+short,ss=source.indexOf(marker)+marker.length,se=source.indexOf(" := by",ss),as=audit.indexOf("\nexample")+8,ae=audit.indexOf(" := by",as);
 ck("exact_source_type",source.slice(ss,se)===c.complete_source_type);
 ck("exact_literal_type",audit.slice(as,ae)===c.complete_literal_audit_type);
 ck("exact_parent_source_type",c.retained_prior_source_type===old.complete_source_type);
 ck("exact_parent_literal_type",c.retained_prior_literal_audit_type===old.complete_literal_audit_type);
 ck("exact_original_telescope",c.public_telescope===old.public_telescope);
 ck("original_17_14_five",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5);
 ck("no_additional_premises",same(c.additional_public_premises,[]));
 ck("17_actual_names",same([...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+) :/g)].map(x=>x[1]),["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 ck("telescope_delimiter_qualified",c.public_telescope.endsWith(" :\n")&&c.public_telescope_includes_trailing_colon_newline===true);
 ck("five_exact_arrows",(ret.source.base.slice(c.public_telescope.length).match(/→/g)||[]).length===5);
 for(const [kind,field]of [["source","complete_source_type"],["audit","complete_literal_audit_type"]]){
   const r=ret[kind];ck("retained_inverse_"+kind,r.base+r.prior_conclusion===old[field]);
   ck("current_reconstruction_"+kind,r.base+"\n    ("+r.prior_conclusion+"\n    ) ∧\n"+r.conclusion===c[field]);
   ck("recorded_complete_"+kind,r.complete_type===c[field]);
 }
 ck("single_parent_import",same([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[old.module]));
 ck("source_namespace",source.includes("namespace "+c.module)&&source.endsWith("end "+c.module+"\n"));
 ck("one_public",(source.match(/^theorem /gm)||[]).length===1);
 ck("23_private",(source.match(/^private theorem /gm)||[]).length===23);
 ck("no_proof_holes",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b)/.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(source));
 ck("no_warning_relaxation",!source.includes("linter.unusedVariables false"));
 ck("output_qualification",!/(?<![.A-Za-z0-9_])output\s*\(/.test(source));
 ck("audit_exact_import",audit.startsWith("import "+c.module+"\n"));
 ck("audit_direct_full_call",audit.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 ck("audit_no_reintro",!audit.includes("intro t ht"));
 ck("source_axioms_command",source.includes("#print axioms "+short));
 ck("audit_axioms_command",audit.includes("#print axioms "+c.endpoint));
 const cp=json("EXACT_PRIVATE_COPIES.json");
 ck("eight_exact_copies",cp.count===8&&cp.rows.length===8);
 for(const r of cp.rows){const b=read(r.copy_file),p=read(r.provider_file);pin("copy."+r.name,b,r);pin("copy_provider."+r.name,p,r.provider_identity);ck("copy_provider_span."+r.name,p.slice(r.provider_char_start,r.provider_char_start+b.length)===b);ck("copy_target_span."+r.name,source.slice(r.target_char_start,r.target_char_start+b.length)===b);ck("copy_offsets."+r.name,H.utf8(p.slice(0,r.provider_char_start)).length===r.provider_byte_start&&H.utf8(source.slice(0,r.target_char_start)).length===r.target_byte_start);ck("copy_private."+r.name,b.startsWith("private theorem "+r.name));}
 const nl=json("NEW_LEMMA_BINDINGS.json");ck("15_new_helpers",nl.count===15&&nl.rows.length===15);
 for(const r of nl.rows){const b=read(r.copy_file);pin("new."+r.name,b,r);ck("new_exact_span."+r.name,source.slice(r.char_start,r.char_start+b.length)===b);ck("new_byte_offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);pin("new_header."+r.name,b.slice(0,b.indexOf(" := by")),r.header_identity);ck("new_uncompiled."+r.name,r.compiled===false);}
 const dh=json("DECLARATION_HEADERS.json");ck("24_headers",dh.count===24&&dh.rows.length===24&&dh.private_count===23&&dh.public_count===1);
 for(const r of dh.rows){pin("header."+r.name,r.header,r.header_identity);ck("header_span."+r.name,source.slice(r.char_start,r.char_start+r.header.length)===r.header);ck("header_byte."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);}
 const api=json("CURRENT_API_BINDINGS.json");ck("19_exact_API_headers",api.count===19&&api.headers.length===19);
 for(const r of api.headers){const b=read(r.provider_file);pin("API_provider."+r.name,b,r.provider_identity);pin("API_header."+r.name,r.header,r.header_identity);ck("API_span."+r.name,b.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header);ck("API_byte."+r.name,H.utf8(b.slice(0,r.provider_char_start)).length===r.provider_byte_start);if(r.complete_definition){pin("API_definition."+r.name,r.complete_definition,r.definition_identity);ck("API_definition_present."+r.name,b.includes(r.complete_definition));}}
 ck("classifier_not_reproved",api.accepted_classifier_reproved===false);
 const inc=json("INCOMING_HISTORY_REUSE.json"),ib=read(inc.current_provider_file);
 pin("incoming_carrier",ib,inc.provider_binding);
 ck("incoming_exact_original_fragment",ib.includes(inc.before));
 ck("incoming_one_deletion",inc.operations.length===1&&inc.before.replace(inc.operations[0].before,inc.operations[0].after)===inc.after);
 ck("incoming_fragment_current",source.includes(inc.after)&&source.slice(inc.target_char_start,inc.target_char_start+inc.after.length)===inc.after);
 ck("same_incoming_witness",inc.growing_ancestor_is_same_actual_witness===true&&inc.original_public_premises_unchanged===true);
 const ih=json("ACCEPTED_INCOMING_API.json");pin("accepted_incoming_whole",read(ih.whole_source.file),ih.whole_source);
 ck("accepted_incoming_original_pin",ih.record.source.sha256===ih.whole_source.sha256&&ih.record.source.git_blob===ih.whole_source.git_blob_sha1);
 const core=json("CORE_API_PROVENANCE.json");pin("core_whole",read(core.source.current_file),core.source);ck("core_version",core.source.ref==="v4.19.0"&&core.headers.length===3&&core.no_project_graph_node_added===true);

 const cl=json("EXACT_SOURCE_CLOSURE.json"),prevCl=json("parent_source/EXACT_SOURCE_CLOSURE.json"),pd=json("PENDING_DEPENDENCIES.json");
 pin("accepted_manifest",read(cl.accepted_manifest.file),cl.accepted_manifest);
 const manifest=json(cl.accepted_manifest.file);
 ck("exact_59_records",manifest.imports.length===59&&new Set(manifest.imports.map(x=>x.module)).size===59);
 ck("accepted_graph_unchanged",same(cl.accepted_graph,prevCl.accepted_graph));
 ck("accepted_manifest_original",cl.accepted_manifest.sha256===prevCl.accepted_manifest.sha256&&cl.accepted_manifest.git_blob_sha1===prevCl.accepted_manifest.git_blob_sha1);
 for(const r of manifest.imports){
  ck("accepted_imports."+r.module,same(r.imports,cl.accepted_graph[r.module]));
  ck("accepted_source_pin."+r.module,Number.isInteger(r.source.bytes)&&r.source.bytes>0&&/^[0-9a-f]{64}$/.test(r.source.sha256));
  ck("accepted_object_pin."+r.module,Number.isInteger(r.object.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object.sha256));
 }
 ck("accepted_incoming_record_exact",same(manifest.imports.find(r=>r.module===ih.record.module),ih.record));
 ck("8_pending_records",cl.pending_dependencies===8&&cl.pending_sources.length===8&&pd.dependencies.length===8);
 for(const r of cl.pending_sources){
  pin("pending_source."+r.module,read(r.file),r);
  ck("pending_imports."+r.module,same([...read(r.file).matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),cl.pending_graph[r.module]));
  const d=pd.dependencies.find(x=>x.module===r.module);
  ck("pending_descriptor."+r.module,!!d&&d.source_commit===r.commit&&d.source_file===r.file&&d.native_acceptance===null&&d.new_object===null);
 }
 ck("target_one_edge",same(cl.target_graph,{[c.module]:[old.module]}));
 ck("graph_exact_union",same(cl.graph,{...cl.accepted_graph,...cl.pending_graph,...cl.target_graph}));
 ck("one_module_one_endpoint",cl.new_modules===1&&cl.endpoints===1);
 const nodes=Object.keys(cl.graph),edges=Object.entries(cl.graph).flatMap(([from,ls])=>ls.map(to=>({from,to})));
 ck("graph_68_105_5",nodes.length===68&&edges.filter(x=>x.to!=="Std").length===105&&edges.filter(x=>x.to==="Std").length===5&&cl.total_nodes===68&&cl.project_edges===105&&cl.standard_edges===5);
 for(const e of edges)ck("edge."+e.from+"."+e.to,e.to==="Std"||nodes.includes(e.to));
 const seen=new Set(),active=new Set();let cyclic=false;
 const visit=m=>{if(m==="Std")return;if(active.has(m)){cyclic=true;return;}if(seen.has(m))return;active.add(m);for(const q of cl.graph[m]||[])visit(q);active.delete(m);seen.add(m);};visit(c.module);
 ck("graph_reachable_acyclic",!cyclic&&seen.size===68);
 ck("no_admission_inferred",cl.native_admission_inferred===false&&cl.no_accepted_proof_reexecution===true&&pd.target_native_acceptance===null&&pd.target_new_object===null);
 const nat=json("NATIVE_ADMISSION_RESOLUTION.json"),na=json(nat.latest_admission.file);
 pin("latest_actual_admission",read(nat.latest_admission.file),nat.latest_admission);
 ck("actual_59_admission",na.native_acceptance===true&&na.scope.admitted_source_context_after===59&&na.scope.newly_admitted_modules===1&&na.scope.accepted_inputs_before===58);
 ck("actual_admitted_graph",na.source_closure.nodes===59&&na.source_closure.project_edges===96&&na.source_closure.standard_edges===5);
 ck("admission_no_reexecution",nat.accepted_replays===0&&nat.accepted_source_recompilations===0&&nat.original_endpoint_requests===0&&nat.target_native_acceptance===null);
 const grafts=json("INPUT_GRAFTS.json").grafts,gr=json("GRAFT_BODY_BINDINGS.json"),ge=json("GRAFT_ACTUAL_EVIDENCE.json");
 ck("794_graft_bindings",gr.rows.length===794&&new Set(gr.rows.map(x=>x.path)).size===794);
 ck("graft_coverage_qualified",gr.all_current_new_whole_reads_claimed===false&&ge.prior_suites_reexecuted===false);
 for(const g of grafts){
  const ev=ge[g.prefix],rows=gr.rows.filter(r=>r.path.startsWith(g.prefix+"/")).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));
  ck("graft_commit."+g.prefix,ev.commit.sha===g.commit);
  ck("graft_leaf_count."+g.prefix,rows.length===g.leaves);
  ck("graft_packet."+g.prefix,ev.packet.sha===g.packet&&ev.packet.truncated===false);
  const actual=new Map(ev.packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  ck("graft_actual_count."+g.prefix,actual.size===rows.length);
  for(const r of rows){const a=actual.get(r.path);ck("graft_blob."+g.prefix+"/"+r.path,!!a&&a.sha===r.git_blob_sha1);ck("graft_mode_size."+g.prefix+"/"+r.path,!!a&&a.mode===r.mode&&a.size===r.bytes);}
  ck("graft_rebuilt_tree."+g.prefix,H.buildGitTree(rows,H).sha===g.packet);
 }
 const late=json("LATER_SOURCE_REVIEW_RESOLUTIONS.json");
 ck("three_later_reviews",late.resolutions.length===3&&late.prior_review_suites_reexecuted===false&&late.historical_graft_bytes_unchanged===true&&late.no_native_acceptance_inferred===true);
 for(const r of late.resolutions){
  const rb=r.current_receipt,q=json(rb.report_file),ps=cl.pending_sources.find(s=>s.module===r.module);
  pin("genuine_later_review."+r.module,read(rb.report_file),rb);
  ck("genuine_later_candidate."+r.module,q.candidate.commit===r.source_commit&&q.module===r.module&&q.status==="PASS_UNCOMPILED");
  ck("genuine_later_source."+r.module,q.source.sha256===ps.sha256&&q.source.git_blob_sha1===ps.git_blob_sha1);
  ck("genuine_full_boundary."+r.module,q.original_binders===17&&q.original_premises===14&&q.original_conclusion_implications===5&&same(q.additional_public_premises,[]));
  ck("genuine_not_native."+r.module,r.native_acceptance===null&&r.new_object===null&&rb.current_author_reexecuted_review===false&&rb.whole_body_read_by_current_author===true);
 }
 const owner=json("CURRENT_OWNERSHIP.json"),issuance=json(owner.actual_issuance_file),earlyClaim=json(owner.early_root_report_file);
 ck("exact_root_issuance",same(owner.claim,issuance.claim)&&same(owner.claim,{taskId:"p196-r64-q17-eight-thirteen-two-three-ten-exclusion-source",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798375733430,status:"active",resultEventId:null,updatedAt:1798374833430}));
 ck("early_null_preserved",earlyClaim.complete_service_snapshot===null&&owner.early_null_record_unchanged===true&&issuance.preserves_early_record===owner.early_root_report_file);
 ck("frozen_not_live_authority",owner.historical_issuance===true&&owner.live_renewals_separate===true&&owner.native_authority===false);
 const ep=json("EARLY_PUBLICATION.json");
 ck("early_exact_parent",ep.commit==="6f8e9d7c8f58ff9732ac56c42d7284ceb7cdc47c"&&ep.raw_commit.parents.length===1&&ep.raw_commit.parents[0].sha==="15e05ef738330de227bd0edd49387f3e345528b5");
 ck("early_whole_seven",ep.whole_reads.length===7&&ep.whole_reads.every(x=>x.whole_read===true));
 for(const r of ep.whole_reads)pin("early_unchanged."+r.file,read(r.file),r);
 ck("early_exact_delta",ep.delta.files.length===7&&ep.delta.files.every(x=>x.status==="added"));
 ck("early_source_audit_unchanged",ep.source_changes_after_freeze===0&&ep.audit_changes_after_freeze===0);
 const parent=json("PARENT_SOURCE_STATUS.json");
 for(const [name,r]of [["author",parent.parent_report],["publication",parent.parent_publication_report]]){
  const p=json(r.file);pin("parent_saved_"+name,read(r.file),r);
  ck("parent_saved_pass_"+name,p.check_count===r.check_count&&p.failed.length===0);
 }
 const pas=read("parent_source/"+parent.parent_source.file),paa=read("parent_source/"+parent.parent_audit.file);
 pin("actual_parent_source",pas,parent.parent_source);pin("actual_parent_audit",paa,parent.parent_audit);
 const pm="theorem "+old.endpoint.split(".").at(-1),psi=pas.indexOf(pm)+pm.length,pai=paa.indexOf("\nexample")+8;
 ck("actual_parent_source_type",pas.slice(psi,pas.indexOf(" := by",psi))===old.complete_source_type);
 ck("actual_parent_audit_type",paa.slice(pai,paa.indexOf(" := by",pai))===old.complete_literal_audit_type);
 ck("parent_suites_not_reexecuted",parent.parent_suites_reexecuted===false&&parent.parent_independent_review===null&&parent.parent_native_acceptance===null);
 ck("parent_readback_saved",json(parent.parent_readback_file).candidate.commit===parent.parent_candidate);
 const comp=json("SOURCE_COMPOSITION.json"),nov=json("NOVELTY_AND_SCOPE_CHECK.json"),roles=json("ROLE_AND_EXECUTION_BOUNDARY.json"),st=json("FINAL_STATUS.json");
 ck("public_proof_exact",source.includes(comp.public_proof));
 ck("public_proof_no_omega",comp.public_proof_omega===false&&!/\bomega\b/.test(comp.public_proof));
 ck("no_34_helper_closure",comp.incoming_34_helper_closure_used===false&&nov.actual_predecessor_frame_sources_reconstructed===0);
 for(const n of comp.new_private_helpers)ck("composition_new."+n.name,source.includes(n.body)&&read("new_helpers/"+n.name+".lean.txt")===n.body);
 ck("same_history_extract",comp.public_proof.includes("hPad hW22 hGrowP hPU hU16 hU17 hU18three hU19 hU20cases"));
 ck("same_future_extract",comp.public_proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 ck("local_transfer_tail",source.includes("Nat.le_add_left")&&source.includes("Nat.le_of_add_le_add_right h"));
 ck("original_parent_returned",comp.public_proof.includes("refine ⟨hPrevious, ?_⟩"));
 ck("three_explicit_exclusions",ret.source.conclusion.includes("20 ≠ 2")&&ret.source.conclusion.includes("20 ≠ 3")&&ret.source.conclusion.includes("20 ≠ 10")&&!ret.source.conclusion.includes("20 ≠ 12"));
 ck("lower_bound_exposed",ret.source.conclusion.includes("columnSum d L 20 ≤ columnSum d L 21 + 6"));
 ck("Q12_outside",nov.Q20_12==="Explicitly outside this theorem."&&nov.retained_remaining_cases_realizable===false);
 ck("author_role",roles.source_author==="/root/uniform_gluing"&&roles.current_author_only===true&&roles.independent_source_reviewer===null);
 for(const k of ["Lean_executions","controller_executions","model_executions","original_endpoint_requests","project_helper_executions","ref_updates"])ck("execution_boundary."+k,roles[k]===0);
 ck("current_not_accepted",st.native_acceptance===null&&st.independent_review===null&&st.new_object===null);
 ck("current_status_counts",st.accepted===59&&st.pending===8&&st.target===1&&st.endpoints===1);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",check_count:checks.length,checks,failed,source:c.source,audit:c.audit,scope:{accepted_inputs:59,pending_dependencies:8,new_modules:1,endpoints:1,nodes:68,project_edges:105,standard_edges:5},original_binders:17,original_premises:14,original_conclusion_implications:5,additional_public_premises:[],execution:{pure_current_structural_DATA:true,Lean:false,model:false,native:false,project_helper:false,prior_suites_reexecuted:false},qualification:"Author structural DATA only; no independent proof approval or native acceptance."};
}
