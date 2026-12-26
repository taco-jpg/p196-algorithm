/* Pure DATA verifier. Call verifyQFiveSixPacket({files,early_files,claim}, fingerprint, utf8). No project execution. */
function verifyQFiveSixPacket(input,hash,utf8){
 const f=input.files,checks=[];
 const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const get=p=>{if(typeof f[p]!=="string")throw Error("Missing DATA body "+p);return f[p];};
 const obj=p=>JSON.parse(get(p));
 const sourcePath="draft/OuterElevenTenEightEighteenQFiveSixSupport.lean.txt";
 const s=get(sourcePath),a=get("draft/FullTypeAudit.lean.txt"),pub=obj("PUBLIC_TYPES.json"),status=obj("FINAL_STATUS.json");
 const module=pub.module,endpoint=pub.endpoint.split(".").at(-1);
 const tenthPath="reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.lean";
 const eighteenPath="reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.lean";
 const tenth=get(tenthPath),eighteen=get(eighteenPath);
 const scan=t=>[...t.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 const tupleRows=t=>[...t.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(m=>m.slice(1).map(Number));
 const typeOf=(t,name)=>{const start=t.indexOf("theorem "+name);if(start<0)throw Error("theorem");return t.slice(start+("theorem "+name).length,t.indexOf(" := by",start));};
 const auditType=t=>t.slice(t.indexOf("\nexample")+"\nexample".length,t.indexOf(" := by",t.indexOf("\nexample")));
 check("source.full_fingerprint",same(hash(s),pub.source));
 check("audit.full_fingerprint",same(hash(a),pub.audit));
 check("source.complete_type",typeOf(s,endpoint)===pub.complete_source_type);
 check("audit.complete_literal_type",auditType(a)===pub.complete_literal_audit_type);
 check("source.only_accepted_tenth_import",same(scan(s),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport"]));
 check("audit.only_new_module_import",same(scan(a),[module]));
 check("source.single_public_theorem",([...s.matchAll(/^theorem /gm)]).length===1);
 check("source.endpoint_exact",s.includes("theorem "+endpoint+"\n"));
 check("source.axiom_print_exact",s.includes("#print axioms "+endpoint+"\n"));
 check("audit.exact_endpoint_call",a.includes("exact "+module+"."+endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 const forbidden=[["sorry",/\bsorry\b/],["admit",/\badmit\b/],["axiom_declaration",/^\s*axiom /m],["native_decide",/\bnative_decide\b/],["classical",/^\s*classical\b/m],["unsafe",/^\s*unsafe\b/m]];
 for(const [n,re] of forbidden)check("proof.forbidden."+n,!re.test(s)&&!re.test(a));
 const binders=[...pub.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(m=>m[1]);
 check("telescope.exact17",same(binders,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 check("telescope.exact14_proof_premises",binders.filter(x=>!["t","d","L"].includes(x)).length===14);
 const ot=typeOf(tenth,"actual196_0001000_ten_eight_eighteen_tenth_support");
 check("telescope.same_accepted_tenth",ot.startsWith(pub.public_telescope+" :\n"));
 check("telescope.same_source",pub.complete_source_type.startsWith(pub.public_telescope+" :\n"));
 check("telescope.same_literal_audit",pub.complete_literal_audit_type.startsWith(pub.public_telescope+" :\n"));
 const branch="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
 for(const [n,t] of [["accepted",ot],["source",pub.complete_source_type],["audit",pub.complete_literal_audit_type]])check("branch.exact_five."+n,t.includes(branch));
 for(const [p,t] of Object.entries(input.early_files))check("early_immutable."+p,get(p)===t);
 const sp=obj("INPUT_SPEC45.json"),old=obj("reference/three_row/INPUT_SPEC45.json"),ib=obj("INPUT_BINDINGS.json"),g=obj("EXACT_SOURCE_CLOSURE.json");
 check("inputs.count45",sp.imports.length===45&&sp.accepted_inputs===45);
 check("inputs.pending0",sp.pending_inputs===0);
 check("inputs.new1",sp.new_modules===1&&sp.new_endpoints===1);
 check("inputs.target_exact",sp.new_target.module===module&&sp.new_target.endpoint===pub.endpoint);
 for(const k of ["imports","providers","original_authority","supplemental_accepted_tenth","original44","standard_imports"])check("inputs.original_field_exact."+k,same(sp[k],old[k]));
 const original44=obj("authority/ORIGINAL_ACCEPTED_INPUTS44.json");
 check("inputs.original44_count",original44.imports.length===44);
 for(let i=0;i<45;i++){
  const r=sp.imports[i],b=old.imports[i];check("accepted."+i+".entire_original_row",same(r,b));
  check("accepted."+i+".source_provider",same(r.source,b.source));check("accepted."+i+".object_provider",same(r.object,b.object));
  const sr=ib.source_rows.find(x=>x.module===r.module),or=ib.object_rows.find(x=>x.module===r.module),h=hash(get(sr.file));
  check("accepted."+i+".source_bytes",h.bytes===sr.bytes&&h.bytes===r.source.bytes);
  check("accepted."+i+".source_sha",h.sha256===sr.sha256&&h.sha256===r.source.sha256);
  check("accepted."+i+".source_git",h.git_blob_sha1===sr.git_blob_sha1);
  check("accepted."+i+".source_copy_mode",sr.mode==="100644");
  check("accepted."+i+".object_authority",same(or.object,r.object));
  check("accepted."+i+".parsed_imports",same(scan(get(sr.file)),r.imports));
  check("accepted."+i+".graph_imports",same(g.graph[r.module],r.imports));
  check("accepted."+i+".graph_source_binding",g.source_bindings[r.module].sha256===h.sha256&&g.source_bindings[r.module].bytes===h.bytes);
  check("accepted."+i+".retained_original_acceptance",same(r.original_acceptance,b.original_acceptance));
 }
 check("graph.node46",Object.keys(g.graph).length===46&&g.nodes===46);
 check("graph.project82",g.edges.filter(x=>x.kind==="project").length===82&&g.project_edges===82);
 check("graph.standard5",g.edges.filter(x=>x.kind==="standard").length===5&&g.standard_edges===5);
 check("graph.target_import",same(g.graph[module],scan(s)));
 check("graph.target_hash",g.new_target.sha256===hash(s).sha256&&g.new_target.bytes===hash(s).bytes);
 const expectedEdges=Object.entries(g.graph).flatMap(([from,imports])=>imports.map(to=>({from,to,kind:to==="Std"?"standard":"project"})));
 check("graph.complete_edges",same(expectedEdges.map(x=>JSON.stringify(x)).sort(),g.edges.map(x=>JSON.stringify(x)).sort()));
 const reachable=new Set(),visiting=new Set();let cycle=false;
 function visit(m){if(m==="Std")return;if(visiting.has(m)){cycle=true;return;}if(reachable.has(m))return;visiting.add(m);for(const n of g.graph[m]||[])visit(n);visiting.delete(m);reachable.add(m);}
 visit(module);check("graph.no_cycle",!cycle);check("graph.all46_reachable",reachable.size===46);
 check("graph.reachable_map",same([...reachable].sort(),[...g.reachable_nodes].sort()));
 check("graph.no_pending_ThreeRow",!Object.keys(g.graph).some(x=>x.includes("QTenFiveTwelfth")));
 const root=obj("authority/TENTH_ROOT_ACCEPTANCE.json");
 check("authority.tenth_status",root.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
 check("authority.tenth_source",root.source.sha256===hash(tenth).sha256);
 check("authority.tenth_audit",root.audit.sha256===hash(get("reference/accepted_tenth/FullTypeAudit.lean.txt")).sha256);
 check("authority.tenth_object_exact",sp.supplemental_accepted_tenth.object.sha256==="ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e");
 check("authority.tenth_object_git",sp.supplemental_accepted_tenth.object.git_blob==="898ec78c7ea88aa3a354d0004eb296a8a08e380d");
 check("authority.trace_null",sp.supplemental_accepted_tenth.trace===null);
 check("authority.key_null",sp.supplemental_accepted_tenth.canonical_replay_key===null);
 const comparison=obj("EXACT_SUPPORT_COMPARISON.json"),oldRows=tupleRows(comparison.accepted_33_definition),newRows=tupleRows(comparison.current_31_definition);
 check("support.accepted_definition_exact",tenth.includes(comparison.accepted_33_definition));
 check("support.new_definition_exact",s.includes(comparison.current_31_definition));
 check("support.old33",oldRows.length===33&&same(oldRows,comparison.accepted_rows));
 check("support.current31",newRows.length===31&&same(newRows,comparison.current_rows));
 check("support.exact_prefix31",same(oldRows.slice(0,31),newRows));
 check("support.two_exclusions_only",same(oldRows.slice(31),[[9,9,5,0],[9,9,6,0]]));
 check("support.literal_old33_plus31",same(tupleRows(pub.complete_literal_audit_type),oldRows.concat(newRows)));
 check("support.old_public_predicate_retained",pub.complete_source_type.includes("OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport"));
 check("support.new_public_predicate",pub.complete_source_type.includes("ThirtyOneSupport"));
 check("support.qnine_not9_explicit",pub.complete_source_type.includes("Q (columnSum d L) L 9 ≠ 9"));
 check("support.qnine_five_six_explicit",pub.complete_source_type.includes("(Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6)"));
 check("support.incoming_bound_explicit",pub.complete_source_type.includes("(columnSum d L 10 = 9 → columnSum d L 11 ≤ 9)"));
 for(let i=0;i<31;i++)check("support.row"+i+".preserved_tuple",same(newRows[i],oldRows[i]));
 const comp=obj("SOURCE_COMPOSITION.json");
 check("copy.six_private_theorems",comp.copies.filter(x=>x.kind==="private_theorem_exact_text_copy").length===6);
 check("copy.one_private_definition",comp.copies.filter(x=>x.kind==="private_definition_exact_text_copy").length===1);
 for(const c of comp.copies){const p=get(c.provider_file);check("copy."+c.name+".provider_body",p.includes(c.body));check("copy."+c.name+".new_body",s.includes(c.body));check("copy."+c.name+".hash",hash(c.body).sha256===c.sha256);check("copy."+c.name+".provider_offset",utf8(p.slice(0,p.indexOf(c.body))).length===c.provider_utf8);check("copy."+c.name+".target_offset",utf8(s.slice(0,s.indexOf(c.body))).length===c.target_utf8);}
 const apis=obj("API_BINDINGS.json").apis;
 check("api.count16",apis.length===16);
 for(const b of apis){const p=get(b.provider_source.file);check("api."+b.called_as+".body",p.slice(b.start_utf16,b.start_utf16+b.header.length)===b.header);check("api."+b.called_as+".offset",utf8(p.slice(0,b.start_utf16)).length===b.start_utf8);check("api."+b.called_as+".header_sha",hash(b.header).sha256===b.header_sha256);check("api."+b.called_as+".provider_sha",hash(p).sha256===b.provider_source.sha256);check("api."+b.called_as+".name",new RegExp("(?:theorem|def) "+b.declaration_name+"(?:\\s|\\{)").test(b.header));}
 const types=obj("PROOF_TYPES.json");
 check("headers.exact21",types.declarations.length===21);check("headers.theorems18",types.theorems===18);check("headers.definitions3",types.definitions===3);
 for(const h of types.declarations){check("header."+h.name+".body",s.includes(h.header));check("header."+h.name+".offset",utf8(s.slice(0,s.indexOf(h.header))).length===h.start_utf8);check("header."+h.name+".sha",hash(h.header).sha256===h.sha256);}
 const anchors=[
 ["same_one_earlier_call","have hEarlier :=\n    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen"],
 ["same_witness_destructure","_a, p, V, W, _ha, hp, hV, hWV, _hLW, _hGrowA, hGrowP, _hAP, hPU,"],
 ["canonical_same_p","NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp"],
 ["width_from_history","have hW : 16 ≤ W := width_sixteen V W hV hWV"],
 ["bound_same_p","incoming_eleven_at_most_nine (columnSum p W) (columnSum d L) W"],
 ["actual_growing_11","grow_step P W 10 hi11 hP hGrowP"],
 ["actual_P_cut11","(row_bit P W hP (W - 11) (Nat.sub_le W 11)) hHigh10"],
 ["actual_U_cut12","high_step U L 11 hi11 hU"],
 ["actual_T_cut12","high_step (T U L) L 11 hi11 hT"],
 ["actual_T11_zero","have hT11 : T U L 11 = 0"],
 ["actual_T9_seventeen","have hT9 : T U L 9 = 17"],
 ["actual_T10_zero","have hT10 : T U L 10 = 0"],
 ["actual_R10_one","have hR10 : R U L 10 = 1"],
 ["actual_R_next_equation","ng_step (R U L) L 10 hi10 hR hcR"],
 ["accepted_tenth_contradiction","have hAllowed := (hOld.2 hUten hQnine).1"],
 ["no_new_list_decider","rcases List.mem_append.mp hm with hkeep | hbad"],
 ["structural_cons","List.mem_cons.mp hbad"],
 ["structural_singleton","List.mem_singleton.mp hlast"]
 ];
 for(const [n,t] of anchors)check("proof_text."+n,s.includes(t));
 check("proof_text.single_P_existential",(s.match(/:= hEarlier/g)||[]).length===1);
 check("proof_text.no_free_row_existential",!s.includes("∃")&&!s.includes("Classical.choose"));
 check("proof_text.no_pending_call",!s.includes("QTenFiveTwelfthSupport"));
 check("proof_text.derived_original_width",eighteen.includes("15 ≤ V ∧ W = V + 1 ∧ L = W + 1"));
 check("proof_text.accepted_same_P10",eighteen.includes("columnSum d L 10 = columnSum p W 10 % 10"));
 for(const r of obj("REUSE_BINDINGS.json").retained_bodies){const h=hash(get(r.path));check("reuse."+r.path+".bytes",h.bytes===r.origin.bytes);check("reuse."+r.path+".sha",h.sha256===r.origin.sha256);check("reuse."+r.path+".git",h.git_blob_sha1===r.origin.git_blob_sha1);}
 check("status.source_only",status.status==="SOURCE_ONLY_UNCOMPILED");
 check("status.review_pending",status.independent_source_review==="PENDING");
 for(const k of ["native_processes","finite_model_runs","old_proof_reruns","provider_requests","ref_changes"])check("status.zero."+k,status[k]===0);
 const claim=obj("ACTUAL_TASK_CLAIM.json").task;
 check("claim.exact_snapshot",same(claim,input.claim));
 check("claim.root_owner",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1);
 check("claim.exact_task",claim.taskId==="p196-r64-eight18-qnine-nine-symbolic-exclusion");
 check("claim.not_new_live_check",obj("ACTUAL_TASK_CLAIM.json").authority.includes("not a fresh live lease check"));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_DATA_ONLY",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,qualification:"Static full-body text/JSON/hash/graph and structural list checks only. No Lean, parser/AST, helper/controller, carry model, original provider, or ref execution. This is author verification, not independent source approval."};
}
