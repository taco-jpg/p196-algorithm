function verifyThreeEightSeventeenthJoint(F, reuse, H) {
  const checks=[], ck=(name,passed)=>checks.push({name,passed:!!passed}), J=p=>JSON.parse(F[p]), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), cache=new Map();
  const fp=s=>{if(typeof s!=="string")return null;if(!cache.has(s))cache.set(s,H.fingerprint(s));return cache.get(s);};
  const identity=(s,r)=>{const a=fp(s);return !!a&&["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k]);};
  const rows=new Map(reuse.map(r=>[r.path,r]));for(const[p,s]of Object.entries(F))rows.set(p,{path:p,...fp(s)});
  const bound=(n,r)=>{const a=rows.get(r.file);ck(n+"_present",!!a);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck(n+"_"+k,!!a&&a[k]===r[k]);};
  const pre="historical/three_pruning/",T=J("PUBLIC_TYPES.json"),P=J(pre+"PUBLIC_TYPES.json"),s=F[T.source.file],a=F[T.audit.file],old=F[pre+P.source.file];
  ck("source_identity",identity(s,T.source));ck("audit_identity",identity(a,T.audit));
  ck("source_full_public_type",s.includes("theorem "+T.endpoint.split(".").pop()+T.complete_source_type+" := by\n"));
  ck("audit_full_literal_type",a.includes("example"+T.complete_literal_audit_type+" := by\n"));
  ck("original17_14_five",T.original_binders===17&&T.original_premises===14&&T.conclusion_implications===5&&T.new_premises===0);
  ck("original_telescope_exact",T.public_telescope===P.public_telescope);
  ck("whole_prior_source_type_retained",T.retained_source_type===P.complete_source_type);
  ck("whole_prior_literal_type_retained",T.retained_literal_type===P.complete_literal_audit_type);
  const lead=T.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
  ck("exact_source_conjunction",T.complete_source_type===lead+"    (\n"+P.complete_source_type.slice(lead.length)+"\n    ) ∧\n"+T.new_conditional);
  ck("exact_literal_conjunction",T.complete_literal_audit_type===lead+"    (\n"+P.complete_literal_audit_type.slice(lead.length)+"\n    ) ∧\n"+T.new_conditional);
  ck("eight_exact_pairs",same(T.new_pairs,[[3,6],[3,7],[3,8],[3,10],[3,11],[4,15],[4,16],[4,17]]));
  ck("one_later_pair_exclusion",same(T.new_later_exclusion,[3,12])&&T.original_support_tuple_exclusions===0);
  ck("one_exact_import",same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[P.module]));
  ck("source_axioms_once",(s.match(/#print axioms/g)||[]).length===1);ck("audit_axioms_once",(a.match(/#print axioms/g)||[]).length===1);
  ck("audit_no_intro",!a.includes("intro t ht d L"));ck("ordinary_proof_only",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
  for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck("option_"+x,s.includes(x));
  const C=J("SOURCE_COMPOSITION.json");ck("47_exact_private_copies",C.copies.length===47);
  for(const d of C.copies){const b=old.slice(d.origin.character_offset,d.origin.character_offset+d.character_length);ck("copy_hash_"+d.name,identity(b,d));ck("copy_current_"+d.name,s.slice(d.current.character_offset,d.current.character_offset+d.character_length)===b);ck("copy_old_utf8_"+d.name,H.utf8(old.slice(0,d.origin.character_offset)).length===d.origin.utf8_byte_offset);ck("copy_new_utf8_"+d.name,H.utf8(s.slice(0,d.current.character_offset)).length===d.current.utf8_byte_offset);}
  const A=C.adapted_incoming_lemma;let fw=A.before;for(let i=0;i<A.ordered_replacements.length;i++){const[x,y]=A.ordered_replacements[i];ck("adapt_unique_forward_"+i,fw.split(x).length===2);fw=fw.replace(x,y);}ck("adapt_forward_complete",fw===A.after);
  let iv=A.after;for(let i=A.ordered_replacements.length-1;i>=0;i--){const[x,y]=A.ordered_replacements[i];ck("adapt_unique_inverse_"+i,iv.split(y).length===2);iv=iv.replace(y,x);}ck("adapt_inverse_complete",iv===A.before);ck("adapt_original_body_exact",old.slice(A.origin.character_offset,A.origin.character_offset+A.before.length)===A.before);ck("adapt_current_body_exact",s.includes(A.after));ck("adapt_identities",identity(A.before,A.before_identity)&&identity(A.after,A.after_identity));
  const starts=[...s.matchAll(/^(private )?(theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)],D=J("DECLARATION_BINDINGS.json");ck("57_declarations",starts.length===57&&D.count===57);
  for(let i=0;i<starts.length;i++){const m=starts[i],d=D.declarations[i],body=s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length);ck("decl_name_"+i,m[3]===d.name);ck("decl_body_"+d.name,identity(body,d.body_identity));ck("decl_header_"+d.name,body.slice(0,body.indexOf(":="))===d.header&&identity(d.header,d.header_identity));}
  const I=J("INPUT_BINDINGS.json"),OI=J(pre+"INPUT_BINDINGS.json"),G=J("EXACT_SOURCE_CLOSURE.json"),OG=J(pre+"EXACT_SOURCE_CLOSURE.json");
  for(const k of ["accepted_records","accepted_provider_maps","original45_authority_unchanged","original47_authority_unchanged"])ck("original_authority_exact_"+k,same(I[k],OI[k]));
  ck("47_10_1_scope",I.accepted_inputs===47&&I.accepted_records.length===47&&I.pending_inputs===10&&I.pending_dependencies.length===10&&I.new_modules===1&&I.endpoints===1);
  ck("58_94_5_graph",G.nodes===58&&Object.keys(G.graph).length===58&&G.edges.filter(e=>e.kind==="project").length===94&&G.edges.filter(e=>e.kind==="standard").length===5);
  for(const[m,im]of Object.entries(OG.graph))ck("prior_graph_exact_"+m,same(G.graph[m],im));
  ck("target_graph_exact",same(G.graph[T.module],[P.module]));
  const seen=new Set(),walk=m=>{if(seen.has(m)||!G.graph[m])return;seen.add(m);for(const n of G.graph[m])walk(n);};walk(T.module);ck("all_nodes_minimally_reachable",seen.size===58&&Object.keys(G.graph).every(m=>seen.has(m)));
  for(const[m,r]of Object.entries(G.accepted_source_bindings))bound("accepted_source_"+m,r);
  ck("historical_fifteenth_locator_present",rows.has(I.historical_fifteenth_source_review));
  for(const d of I.pending_dependencies){bound("pending_source_"+d.module,d.source);bound("pending_audit_"+d.module,d.audit);ck("pending_full_source_"+d.module,identity(F[d.source.file],d.source));ck("pending_full_audit_"+d.module,identity(F[d.audit.file],d.audit));ck("pending_native_null_"+d.module,d.object===null&&d.native_receipt===null&&d.admission===null);ck("pending_imports_"+d.module,same([...F[d.source.file].matchAll(/^import (.+)$/gm)].map(x=>x[1]),G.graph[d.module]));const t=J(d.contract);ck("pending_source_type_"+d.module,F[d.source.file].includes(t.complete_source_type));ck("pending_audit_type_"+d.module,F[d.audit.file].includes(t.complete_literal_audit_type));if(d.current_independent_source_review){const r=d.current_independent_source_review,b=J(r.file);bound("genuine_review_"+d.module,r);ck("genuine_status_"+d.module,b.status==="PASS_UNCOMPILED");ck("genuine_candidate_"+d.module,b.candidate.commit===d.candidate);ck("genuine_source_audit_"+d.module,b.source.sha256===d.source.sha256&&b.audit.sha256===d.audit.sha256);ck("genuine_complete_types_"+d.module,b.complete_source_type===t.complete_source_type&&b.complete_literal_audit_type===t.complete_literal_audit_type);}}
  ck("seven_genuine_pending_source_reviews",I.pending_dependencies.filter(d=>d.current_independent_source_review).length===7);
  const APIs=J("API_BINDINGS.json").bindings,oldAPIs=J(pre+"API_BINDINGS.json").bindings;ck("21_exact_APIs",APIs.length===21);
  for(const x of APIs){bound("api_source_"+x.name,{file:x.provider_file,...x.provider});ck("api_header_hash_"+x.name,identity(x.header,x.header_identity));if(x.name===P.endpoint.split(".").pop())ck("direct_pending_endpoint_header",old.slice(x.character_offset,x.character_offset+x.header.length)===x.header);else{const o=oldAPIs.find(y=>y.name===x.name);ck("accepted_API_preserved_"+x.name,!!o&&x.header===o.header&&same(x.header_identity,o.header_identity)&&same(x.provider,o.provider)&&x.provider_file===pre+o.provider_file);}}
  ck("all257_prior_bodies",reuse.length===257&&new Set(reuse.map(r=>r.path)).size===257);
  for(const r of reuse)ck("prior_reuse_"+r.path,r.mode==="100644"&&r.origin.commit==="098ef9069f6881b3ed0d2c937b539aef6333da75"&&r.origin.path.endsWith(r.path.slice(pre.length)));
  const pub=s.slice(s.indexOf("theorem "+T.endpoint.split(".").pop()));for(const name of ["actual_future_constraints","late_width_room","actual_sixteen_three_state","local_three_four_support","incoming_three_three_upper","actual_three_twelve_impossible","remove_three_twelve"])ck("public_join_"+name,pub.includes(name));
  ck("one_same_AP_witness",pub.split("a, p, V, W, ha, hp").length===2);ck("same_P_upper_bound",A.after.includes("incoming_thirteen_prefix A P U V W L")&&A.after.includes("incoming_fifteen_ancestor_data A P U V W")&&A.after.includes("grow_step P W 17 hi18 hP hGrowP")&&A.after.includes("after_ten_upper"));
  ck("correct_Q_low18",s.includes("have hQLow18 : carry (Q U L) 18 = 1"));
  ck("correct_B18_three",s.includes("have hB18 : FutureB U L 18 = 3"));
  ck("same_actual_D18",pub.includes("have hD18 := hFuture.2 18")&&s.includes("rw [← hD]\n  exact hD18"));
  ck("closed_scalar_not_executed",C.new_proof_scope.source_case_proofs.evaluation==="NOT_EXECUTED");
  ck("local_closed_branch_count",C.new_proof_scope.source_case_proofs.local_closed_branches===128&&C.new_proof_scope.source_case_proofs.twelve_cut_closed_branches===8);
  for(const r of J("DATA_INPUT_BINDINGS.json").files)ck("complete_DATA_input_"+r.path,identity(F[r.path],r));
  const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_ONLY",check_count:checks.length,failed_count:failed.length,checks,qualification:"Pure DATA string/hash/type/provenance/graph comparisons only. No Lean, mathematical model, native, project helper, original-provider or ref execution; no independent approval or acceptance."};
}
