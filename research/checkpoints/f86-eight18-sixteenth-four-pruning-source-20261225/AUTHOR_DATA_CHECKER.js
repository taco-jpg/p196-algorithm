function verifySixteenthFourPruning(F,reuse,H){
 const out=[],ck=(name,v)=>out.push({name,passed:!!v}),J=p=>JSON.parse(F[p]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=(s,r)=>{if(typeof s!=="string")return false;const p=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===r[k]);};
 const T=J("PUBLIC_TYPES.json"),s=F[T.source.file],a=F[T.audit.file],O=J("original/early_pruning/PUBLIC_TYPES.json"),old=F["original/early_pruning/"+T.source.file],D=J("EXACT_EARLY_SOURCE_DELTA.json");
 ck("current_source_identity",id(s,T.source));ck("current_audit_identity",id(a,T.audit));ck("audit_exact_early",a===F["original/early_pruning/"+T.audit.file]);
 let inv=s,fwd=old;ck("exact_three_helper_spans",D.groups.length===3);
 for(const g of D.groups){ck("unique_old:"+g.name,fwd.split(g.old).length===2);ck("unique_new:"+g.name,inv.split(g.new).length===2);fwd=fwd.replace(g.old,g.new);inv=inv.replace(g.new,g.old);}
 ck("whole_early_inverse",inv===old);ck("whole_current_forward",fwd===s);
 for(const k of ["module","endpoint","public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","new_conditional","original_binders","original_premises","conclusion_implications","new_premises"])ck("unchanged_public_contract:"+k,same(T[k],O[k]));
 const marker="theorem "+T.endpoint.split(".").pop();
 ck("full_public_suffix_exact",s.slice(s.indexOf(marker))===old.slice(old.indexOf(marker)));
 ck("source_full_type_present",s.includes(marker+T.complete_source_type));
 ck("literal_audit_full_type_present",a.includes("example"+T.complete_literal_audit_type));
 ck("original_17_14_five",T.original_binders===17&&T.original_premises===14&&T.conclusion_implications===5&&T.new_premises===0);
 ck("audit_no_extra_intro",!a.includes("intro t ht d L"));
 ck("no_bypass_terms",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(s));
 ck("one_source_axiom_print",(s.match(/^#print axioms /gm)||[]).length===1);ck("one_audit_axiom_print",(a.match(/^#print axioms /gm)||[]).length===1);
 const PT=J("reference/sixteenth_first_cases/PUBLIC_TYPES.json");
 ck("entire_parent_source_statement_retained",T.retained_source_type===PT.complete_source_type);
 ck("entire_parent_literal_audit_retained",T.retained_literal_type===PT.complete_literal_audit_type);
 ck("only_conditional_three_excluded",T.new_conditional_exclusion.U16===4&&T.new_conditional_exclusion.Q16===16&&T.new_conditional_exclusion.U17===3&&same(T.retained_conditional_U17,[2,4])&&T.original_support_tuple_exclusions===0);
 const decls=J("DECLARATION_BINDINGS.json").declarations;ck("sixty_declarations",decls.length===60);
 for(const d of decls){const pos=s.indexOf(d.header);ck("declaration_header:"+d.name,pos>=0&&id(d.header,d.header_identity));ck("declaration_offset:"+d.name,H.utf8(s.slice(0,pos)).length===d.byte_offset);}
 const comp=J("SOURCE_COMPOSITION.json");ck("exact_45_private_copies",comp.exact_private_copies.length===45);
 for(const c of comp.exact_private_copies){const o=F[c.origin.file];ck("copy_current:"+c.name,s.slice(c.current_character_offset,c.current_character_offset+c.body.length)===c.body);ck("copy_origin:"+c.name,o.slice(c.origin_character_offset,c.origin_character_offset+c.body.length)===c.body);ck("copy_identity:"+c.name,id(c.body,c.body_identity));ck("copy_offsets:"+c.name,H.utf8(s.slice(0,c.current_character_offset)).length===c.current_byte_offset&&H.utf8(o.slice(0,c.origin_character_offset)).length===c.origin_byte_offset);}
 ck("exact_three_adaptations",comp.adapted_proofs.length===3);
 for(const x of comp.adapted_proofs){ck("adapted_current:"+x.name,s.slice(x.current_offset,x.current_offset+x.current_body.length)===x.current_body&&id(x.current_body,x.current_identity));ck("adapted_origin:"+x.name,F[x.origin_file].slice(x.original_offset,x.original_offset+x.original_body.length)===x.original_body&&id(x.original_body,x.original_identity));}
 const I=J("INPUT_BINDINGS.json"),OI=J("reference/sixteenth_first_cases/INPUT_BINDINGS.json"),C=J("EXACT_SOURCE_CLOSURE.json");
 ck("historical_fifteenth_review_path_present",typeof F[I.historical_fifteenth_source_review]==="string");
 for(const k of ["accepted_records","accepted_provider_maps","original45_spec"])ck("unchanged_accepted_authority:"+k,same(I[k],OI[k]));
 ck("scope_47_8_1",I.accepted_inputs===47&&I.pending_inputs===8&&I.new_modules===1&&I.endpoints===1&&I.accepted_records.length===47);
 ck("closure_56_92_5",Object.keys(C.graph).length===56&&C.edges.filter(e=>e.kind==="project").length===92&&C.edges.filter(e=>e.kind==="standard").length===5);
 const rowFor=p=>typeof F[p]==="string"?{path:p,...H.fingerprint(F[p])}:reuse.find(r=>r.path===p);
 for(const [m,r] of Object.entries(C.accepted_source_bindings)){const q=rowFor(r.file);ck("accepted_source:"+m,!!q&&["bytes","sha256","git_blob_sha1","mode"].every(k=>q[k]===r[k]));}
 const seen=new Set(),walk=m=>{if(seen.has(m)||!C.graph[m])return;seen.add(m);for(const n of C.graph[m])walk(n);};walk(T.module);
 ck("exact_minimal_reachable_closure",seen.size===56&&Object.keys(C.graph).every(m=>seen.has(m)));
 ck("target_single_parent_import",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[PT.module]));
 for(const d of I.pending_dependencies){
  ck("pending_source:"+d.module,id(F[d.source.file],d.source));ck("pending_audit:"+d.module,id(F[d.audit.file],d.audit));ck("pending_objects_not_admitted:"+d.module,d.object===null&&d.native_receipt===null&&d.admission===null);
  ck("pending_graph:"+d.module,same([...F[d.source.file].matchAll(/^import (.+)$/gm)].map(x=>x[1]),C.graph[d.module]));
  const ct=J(d.contract);ck("pending_contract_source_type:"+d.module,F[d.source.file].includes(ct.complete_source_type));ck("pending_contract_audit_type:"+d.module,F[d.audit.file].includes(ct.complete_literal_audit_type));
  if(d.current_independent_source_review){const r=J(d.current_independent_source_review.file);ck("genuine_review_candidate:"+d.module,r.candidate.commit===d.candidate);ck("genuine_review_source_audit:"+d.module,r.source.sha256===d.source.sha256&&r.audit.sha256===d.audit.sha256);ck("genuine_review_status:"+d.module,r.status==="PASS_UNCOMPILED");ck("genuine_review_type:"+d.module,r.complete_source_type===ct.complete_source_type&&r.complete_literal_audit_type===ct.complete_literal_audit_type);}
 }
 ck("five_current_genuine_source_reviews",I.pending_dependencies.filter(d=>d.current_independent_source_review).length===5);
 const inherited=J("reference/seventeenth/API_BINDINGS.json").bindings,apis=J("API_BINDINGS.json").bindings;ck("twenty_one_API_bindings",apis.length===21);
 for(const b of apis){ck("API_header_identity:"+b.name,id(b.header,b.header_identity));const p=rowFor(b.provider_file);ck("API_provider_identity:"+b.name,!!p&&["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===b.provider[k]));if(b.classification==="ACCEPTED_API"){const x=inherited.find(x=>x.name===b.name);ck("API_inherited_header:"+b.name,!!x&&same(x,b));}else{const t=F[b.provider_file];ck("API_current_header:"+b.name,t.slice(b.character_offset,b.character_offset+b.header.length)===b.header&&H.utf8(t.slice(0,b.character_offset)).length===b.utf8_byte_offset);}}
 const proof=s.slice(s.indexOf(marker));
 ck("one_parent_endpoint_call",(proof.match(/OuterElevenTenEightEighteenSixteenthFirstCases\.actual196_0001000_ten_eight_eighteen_sixteenth_first_cases/g)||[]).length===1);
 ck("one_accepted_predecessor_call",(proof.match(/OuterElevenTenEightFourNineEighteen\.actual196_0001000_ten_eight_four_nine_eighteen/g)||[]).length===1);
 for(const term of ["incoming_four_three_upper","actual_four_three_impossible","actual_sixteen_four_state","actual_future_constraints","late_width_room","raw_seventeen_range","two_or_four_of_not_three"])ck("public_join:"+term,proof.includes(term));
 const body=comp.adapted_proofs.find(x=>x.name==="incoming_four_three_upper").current_body;
 ck("same_AP_arguments",body.includes("incoming_thirteen_prefix A P U V W L")&&body.includes("incoming_fifteen_ancestor_data A P U V W"));
 ck("derived_incoming_bound",body.includes("hP18Lower")&&body.includes("nine_to_twelve_remainder")&&body.includes("grow_step P W 17"));
 ck("False_elimination_explicit",s.includes("exact False.elim (actual_four_three_impossible")&&s.includes("exact False.elim (future_thirteen_zero_one"));
 ck("no_model_or_native_action",J("PREPARATION_OBSERVATIONS.json").counts.models===0&&J("READINESS.json").new_native_processes===0);
 for(const r of J("DATA_INPUT_BINDINGS.json").files)ck("complete_DATA_input:"+r.path,id(F[r.path],r));
 const failed=out.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_ONLY",check_count:out.length,failed_count:failed.length,checks:out,qualification:"Pure source text, hashes, exact-copy provenance, metadata and closure checks. No Lean, project helper, model, native process or independent approval is claimed."};
}