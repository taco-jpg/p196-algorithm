function check(T,E,V,H){
const checks=[],q=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const C=JSON.parse(T.construction),D=JSON.parse(T.dependencies),A=JSON.parse(T.api),B=JSON.parse(T.binding),M=JSON.parse(T.manifest),S=JSON.parse(T.status),P=JSON.parse(T.provenance);
q("unique_complete_input_references",E.length===20&&new Set(E.map(x=>x.id)).size===20&&Object.keys(T).length===20);
for(const r of E){const h=H(T[r.id]);q("whole_input_"+r.id,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);}
const sn=V.endpoint.split(".").at(-1),parts=T.source.split("theorem "+sn),raw=parts.length===2?parts[1].split(":=")[0]:"",ar=T.audit.split("\nexample")[1]?.split(":=")[0];
q("single_named_public_endpoint",parts.length===2&&(T.source.match(/^theorem /gm)||[]).length===1);
q("literal_complete_imported_type",raw===ar&&raw===C.current_raw_type&&eq(H(raw),V.raw));
q("complete_prior_type_preserved",C.original_raw_type.split(C.single_type_frame.before).length===2&&C.original_raw_type.replace(C.single_type_frame.before,C.single_type_frame.after)===raw);
q("only_correlated_bit_conjunction_added",C.single_type_frame.before==="∧ a+b ≤ 1 "&&C.single_type_frame.after==="∧ a+b ≤ 1 ∧ a ≤ c "&&H(raw).bytes-H(C.original_raw_type).bytes===12);
q("explicit_actual196_callers",raw.startsWith("\n    (k W : Nat) (d : Nat → Nat)\n    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&eq(V.argument_order,["k","W","d","hcanon","hW","h0","h1","h2","h3"]));
q("no_holes_or_new_axioms",!/\b(sorry|admit)\b|^\s*(axiom|constant|opaque)\s/m.test(T.source+"\n"+T.audit));
q("nonimplicit_and_synchronous_source",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
const imports=(T.source.match(/^import .*$/gm)||[]).map(x=>x.slice(7));q("exact_direct_imports",eq(imports,D.modules.map(x=>x.module)));
q("one_complete_audit_call",T.audit.includes("  exact "+V.endpoint+" "+V.argument_order.join(" ")+"\n")&&(T.audit.match(/\nexample/g)||[]).length===1);
for(const [id,body] of [["source",T.source],["audit",T.audit]])q(id+"_standard_axiom_probe_only",(body.match(/^#print axioms .*$/gm)||[]).join("\n")==="#print axioms "+V.endpoint);
const obtained=T.source.match(/obtain ⟨([\s\S]*?)⟩ :=/),returned=T.source.match(/  exact ⟨([\s\S]*?)⟩\n/);
const names=x=>x?x[1].split(",").map(x=>x.trim()):[];
q("all53_original_fields_obtained",C.constructor_field_count===53&&C.preserved_constructor_fields.length===53&&eq(names(obtained),C.preserved_constructor_fields));
q("all53_original_fields_returned_in_order",eq(names(returned),C.preserved_constructor_fields.concat("hac")));
q("same_oldest_witness_call",T.source.includes("(k-4) L s hcanS (by omega) hcols.1 (by omega) (by omega)"));
q("preserved_width_and_clock",raw.includes("Canonical (orbit 196 (k-4)) s L ∧ Admissible L (columnSum s L)")&&raw.includes("7 ≤ L ∧ L+1 = W ∧ L = W-1")&&raw.includes("k-4 < k-3"));
q("complete_column_joins_retained",(raw.match(/nextColumns/g)||[]).length===4);
q("all_carry_lists_retained",(raw.match(/carry \(/g)||[]).length===44);
q("terminal_overlap_constraints_retained",raw.includes("(L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) ∧ a+b ≤ 1 ∧ a ≤ c"));
q("literal_new_proof_bound",T.source.includes(C.proof));
for(const frag of ["by_cases ha0 : a = 0","have ha1 : a = 1 := by omega","have hb0 : b = 0 := by omega","have hcols := hpreS","simp only [List.cons.injEq,and_true] at hcols","have hs3 := hcols.2.2.2"])q("proof_step_"+frag,T.source.includes(frag));
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const want=key.startsWith("raw")?raw:raw.trim();q("api_"+key,eq(A[key],{[V.endpoint]:want}));q("binding_"+key,eq(B[key],{[V.endpoint]:want}));}
q("api_exact_count_and_arguments",A.explicit_imported_types===1&&A.full_endpoint_count===1&&eq(A.endpoints,[V.endpoint])&&eq(A.argument_order[V.endpoint],V.argument_order)&&A.explicit_argument_counts[V.endpoint]===9);
q("binding_exact_authority",A.source_origin===V.source_origin&&A.audit_origin===V.source_origin&&B.source_origin===V.source_origin&&B.audit_origin===V.source_origin&&A.source.path===V.source_path&&A.audit.path===V.audit_path&&B.source_tree===V.source_tree);
for(const k of ["source","audit"]){q("api_"+k+"_pin",["bytes","sha256","git_blob"].every(f=>A[k][f]===H(T[k])[f]));q("binding_"+k+"_pin",["bytes","sha256","git_blob"].every(f=>B[k][f]===H(T[k])[f]));}
for(let i=0;i<2;i++){const d=D.modules[i],id=i===0?"frontier":"bound",api=JSON.parse(T[id+"_api"]),g=JSON.parse(T[id+"_genuine"]),short=d.endpoint.split(".").at(-1),sr=T[id+"_source"].split("theorem "+short)[1]?.split(":=")[0];q(id+"_exact_consumed_raw_type",sr===d.raw_public_type&&api.raw_public_types[d.endpoint]===sr&&g.raw_public_types[d.endpoint]===sr);q(id+"_exact_full_imported_type",api.raw_expanded_types[d.endpoint]===sr&&g.raw_expanded_types[d.endpoint]===sr&&d.raw_audit_type===sr);q(id+"_genuine_authority",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.source_origin===d.source.commit&&g.audit_origin===d.audit.commit&&g.native_acceptance===false);q(id+"_caller_interface",eq(api.argument_order[d.endpoint],d.argument_order)&&api.explicit_argument_counts[d.endpoint]===d.explicit_arguments);for(const kind of ["source","audit","api","genuine"]){const h=H(T[id+"_"+kind]),r=d[kind];q(id+"_"+kind+"_authority_pin",h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);}}
q("old_frontier_exact_base",C.original_raw_type===D.modules[0].raw_public_type&&T.source.includes(D.modules[0].module.split(".").at(-1)+"."+D.modules[0].endpoint.split(".").at(-1)+"\n      k W d hcanon hW h0 h1 h2 h3"));
q("bound_is_seventeen_not_weaker",D.modules[1].raw_public_type.endsWith("17 ≤ columnSum d W 3 ")&&D.modules[1].source.commit==="52a09bd1c6bc23566b93159792a5f65e72098457");
const old=[],fresh=[],removed=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){if(a+b>1)continue;const p=[10,4+9*a,7+9*b,8+9*c];old.push(p);if(a<=c)fresh.push(p);else removed.push(p);}
q("exact_five_prefix_diagnostic",old.length===6&&fresh.length===5&&eq(fresh,C.remaining_prefixes)&&eq(removed,[[10,13,7,8]]));
q("no_candidate_native_or_resolution_claim",S.native_acceptance===false&&S.p196_resolved===false&&S.distinct_review_pending===true&&A.native_acceptance===false&&P.status==="SOURCE_ONLY_UNCOMPILED");
q("core_exact_additive_scope",V.core_actual_delta.length===8&&V.core_actual_delta.every(x=>!x.before&&x.path.startsWith(V.prefix+"/")));
for(const f of M.files){const ref=E.find(x=>x.path===V.prefix+"/"+f.name&&x.commit===V.source_origin);q("core_manifest_"+f.name,!!ref&&ref.bytes===f.bytes&&ref.sha256===f.sha256&&ref.git_blob===f.git_blob);}
return{checks,diagnostics:{kind:"new_three_bit_selection_only_not_Lean",enumerated_assignments:8,old_prefixes:old,retained_prefixes:fresh,excluded_prefixes:removed},native_acceptance:false,lean_processes:0};
}
module.exports={check};
