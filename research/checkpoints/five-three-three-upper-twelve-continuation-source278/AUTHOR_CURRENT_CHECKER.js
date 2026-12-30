function runSource278AuthorChecks(I,H){
 const P=(0,eval)(I.type_parser.body+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst})");
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const canon=s=>P.canonicalAst(P.parseLean(s));
 function decl(s,n){
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error("Missing "+n);
  let p=m.index+m[0].length,d=0;for(;p<s.length;p++){if(s[p]==="(")d++;if(s[p]===")")d--;if(s[p]===":"&&d===0)break;}
  const z=s.indexOf(":=",p+1),re=/^(?:private )?(?:theorem|def|abbrev)\s|^#check|^end /gm;re.lastIndex=z+2;
  return{header:s.slice(m.index,p).trimEnd(),result:s.slice(p+1,z).trim(),proof:s.slice(z+2,re.exec(s)?.index??s.length).trim()};
 }
 function block(s,n){const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|abbrev)\s+(\w+)/gm)],i=ms.findIndex(m=>m[1]===n);if(i<0)throw Error("Missing "+n);return s.slice(ms[i].index,ms[i+1]?.index??s.indexOf("\n#check",ms[i].index)).trim();}
 for(const k of ["source","audit","parent_source","parent_audit","parent_admission","headten_source","headten_admission","phase_source","smallness_source","smallness_admission","type_parser"])add("whole_binding_"+k,eq(H.fingerprint(I[k].body),I[k].pin)&&I[k].whole_readback===true,I[k].pin);
 const s=I.source.body,a=I.audit.body,ps=I.parent_source.body,pa=I.parent_audit.body;
 const sd=decl(s,"same_selected_five_three_three_upper_twelve_continuation"),ad=decl(a,"literal_same_selected_five_three_three_upper_twelve_continuation"),pd=decl(ps,"same_selected_base_one_five_nonzero_next_ports"),ld=decl(pa,"literal_same_selected_base_one_five_nonzero_next_ports");
 const sb=P.binders(sd.header),ab=P.binders(ad.header),pb=P.binders(pd.header),lb=P.binders(ld.header);
 add("original_and_literal_22",[sb,ab,pb,lb].every(x=>x.length===22));
 for(let i=0;i<22;i++){add("original_input_"+i,sb[i].name===pb[i].name&&eq(P.canonicalAst(sb[i].type),P.canonicalAst(pb[i].type)),sb[i].name);add("literal_input_"+i,ab[i].name===lb[i].name&&eq(P.canonicalAst(ab[i].type),P.canonicalAst(lb[i].type)),ab[i].name);}
 const sr=P.parseLean(sd.result),ar=P.parseLean(ad.result),defs=P.makeDefinitions([s]),used=new Set(),ex=P.expand(sr.b,defs,used);
 add("source_outer_conjunction",sr.k==="op"&&sr.op==="∧");add("literal_outer_conjunction",ar.k==="op"&&ar.op==="∧");
 add("entire_273_source_result",eq(P.canonicalAst(sr.a),canon(pd.result)));
 add("entire_273_literal_result",eq(P.canonicalAst(ar.a),canon(ld.result)));
 add("entire_new_guard_literal",eq(P.canonicalAst(ex),P.canonicalAst(ar.b)));
 add("new_guard_source_text",eq(P.canonicalAst(sr.b),canon(I.type_material.guard)));
 add("new_guard_saved_expansion",eq(P.canonicalAst(ex),canon(I.type_material.expanded_guard)));
 add("new_expansion_inventory",eq([...used].sort(),["FiveThreeThreeUpperTwelveContinuation","Matched","UpperMismatch"]));
 add("exact_source_imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore","HeadTenTransientReflectedCarries"]));
 add("exact_audit_import",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveThreeThreeUpperTwelveContinuationCore"]));
 add("single_public_theorem",[...s.matchAll(/^theorem /gm)].length===1);
 add("single_new_predicate",[...s.matchAll(/^def /gm)].length===1);
 for(const [k,v]of [["source",s],["audit",a]])add(k+"_two_commands",eq([...v.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>m[1]),["check","print axioms"]));
 add("no_unproved_or_native_shortcut",!/\b(sorry|admit|native_decide|run_tac)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s+a));
 add("core_tactic_surface",!/\bby_contra\b|\bNat\.reduceEq\b|rcases\s+repeat\b|\(cases\s*:/.test(s));
 add("phase_namespace",s.includes("open P196.Research.ActualAncestorPhaseClosure"));
 add("admissibility_qualified",s.includes("NormalizationBridge.admissible_next Q L hQ")&&s.includes("NormalizationBridge.admissible_next B N hB"));
 add("public_zero_omega",!/\bomega\b/.test(sd.proof));
 add("same_witness_no_choice",!/\b(choose|Classical\.choose)\b/.test(sd.proof)&&sd.proof.includes("refine ⟨parent,?_⟩"));
 add("literal_current_application",ad.proof.includes("exact P196.Research.OneEightLow111FiveThreeThreeUpperTwelveContinuation.same_selected_five_three_three_upper_twelve_continuation")&&ad.proof.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 for(const n of ["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"])add("zero_credit_exact_copy_"+n,block(s,n)===block(ps,n),{source:I.parent_source.pin.git_blob_sha1,new_credit:0});
 for(const [k,v]of Object.entries({parent:"have parent := same_selected_base_one_five_nonzero_next_ports",smallness:"have bPorts := same_two_nongrowing_small_ports",headten:"P196.Research.HeadTenTransientReflectedCarries.same_head_ten_upper_reflected_zero",matched:"same_matched_ancestor_phase_step P U W j 2",upper:"same_upper_ancestor_phase_step P U W k"}))add("single_supplier_"+k,s.split(v).length-1===1);
 const p=JSON.parse(I.parent_admission.body),h=JSON.parse(I.headten_admission.body),g=JSON.parse(I.smallness_admission.body);
 add("parent_actual_admission",p.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 add("parent_exact_source",JSON.stringify(p.source).includes(I.parent_source.pin.git_blob_sha1));
 add("parent_exact_literal",JSON.stringify(p.full_literal_audit).includes(I.parent_audit.pin.git_blob_sha1));
 add("headten_exact_admission",h.status==="THREE_PASS_COMPONENT"&&h.source_binding.git_blob_sha1===I.headten_source.pin.git_blob_sha1);
 add("headten_pool_qualification",h.canonical_pool_admission===false);
 add("smallness_exact_admission",JSON.stringify(g).includes(I.smallness_source.pin.git_blob_sha1),{admission:I.smallness_admission.pin.git_blob_sha1});
 const ht=decl(I.headten_source.body,"same_head_ten_upper_reflected_zero");add("headten_13_inputs",P.binders(ht.header).length===13,{header:ht.header,result:ht.result});
 const sm=decl(I.smallness_source.body,"same_two_nongrowing_small_ports");add("smallness_B3_exclusion",/≠\s*3/.test(sm.result),{header:sm.header});
 add("actual_upper_raw_nine",/def UpperMismatch[\s\S]*?A i = 9/.test(I.phase_source.body));
 const d=I.current_scalar,f=I.following_scalar;
 add("first_data_qualified",d.local_only===true&&d.whole_histories_claimed===false&&d.enumerated_candidates===1216);
 add("following_data_qualified",f.local_only===true&&f.whole_history_claim===false&&f.candidate_count===1280);
 add("first_upper_zero_rows",d.with_upper_zero.length===12&&d.with_upper_zero.every(r=>r.u===12&&r.t===4&&r.r===10&&[1,2].includes(r.q)&&r.a===0&&r.b===1));
 add("following_ranges",f.rows.length===119&&f.rows.every(r=>(r.q0===1?[4,5,6,9]:[4,6,7,8,9]).includes(r.u)));
 add("following_upper_rows",f.rows.filter(r=>r.u===9).every(r=>r.t===9&&r.r===9&&r.a===0&&r.b===1&&r.q===(r.q0===1?9:0)&&r.c===(r.q0===1?0:1)));
 add("prefreeze_exact_inverses",I.prefreeze.whole_inverse===true&&I.prefreeze.unused_local_whole_inverse===true);
 return{schema:"source278-current-author-comparisons-v1",classification:"AUTHOR_SOURCE_ONLY_NOT_INDEPENDENT_OR_KERNEL",source:I.source.pin,audit:I.audit.pin,comparison_count:rows.length,pass_count:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,old_suite_execution:false,native_execution:false,provider_execution:false};
}