function runSource281AuthorChecks(I,H){
 const P=(0,eval)(I.type_parser.body+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst})");
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence}),canon=s=>P.canonicalAst(P.parseLean(s));
 function decl(s,n){const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error(n);let p=m.index+m[0].length,d=0;for(;p<s.length;p++){if(s[p]==="(")d++;if(s[p]===")")d--;if(s[p]===":"&&d===0)break;}const z=s.indexOf(":=",p+1),re=/^(?:private )?(?:theorem|def|abbrev)\s|^#check|^end /gm;re.lastIndex=z+2;return{header:s.slice(m.index,p).trimEnd(),result:s.slice(p+1,z).trim(),proof:s.slice(z+2,re.exec(s)?.index??s.length).trim()};}
 function block(s,n){const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|abbrev)\s+(\w+)/gm)],i=ms.findIndex(m=>m[1]===n);if(i<0)throw Error(n);return s.slice(ms[i].index,ms[i+1]?.index??s.indexOf("\n#check",ms[i].index)).trim();}
 for(const k of ["source","audit","parent_source","parent_audit","parent_peer","headten_source","headten_admission","phase_source","smallness_source","smallness_admission","type_parser"])add("whole_binding_"+k,eq(H.fingerprint(I[k].body),I[k].pin)&&I[k].whole_readback===true,I[k].pin);
 const s=I.source.body,a=I.audit.body,ps=I.parent_source.body,pa=I.parent_audit.body;
 const sd=decl(s,"same_selected_five_three_three_two_residual"),ad=decl(a,"literal_same_selected_five_three_three_two_residual"),pd=decl(ps,"same_selected_five_three_three_upper_twelve_continuation"),ld=decl(pa,"literal_same_selected_five_three_three_upper_twelve_continuation");
 const sb=P.binders(sd.header),ab=P.binders(ad.header),pb=P.binders(pd.header),lb=P.binders(ld.header);
 add("original_and_literal_22",[sb,ab,pb,lb].every(x=>x.length===22));
 for(let i=0;i<22;i++){add("original_input_"+i,sb[i].name===pb[i].name&&eq(P.canonicalAst(sb[i].type),P.canonicalAst(pb[i].type)),sb[i].name);add("literal_input_"+i,ab[i].name===lb[i].name&&eq(P.canonicalAst(ab[i].type),P.canonicalAst(lb[i].type)),ab[i].name);}
 const sr=P.parseLean(sd.result),ar=P.parseLean(ad.result),defs=P.makeDefinitions([s]),used=new Set(),ex=P.expand(sr.b,defs,used);
 add("source_outer_conjunction",sr.k==="op"&&sr.op==="∧");add("literal_outer_conjunction",ar.k==="op"&&ar.op==="∧");
 add("entire_278_source_result",eq(P.canonicalAst(sr.a),canon(pd.result)));
 add("entire_278_literal_result",eq(P.canonicalAst(ar.a),canon(ld.result)));
 add("entire_new_guard_literal",eq(P.canonicalAst(ex),P.canonicalAst(ar.b)));
 add("saved_guard_source",eq(P.canonicalAst(sr.b),canon(I.type_material.guard)));
 add("saved_guard_expansion",eq(P.canonicalAst(ex),canon(I.type_material.expanded_guard)));
 add("new_expansion_inventory",eq([...used].sort(),["FiveThreeThreeTwoResidual","Matched"]));
 add("sole_parent_import",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveThreeThreeUpperTwelveContinuationCore"]));
 add("sole_audit_import",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveThreeThreeTwoResidualCore"]));
 add("one_public_theorem",[...s.matchAll(/^theorem /gm)].length===1);
 add("one_new_predicate",[...s.matchAll(/^def /gm)].length===1);
 for(const[k,v]of[["source",s],["audit",a]])add(k+"_two_queries",eq([...v.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>m[1]),["check","print axioms"]));
 add("no_unproved_or_native_shortcut",!/\b(sorry|admit|native_decide|run_tac)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s+a));
 add("supported_tactic_surface",!/\bby_contra\b|\bNat\.reduceEq\b|rcases\s+repeat\b|\(cases\s*:/.test(s));
 add("phase_namespace",s.includes("open P196.Research.ActualAncestorPhaseClosure"));
 add("admissibility_qualified",s.includes("NormalizationBridge.admissible_next Q L hQ")&&s.includes("NormalizationBridge.admissible_next B N hB"));
 add("public_zero_omega",!/\bomega\b/.test(sd.proof));
 add("same_finish_no_reselection",!/\b(choose|Classical\.choose)\b/.test(sd.proof)&&sd.proof.includes("refine ⟨parent,?_⟩"));
 add("literal_exact_current_application",ad.proof.includes("exact P196.Research.OneEightLow111FiveThreeThreeTwoResidual.same_selected_five_three_three_two_residual")&&ad.proof.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 for(const n of["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"])add("zero_credit_exact_copy_"+n,block(s,n)===block(ps,n),{origin:I.parent_source.pin.git_blob_sha1,new_credit:0});
 for(const[k,n]of Object.entries({parent:"have parent := same_selected_five_three_three_upper_twelve_continuation",smallness:"have mSmall := same_two_nongrowing_small_ports",headten:"P196.Research.HeadTenTransientReflectedCarries.same_head_ten_lower_reflected_one"}))add("single_supplier_"+k,s.split(n).length-1===1);
 const peer=JSON.parse(I.parent_peer.body),head=JSON.parse(I.headten_admission.body),small=JSON.parse(I.smallness_admission.body);
 add("parent_exact_genuine_source",JSON.stringify(peer.source).includes(I.parent_source.pin.git_blob_sha1));
 add("parent_exact_genuine_audit",JSON.stringify(peer.full_literal_audit).includes(I.parent_audit.pin.git_blob_sha1));
 add("parent_not_claimed_native",peer.native_acceptance===null&&peer.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED"&&peer.executions.native===0);
 add("headten_exact_admission",head.status==="THREE_PASS_COMPONENT"&&head.source_binding.git_blob_sha1===I.headten_source.pin.git_blob_sha1);
 add("smallness_exact_admission",JSON.stringify(small).includes(I.smallness_source.pin.git_blob_sha1));
 const ht=decl(I.headten_source.body,"same_head_ten_lower_reflected_one");add("headten_exact_13_inputs",P.binders(ht.header).length===13,{header:ht.header,result:ht.result});
 add("prefreeze_lowQ_correction_retained",I.prefreeze.before.includes("carry Q (p+1)=0")&&I.prefreeze.after.includes("carry Q (p+1)=1")&&I.prefreeze.native_failure===false);
 add("current_actual_lowQ_one",s.includes("have qAfter : carry Q (p+1)=1")&&s.includes("simpa only [qNine,qLowP,Nat.reduceAdd,Nat.reduceDiv] using row_low Q p"));
 add("closed_scalar_current_pass",I.scalar_report.cases===788&&I.scalar_report.pass===788&&I.scalar_report.failed.length===0);
 add("screen_local_only",I.screen.complete_history===false&&I.screen.actual196_embedding===false&&I.screen.candidates===88128&&I.screen.compatible_rows===1091);
 return{schema:"source281-current-author-comparisons-v1",classification:"AUTHOR_SOURCE_ONLY_NOT_INDEPENDENT_OR_KERNEL",source:I.source.pin,audit:I.audit.pin,comparison_count:rows.length,pass_count:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,old_suite_execution:false,native_execution:false,provider_execution:false};
}