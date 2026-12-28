(function(I,U){
 const checks=[],c=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence}),norm=s=>s.replace(/\s+/g," ").trim(),one=(s,t)=>s.split(t).length===2;
 const exact=(s,p)=>typeof s==="string"&&U.bytes(s)===p.bytes&&U.sha256(s)===p.sha256&&U.git(s)===p.blob;
 const pin=(a,b)=>a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const [name,x] of Object.entries(I))c("identity_"+name,exact(x.raw,x.pin),x.pin);
 const D=JSON.parse(I.subject.raw),P=JSON.parse(I.fourth.raw),W=JSON.parse(I.width.raw),S=D.complete_source,A=D.complete_audit,C=D.author_checker_inputs.conservation,ctx=D.author_checker_inputs.context,api=D.public_interfaces[0];
 const m=new Map(ctx.map(r=>[r.module,r])),p=P.author_checker_inputs.context,w=W.complete_source_context;
 c("selected_source_and_audit",exact(S,D.source)&&exact(A,D.audit),{source:D.source,audit:D.audit});
 c("fourteen_whole_source_records",ctx.length===14&&m.size===14&&ctx.every(r=>exact(r.complete_text,r.pin)),{modules:ctx.map(r=>r.module)});
 c("parent_contract_pins",pin(D.logical_parents.C1_fourth,I.fourth.pin)&&pin(D.logical_parents.root_full8_width,I.width.pin),D.logical_parents);
 const union=p.slice(),overlaps=[];for(const r of w){const old=union.find(x=>x.module===r.module);if(old)overlaps.push({module:r.module,equal:U.eq(old,r)});else union.push(r);}
 c("literal_parent_union",p.length===12&&w.length===8&&union.length===13&&overlaps.length===7&&overlaps.every(r=>r.equal)&&union.every((r,i)=>U.eq(r,ctx[i])),{parent_counts:[p.length,w.length],union:union.length,overlaps});
 c("whole_record_hashes",C.whole_parent_record_hashes.length===13&&C.whole_parent_record_hashes.every((r,i)=>r.module===ctx[i].module&&r.record_sha256===U.sha256(U.canonical(ctx[i]))&&pin(r.source,ctx[i].pin)),C.whole_parent_record_hashes);
 c("seven_exact_overlap_records",C.overlaps.length===7&&C.overlaps.every(r=>overlaps.some(x=>x.module===r.module&&x.equal)&&r.record_sha256===U.sha256(U.canonical(m.get(r.module)))),C.overlaps);
 const edges=[],external=[];let importsGood=true;
 for(const r of ctx){const imports=[...r.complete_text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);importsGood=importsGood&&U.eq(imports,r.direct_imports);for(const to of imports)(m.has(to)?edges:external).push({from:r.module,to});}
 c("all_literal_imports_and_edges",importsGood&&U.eq(edges,D.literal_import_graph.edges)&&edges.length===19&&U.eq(external,D.literal_import_graph.external_edges)&&external.length===1&&external[0].to==="Std",D.literal_import_graph);
 const visited=new Set(),visit=n=>{if(visited.has(n))return;visited.add(n);for(const r of edges.filter(e=>e.from===n))visit(r.to);};visit(D.literal_import_graph.root);
 c("closed_reachable_topological_graph",visited.size===14&&U.eq(ctx.map(r=>r.module),D.literal_import_graph.nodes)&&edges.every(e=>ctx.findIndex(r=>r.module===e.to)<ctx.findIndex(r=>r.module===e.from)),{reachable:visited.size,nodes:14,edges:19});
 c("three_source_parts_exact",C.source_parts.length===3&&C.source_parts.map(x=>x.text).join("")===S&&pin(C.source,D.source)&&pin(C.audit,D.audit),{parts:C.source_parts.map(x=>({name:x.name,bytes:U.bytes(x.text)}))});
 const patch=C.coefficient_projection_precision,old=S.replace(patch.replacement,patch.old);
 c("single_prepublication_projection_inverse",one(S,patch.replacement)&&exact(old,patch.old_pin)&&old.replace(patch.old,patch.replacement)===S,{old:patch.old_pin,old_text:patch.old,new_text:patch.replacement});
 c("eight_imported_definitions",D.exact_imported_definitions.length===8&&D.exact_imported_definitions.every(x=>m.has(x.module)&&pin(m.get(x.module).pin,x.source)&&one(m.get(x.module).complete_text,x.complete_declaration)),D.exact_imported_definitions.map(x=>({name:x.name,module:x.module,source:x.source})));
 c("new_whole_parent_result",one(S,D.new_result_definition)&&/COneSevenEightTwoSixFourthData s r q x y LS LR LQ LX LY D E ∧\s+FourteenSevenSixteenFourthWidthData r q LR LQ 1 D E ∧\s+6 ≤ LS ∧ \(D = 0 → 8 ≤ LS ∧ 9 ≤ LR ∧ 9 ≤ LQ\)/.test(D.new_result_definition),{definition:D.new_result_definition});
 const args=[...api.complete_header.matchAll(/\(([^()]*)\)/g)].flatMap(x=>x[1].split(":")[0].trim().split(/\s+/));
 c("full13_source_header",D.public_interfaces.length===1&&api.explicit_inputs===13&&one(S,api.complete_header+" := by")&&U.eq(args,["s","r","q","x","y","LS","LR","LQ","LX","LY","D","E","data"])&&U.eq(args,api.ordered_inputs),{header:api.complete_header,args});
 const qualified="Direct196Nongrowth.COneSevenEightTwoSixDZeroWidth.COneSevenEightTwoSixDZeroWidthData";
 const auditHead=A.slice(A.indexOf("example")+7,A.indexOf(":=",A.indexOf("example"))).replace(qualified,"COneSevenEightTwoSixDZeroWidthData");
 c("full13_complete_audit_type",norm(auditHead)===norm(api.complete_header.slice(("theorem "+api.short_name).length)),{source:api.complete_header,audit:auditHead});
 c("audit_application_and_axioms",norm(A).includes(norm(api.ordered_application))&&one(A,api.qualified_axiom_query)&&(A.match(/^example\b/gm)||[]).length===1&&(A.match(/^#print axioms /gm)||[]).length===1,{application:api.ordered_application,query:api.qualified_axiom_query});
 const called=D.complete_called_public_interfaces[0],root=m.get(called.module);
 c("single_public_width_call",D.complete_called_public_interfaces.length===1&&one(root.complete_text,called.complete_source_header+" := by")&&one(S,"physical_fourteen_seven_sixteen_fourth_width r q LR LQ 1 D E fourthData"),{header:called.complete_source_header});
 c("same_parent_records_and_no_reproof",one(S,"have keepData := data")&&one(S,"have rootWidth :=")&&one(S,"exact ⟨keepData, rootWidth, baseS, stronger⟩")&&C.old_width_proof_repeated===false,{constructor:"keepData, rootWidth, baseS, stronger"});
 c("exact_width_projections",one(S,"have baseQ : 7 ≤ LQ := rootWidth.2.1")&&one(S,"have stepWidth : LR = LS + 1 := growing.2.1")&&S.includes("_haQ, sameWidth,")&&one(S,"have baseS : 6 ≤ LS := by omega"),{equalities:["LQ = LR","LR = LS + 1"],base:"LQ >= 7 implies LS >= 6"});
 c("D_zero_is_conclusion_guard",one(S,"have stronger : D = 0 → 8 ≤ LS ∧ 9 ≤ LR ∧ 9 ≤ LQ := by")&&one(S,"intro zeroD")&&!api.complete_header.includes("D = 0"),{caller_hypothesis_added:false});
 const rows=m.get("P196.Direct196Nongrowth.COneSevenEightTwoSixFourth").complete_text;
 c("four_rows_keep_exact_D_zero_coefficients",one(S,"rcases sourceRows with row | row | row | row")&&one(S,"⟨_, _, _, _, _, _, thirdTen, fourthNine, _, _, _⟩")&&(S.match(/have oneD := row\.1/g)||[]).length===3&&rows.includes("carry s 3 = 1 ∧ s 2 = 10 ∧ s 3 = 9"),{D_zero_coefficients:["s 2 = 10","s 3 = 9"]});
 c("width_six_fitted_reflection",one(S,"haS.2.2.2.1 3 (by omega)")&&one(S,"have reflectedIndex : LS - 1 - 3 = 2 := by omega")&&one(S,"rw [reflectedIndex] at reflection")&&6-1-3===2,{at_width:6,index:3,reflected_index:2,coefficients:[9,10]});
 c("width_six_equalities_explicit",one(S,"have thirdTen := coefficients.1")&&(S.match(/have fourthNine := coefficients\.2/g)||[]).length===2,{projection_count:3});
 c("width_seven_center_parity",one(S,"haS.2.2.2.2 3 (by omega) (by omega)")&&one(S,"rw [fourthNine] at center")&&7-1-3===3&&9%2===1,{at_width:7,index:3,parity:9%2});
 c("final_width_transport",one(S,"have eight : 8 ≤ LS := by omega")&&one(S,"exact ⟨eight, by omega, by omega⟩"),{conclusion:["LS >= 8","LR >= 9","LQ >= 9"]});
 c("strict_options_no_holes_or_new_choices",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&!/\bsorry\b|\badmit\b|^axiom\s|\bClassical\.choose\b|\bcanonical_exists\b|\bnative_decide\b|set_option max/gm.test(S)&&Object.values(D.actions).every(x=>x===0),D.actions);
 const fp=JSON.parse(I.fourthPeer.raw),wp=JSON.parse(I.widthPeer.raw);
 c("separate_genuine_parent_authorities",fp.all_checks_pass&&fp.check_count===35&&pin(fp.subject,I.fourth.pin)&&wp.all_checks_pass&&wp.independent_check_count===39&&pin(wp.subject,I.width.pin)&&pin(D.current_authorities.root_full8_width.pin,I.widthPeer.pin),{fourth:I.fourthPeer.pin,width:I.widthPeer.pin,current_historical_fourth_label:D.currentAuthorities?.C1_fourth_parent?.status||D.current_authorities?.C1_fourth_parent?.status});
 c("historical_pending_and_custody_not_promoted",D.native==="NOT_RUN"&&C.native==="NOT_RUN"&&C.new_caller_premises===0&&C.canonical_choices===0&&C.source_parent_mutations===0,{native:D.native,source_only:true,original_context_preserved:true});
 return {schema:"p196-independent-width-source-checks/v1",reviewer:"proof_inventory",author:"boundary_physical",subject:I.subject.pin,check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),blocking_findings:checks.filter(x=>!x.pass).map(x=>x.id),checks,native:"NOT_RUN"};
})
