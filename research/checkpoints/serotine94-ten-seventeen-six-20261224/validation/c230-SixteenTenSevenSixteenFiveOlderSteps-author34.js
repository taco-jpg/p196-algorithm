function validate(I,U) {
  const checks=[]; const add=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);};
  const eq=(a,b)=>U.canonical(a)===U.canonical(b);
  const pin=(text,p)=>U.git(text)===p.blob&&U.bytes(text)===p.bytes&&U.sha256(text)===p.sha256;
  const C=I.conservation,S=I.source,A=I.audit,P=I.parent,F=I.fit_donor;
  add("selected-source-pin",pin(S,C.source),C.source);
  add("unchanged-audit-pin",pin(A,C.audit),C.audit);
  add("complete-parent-donor-pin",pin(P.complete_text,P.pin),P.pin);
  add("separate-fit-donor-pin",pin(F.complete_text,F.pin),F.pin);
  add("eight-part-source-forward",C.source_construction.ordered_parts.map(x=>x.complete).join("")===S,8);
  add("every-source-part-integrity",C.source_construction.ordered_parts.every(x=>U.bytes(x.complete)===x.bytes&&U.sha256(x.complete)===x.sha256),8);
  add("seven-literal-private-copies",C.literal_private_reuse.copies.length===7&&C.literal_private_reuse.copies.every(x=>P.complete_text.slice(x.source_code_unit_start,x.source_code_unit_start+x.complete_text.length)===x.complete_text&&U.bytes(x.complete_text)===x.bytes&&U.sha256(x.complete_text)===x.sha256),7);
  add("fit-helper-literal",F.complete_text.slice(C.separate_fit_helper_reuse.complete.source_code_unit_start,C.separate_fit_helper_reuse.complete.source_code_unit_end)===C.separate_fit_helper_reuse.complete.complete_source,"source_fit_three");
  for(const t of C.transformations){
    let s=t.complete_before;
    add(t.name+"-whole-parent-body",P.complete_text.includes(t.complete_before),U.bytes(t.complete_before));
    for(const [a,b] of t.ordered_replacements){if(s.split(a).length!==2)throw Error(t.name+" unique forward");s=s.replace(a,b);}
    add(t.name+"-exact-forward",s===t.complete_after,t.ordered_replacements.length);
    for(const [a,b] of [...t.ordered_replacements].reverse()){if(s.split(b).length!==2)throw Error(t.name+" unique inverse");s=s.replace(b,a);}
    add(t.name+"-whole-inverse",s===t.complete_before,U.bytes(s));
  }
  add("one-review-correction",I.initial_source.split(C.source_review_correction.from).length===2&&I.initial_source.replace(C.source_review_correction.from,C.source_review_correction.to)===S&&pin(I.initial_source,C.source_review_correction.baseline),"variable inequality decide -> omega");
  add("public-interface-full25",I.interfaces.length===1&&I.interfaces[0].explicit_inputs===25&&I.interfaces[0].name==="Direct196Nongrowth.SixteenTenSevenSixteenFiveOlderSteps.physical_five_older_steps_sixteen_ten_seven_sixteen",I.interfaces.map(x=>({name:x.name,inputs:x.explicit_inputs})));
  add("audit-complete-preserved",A===C.audit_construction.complete&&eq(I.interfaces,C.audit_construction.interfaces),"complete audit and parser record");
  add("audit-qualified-axiom-query",A.includes("#print axioms "+I.interfaces[0].name),"qualified public theorem");
  add("no-holes-or-custom-axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(S+"\n"+A),"source and audit");
  add("strict-source-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&A.includes("set_option autoImplicit false")&&A.includes("set_option Elab.async false"),"literal");
  const ctx=C.literal_context,g=C.literal_import_graph;
  add("five-context-nodes",ctx.length===5&&new Set(ctx.map(x=>x.module)).size===5&&eq(g.nodes,ctx.map(x=>x.module)),g.nodes);
  add("whole-context-integrity",ctx.every(x=>pin(x.complete_text,x.pin)),ctx.map(x=>x.pin.blob));
  add("literal-import-five-edges",g.edges.length===5&&eq(g.edges,ctx.flatMap(x=>[...x.complete_text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]).filter(y=>y!=="Std").map(y=>({from:x.module,to:y})))),"five project edges");
  add("topological-context",g.edges.every(x=>g.nodes.indexOf(x.to)>=0&&g.nodes.indexOf(x.to)<g.nodes.indexOf(x.from)),"all project imports precede consumers");
  add("three-original-descriptors-literal",eq(C.original_dependency_reuse,I.original_descriptors)&&eq(C.exact_original_source_object_bindings,I.original_bindings)&&C.preserved_original_provider_rows===3,3);
  add("imported-public-definitions-literal",C.whole_imported_public_definitions.length===2&&C.whole_imported_public_definitions.every(x=>P.complete_text.slice(x.source_code_unit_start,x.source_code_unit_start+x.complete_text.length)===x.complete_text&&U.bytes(x.complete_text)===x.bytes&&U.sha256(x.complete_text)===x.sha256),["FirstThreeCarryPorts","NongrowingThreeData"]);
  add("nine-called-public-headers-literal",I.apis.length===9&&I.apis.every(x=>{const r=ctx.find(y=>y.module===x.source_module);return r&&r.complete_text.slice(x.source_code_unit_start,x.source_code_unit_start+x.complete_header.length)===x.complete_header&&U.bytes(x.complete_header)===x.header_bytes&&U.sha256(x.complete_header)===x.header_sha256;}),I.apis.map(x=>x.name));
  add("same-five-maps-retained",S.includes("⟨haE, haF, haG, haH, haI, ec, fe, gf, hg, ih, bit, prefixData,")&&S.includes("PhysicalStep i h LI LH ∧ B ≤ 1 ∧ Prefix c LC 16 10 (7 + 9 * B)"),"whole conclusion");
  add("derived-width-three-parity",S.includes("have fitE : 4 ≤ LE := by")&&S.includes("have centerEven := haE.2.2.2.2 1")&&S.includes("have fitC : 4 ≤ LC := by omega"),"e.second=5 excludes width3");
  add("five-correlated-rows",["8 5 (3 + 5 * B) 0 0 0 0 0 (1 - B)","4 2 (11 + 3 * B) 0 0 1 0 1 (1 - B)","2 1 (5 + 2 * B) 0 0 0 0 0 (1 - B)","1 0 (12 + B) 0 0 1 0 1 1","Prefix p L 10 9 (2 + B)"].every(x=>S.includes(x)),"same B in every row");
  add("final-reflected-third-remains-free",S.includes("carry p (L - 3) ≤ 1"),"bounded, not fixed");
  add("twelve-local-row-records",I.local_rows.length===12&&I.local_rows.every(x=>x.law_checks.every(Boolean)&&x.occurrence_claim===false),12);
  add("two-parameter-cases-kept",[0,1].every(B=>I.local_rows.filter(x=>x.B===B).length===6),"B0 and B1");
  add("native-and-reference-boundary",C.scope.native_acceptance===false&&C.scope.reference_mutation===false&&C.scope.global_occurrence_claim===false,"no native acceptance");
  return {status:"AUTHOR_SOURCE_CONSTRUCTION_CHECKS_ONLY",check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),checks,native:"NOT_RUN"};
}