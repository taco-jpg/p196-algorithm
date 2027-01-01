async function reviewOriginalPhysicalPeriodicity(input, readText, textPin) {
  const checks = [];
  const canon = v => v === null || typeof v !== "object" ? JSON.stringify(v)
    : Array.isArray(v) ? "["+v.map(canon).join(",")+"]"
    : "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const same=(a,b)=>canon(a)===canon(b);
  const pin=p=>p&&({git_blob:p.git_blob||p.sha,bytes:p.bytes,sha256:p.sha256});
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(pass||detail===undefined?{}:{detail})});
  const raws=new Map(), docs=new Map();
  async function raw(p) {
    const q=pin(p); if(raws.has(q.git_blob)) return raws.get(q.git_blob);
    const t=await readText(q.git_blob);
    check("input.identity."+q.git_blob,same(textPin(t),q));
    raws.set(q.git_blob,t); return t;
  }
  async function doc(p) { const q=pin(p); if(docs.has(q.git_blob))return docs.get(q.git_blob);
    const d=JSON.parse(await raw(q));docs.set(q.git_blob,d);return d; }
  const at=(o,path)=>(path||[]).reduce((x,k)=>x[k],o);
  async function ref(r) { return at(await doc(r.document),r.path); }
  const source=await raw(input.source),driver=await raw(input.driver);
  const api=await doc(input.api),closure=await doc(input.closure),contracts=await doc(input.contracts);
  const inverse=await doc(input.addition_inverse),index=await doc(input.index);
  const map=await doc(input.map),append=await doc(input.append),handoff=await doc(input.handoff);
  const physical=await doc(input.physical_api),common=await doc(input.common_api),periodic=await doc(input.periodic_api);
  const physicalPeer=await doc(input.physical_peer);
  const ns="N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity";
  const module="P196.CarrySwitchOriginalPhysicalPeriodicity";
  const names=["profileSuccessor","actual_edge_successor","actual_edge_rank_nonincrease",
    "original_periodic_profile_family","original_periodic_common_window_family","original_common_window_witness"];
  const norm=s=>s.replace(/P196\.OriginalArithmeticGuard\.FinitePredecessorCoverage\.iterate/g,"iterate").replace(/\s+/g,"");
  const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  const examples=[...driver.matchAll(/^example\b[\s\S]*?(?=\nexample\b|\n#print\b|\nend\s*$)/gm)].map(m=>m[0].trim());
  const sourceNames=[...source.matchAll(/^(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  check("subject.exact_source",same(api.subject.source,pin(input.source))&&api.subject.full_source===source);
  check("subject.module_namespace",api.subject.module===module&&api.subject.namespace===ns);
  check("subject.six_complete_declarations",same(sourceNames,names)&&api.own_declarations.length===6);
  check("subject.public_rows_identical",same(api.own_declarations,api.public_types));
  check("subject.public_order",same(api.public_type_order,names.map(n=>ns+"."+n)));
  check("subject.imports",same(imports(source),["P196.CarrySwitchOriginalCommonWindow","P196.CarrySwitchOriginalProfileSuccessor"])&&same(api.imports,imports(source)));
  check("subject.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
  check("subject.no_bypass",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b|#eval/.test(source+"\n"+driver));
  check("driver.exact_source",same(api.complete_public_type_driver.source,pin(input.driver))&&api.complete_public_type_driver.full_source===driver);
  check("driver.scope",same(imports(driver),[module])&&driver.includes("noncomputable section")&&/\nend\s*$/.test(driver));
  check("driver.six_examples",examples.length===6);
  function fullType(h) {
    const rest=h.replace(/^(?:def|theorem)\s+[A-Za-z0-9_]+\s*/,"");
    let depth=0,i=0;
    for(;i<rest.length;i++){const c=rest[i];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0)break;}
    if(i===rest.length)throw Error("No outer result separator");
    const binders=rest.slice(0,i).trim(),result=rest.slice(i+1).trim();
    return binders?"∀ "+binders+",\n    "+result:result;
  }
  for(let i=0;i<6;i++){
    const r=api.own_declarations[i],label="own."+names[i];
    check(label+".name_kind",r.name===names[i]&&r.qualified_name===ns+"."+names[i]&&r.kind===(i===0?"def":"theorem"));
    check(label+".owner",same(pin(r.source),pin(input.source))&&r.module===module&&r.namespace===ns);
    check(label+".source_extent",source.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    check(label+".full_header",r.full_declaration.slice(0,r.full_declaration.indexOf(":=")).trimEnd()===r.full_header);
    check(label+".identities",same(textPin(r.full_header),r.header_identity)&&same(textPin(r.full_declaration),r.declaration_identity));
    check(label+".full_type",norm(fullType(r.full_header))===norm(r.full_type));
    check(label+".driver_extent",driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.imported_example&&examples[i]===r.imported_example);
    check(label+".imported_full_example",norm(r.imported_example)===norm("example : "+fullType(r.full_header)+" :=\n  "+ns+"."+r.name));
    check(label+".example_identity",same(textPin(r.imported_example),r.imported_example_identity));
  }
  check("audits.source_order",same(audits(source),names.slice(1)));
  check("audits.driver_order",same(audits(driver),names.slice(1).map(n=>ns+"."+n)));
  check("audits.api_order",same(api.ordered_audits,names.slice(1).map(n=>({literal_source_label:n,expected_declaration:ns+"."+n}))));
  const typePacket=await doc(index.public_types);
  check("types.packet_rows",same(typePacket.types,api.public_types)&&typePacket.count===6);
  check("types.packet_identity",same(typePacket.source,pin(input.source))&&same(typePacket.driver,pin(input.driver)));
  check("types.packet_audits",same(typePacket.audit_labels,audits(source))&&same(typePacket.audit_names,audits(driver)));
  const oldBlock=String.raw`    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)`;
  const triples=[
    ["original_periodic_profile_family","original_periodic_profile_family",periodic,"N152CarrySeparation.CarrySwitchOriginalPeriodicFamily"],
    ["original_periodic_common_window_family","original_periodic_common_window_family",common,"N152CarrySeparation.CarrySwitchOriginalCommonWindow"],
    ["original_common_window_witness","greatest_actual_common_window_witness",common,"N152CarrySeparation.CarrySwitchOriginalCommonWindow"]
  ];
  for(const [newName,oldName,parent,parentNs] of triples){
    const old=parent.own_declarations.find(x=>x.name===oldName),cur=api.own_declarations.find(x=>x.name===newName);
    check("wrapper."+newName+".old_three_premises",old.full_header.includes(oldBlock));
    const target=old.full_header.replace(oldBlock,"").replace("theorem "+oldName,"theorem "+newName).replace(/\bF\b/g,"profileSuccessor");
    check("wrapper."+newName+".entire_statement",norm(target)===norm(cur.full_header));
    check("wrapper."+newName+".retains_ha_hLow",cur.full_header.includes("(ha : FoldedDecimal.Admissible L q)")&&cur.full_header.includes("(hLow : ∀ t, threshold ≤ t →"));
    const expected="by\n  exact "+parentNs+"."+oldName+"\n    q L B threshold ha hLow profileSuccessor\n    (actual_edge_successor q L threshold ha)\n    (actual_edge_rank_nonincrease q L threshold ha)"+(newName==="original_common_window_witness"?" c hc t T H":"");
    check("wrapper."+newName+".exact_specialization_body",norm(cur.full_declaration.slice(cur.full_declaration.indexOf(":=")+2))===norm(expected));
  }
  check("definition.full_sigma",norm(api.own_declarations[0].full_declaration)===norm(
    "def profileSuccessor (c : Candidate) : Candidate := ⟨(targetPattern c.1.1 c.1.2 c.2,targetCenter c.1.1 c.1.2 c.2),targetProfile c.1.1 c.1.2 c.2⟩"));
  const eqBody=api.own_declarations[1].full_declaration;
  check("equality.same_joint_edge",eqBody.includes("change JointActualProfiles q L threshold sp sc tp tc p r at hEdge")&&eqBody.includes("joint_actual_target_is_successor q L threshold ha sp sc tp tc p r hEdge"));
  check("equality.dependent_pattern_center_transport",eqBody.includes("subst tp\n  subst tc")&&eqBody.includes("have hProfile : targetProfile sp sc p = r"));
  check("equality.every_coordinate",eqBody.includes("funext i")&&eqBody.includes("rw [← hMarks]")&&eqBody.includes("List.length_ofFn")&&eqBody.includes("using i.isLt")&&eqBody.includes("List.getElem_ofFn"));
  check("equality.fixed_sigma_congruence",eqBody.includes("fun profile : Fin (targetPattern sp sc p).length → Option Nat")&&eqBody.includes("⟨(targetPattern sp sc p,targetCenter sp sc p),profile⟩"));
  check("rank.exact_actual_supplier",norm(api.own_declarations[2].full_declaration.slice(api.own_declarations[2].full_declaration.indexOf(":=")+2))===norm("by\n  exact joint_actual_profiles_rank_nonincrease q L threshold ha\n    a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2 hEdge"));
  check("contracts.api_complete",same(api.direct_defining_contracts,contracts)&&contracts.project_contract_count===41&&contracts.project_contracts.length===41&&contracts.standard_contract_count===4&&contracts.standard_contracts.length===4);
  const ownerText=new Map(physical.full_project_owners.map(o=>[o.identity.git_blob,o.full_text]));
  ownerText.set(periodic.subject.source.git_blob,periodic.subject.full_source);
  ownerText.set(common.subject.source.git_blob,common.subject.source_text);
  for(const c of contracts.project_contracts){
    const inherited=await ref(c.inherited_reference);
    const baseRaw=ownerText.has(c.source.git_blob)?ownerText.get(c.source.git_blob):await raw(c.source);
    check("contract."+c.qualified_name+".owner_identity",same(textPin(baseRaw),pin(c.source)));
    check("contract."+c.qualified_name+".exact_extent",baseRaw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    check("contract."+c.qualified_name+".header_identity",c.full_declaration.startsWith(c.full_header)&&same(textPin(c.full_header),pin(c.header_identity)));
    check("contract."+c.qualified_name+".declaration_identity",same(textPin(c.full_declaration),pin(c.declaration_identity)));
    const inheritedText=inherited.full_declaration||inherited.exact_text;
    const suffix=inheritedText.startsWith(c.full_declaration)?inheritedText.slice(c.full_declaration.length):"NOT_A_PREFIX";
    const commentOnly=suffix.replace(/\/-[\s\S]*?-\//g,"").trim()==="";
    check("contract."+c.qualified_name+".inherited_complete_text",inheritedText.trim()===c.full_declaration.trim()||(c.extent_qualification==="FOLLOWING_OWNER_COMMENT_EXCLUDED_FROM_STANDALONE_DECLARATION_ONLY"&&commentOnly));
    check("contract."+c.qualified_name+".inherited_owner",same(pin(inherited.source||inherited.owner_identity),pin(c.source)));
    if(c.captured_excerpt_identity)check("contract."+c.qualified_name+".captured_excerpt",same(textPin(inheritedText),pin(c.captured_excerpt_identity)));
  }
  for(const c of contracts.standard_contracts){
    const r=await ref(c.inherited_reference),owner=await ref(c.owner_reference);
    check("standard."+c.name+".exact_inherited_contract",same(r,c)||same(r,Object.fromEntries(Object.entries(c).filter(([k])=>!["owner_reference","inherited_reference"].includes(k)))));
    check("standard."+c.name+".owner_hash",same(textPin(owner.full_text),pin(c.owner_identity)));
    check("standard."+c.name+".complete_contract_in_owner",owner.full_text.includes(c.exact_text));
  }
  check("closure.api_reference",same(api.complete_source_closure.document,pin(input.closure))&&same(api.complete_source_closure.counts,closure.counts)&&same(api.complete_source_closure.topological_order,closure.topological_order));
  check("closure.partition_counts",closure.modules.length===44&&closure.modules.filter(x=>x.object).length===33&&closure.pending_prerequisites.length===9&&closure.counts.additional_owner_reported_original_pass===1&&closure.counts.own_uncompiled===1);
  const byModule=new Map(closure.modules.map(x=>[x.module,x])),order=new Map(closure.topological_order.map((x,i)=>[x,i]));
  check("closure.unique_complete_order",byModule.size===44&&order.size===44&&closure.topological_order.every(x=>byModule.has(x))&&closure.root===module);
  let edges=0;const reached=new Set();
  function visit(m){if(reached.has(m))return;reached.add(m);for(const p of byModule.get(m).imports.filter(x=>x.startsWith("P196.")))visit(p);}
  for(const r of closure.modules){
    const deps=r.imports.filter(x=>x.startsWith("P196."));
    edges+=deps.length;
    check("closure."+r.module+".topological_imports",deps.every(p=>byModule.has(p)&&order.get(p)<order.get(r.module)));
    check("closure."+r.module+".zero_new_credit",r.new_native_or_full_type_credit===0);
    if(r.module===module){check("closure.own_pending",r.object===null&&same(r.source,pin(input.source))&&r.status==="SOURCE_ONLY_NOT_COMPILED");continue;}
    const origin=await ref(r.reference);
    check("closure."+r.module+".exact_source",same(pin(origin.source||origin.identity),pin(r.source)));
    check("closure."+r.module+".exact_object",same(pin(origin.object)||null,pin(r.object)||null));
    check("closure."+r.module+".original_status",origin.status===r.status&&r.original_qualification_scope_unchanged===true);
    check("closure."+r.module+".original_project_imports",same((origin.imports||[]).filter(x=>x.startsWith("P196.")),deps));
    if(r.supplemental_owner_reference){const p=await ref(r.supplemental_owner_reference);check("closure."+r.module+".second_parent_source",same(pin(p.source||p.identity),pin(r.source)));}
  }
  visit(module);
  check("closure.no_unused_or_missing_modules",reached.size===44&&edges===61);
  check("closure.exact_nine_pending",same(closure.pending_prerequisites.map(x=>x.module),closure.modules.filter(x=>x.module!==module&&!x.object&&x.module!=="P196.CarrySwitchRunNormalize").map(x=>x.module)));
  check("closure.reported_normalize_not_promoted",closure.owner_reported_original_pass.module==="P196.CarrySwitchRunNormalize"&&byModule.get("P196.CarrySwitchRunNormalize").object===null);
  check("closure.physical_peer_exact",closure.source_peer_bindings.physical_chain.review===input.physical_peer.git_blob&&physicalPeer.status==="CLOSED_UNCHANGED_SOURCE_API_ONLY_NOT_COMPILED"&&physicalPeer.unresolved_findings.length===0);
  check("closure.physical_five_pending",physicalPeer.native_preparation_frontier.fresh_sources.length===5&&physicalPeer.native_preparation_frontier.fresh_sources.every(p=>byModule.has(p.module)&&same(pin(p.identity),pin(byModule.get(p.module).source))&&byModule.get(p.module).object===null));
  for(const o of closure.overlap_checks)check("closure.overlap."+o.module,same(pin(o.old),pin(o.current))&&o.source_equal===true&&o.project_imports_equal===true);
  check("inverse.only_two_additions",inverse.operations.length===2&&inverse.operations.every(x=>x.before===null&&x.before_text===null));
  const afters=new Map([[input.source.git_blob,source],[input.driver.git_blob,driver]]);
  for(const o of inverse.operations){
    check("inverse."+o.path+".exact_added_bytes",afters.get(o.after.git_blob)===o.after_text&&same(textPin(o.after_text),pin(o.after)));
    check("inverse."+o.path+".research_only",o.path.startsWith(map.root+"/")&&o.path.endsWith(".lean.txt"));
  }
  check("delivery.map_and_append",map.count===13&&append.count===2&&map.entries.length===13&&append.entries.length===2&&same(pin(append.base_map),pin(input.map)));
  const all=[...map.entries,...append.entries];
  check("delivery.unique_safe_paths",new Set(all.map(x=>x.path)).size===15&&all.every(x=>x.path.startsWith(map.root+"/")&&!x.path.includes("ACTIVATE")&&!x.path.split("/").includes("..")));
  for(const x of all){
    const t=await raw(x);
    check("delivery."+x.path, x.sha===x.git_blob&&x.mode==="100644"&&x.type==="blob"&&same(textPin(t),pin(x)));
  }
  for(const [k,p] of [["source",input.source],["driver",input.driver],["api",input.api],["complete_reference_closure",input.closure],["direct_contracts",input.contracts],["source_addition_inverse",input.addition_inverse]])
    check("index."+k,same(pin(index[k]),pin(p)));
  check("handoff.core_pins",same(handoff.source,pin(input.source))&&same(handoff.driver,pin(input.driver))&&same(handoff.api,pin(input.api))&&same(handoff.map,pin(input.map))&&same(handoff.index,pin(input.index)));
  check("execution.all_zero",Object.values(api.execution).every(v=>v===0)&&Object.values(index.execution).every(v=>v===0)&&Object.values(handoff.execution).every(v=>v===0));
  check("scope.no_native_acceptance",index.qualification.compiled===false&&index.qualification.guard22_unchanged===true&&index.qualification.whole_row_recurrence===false&&index.qualification.unconditional_P196===false);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"P196_ORIGINAL_PHYSICAL_PERIODICITY_FRONTIER_CHECKS_V1",status:failures.length?"FINDINGS":"PASS",comparisons:checks.length,failures,checks,execution:{source:0,driver:0,provider:0,native:0,endpoint:0,archive:0,ref:0},scope:"Immutable UTF-8 identity, whole public type, exact wrapper specialization, inherited contract/custody, addition inverse and complete author delivery checks; no Lean evaluation."};
}
