function cataloguePeer(I,H){
 const checks=[],c=(id,ok)=>checks.push({id,pass:!!ok}),eq=H.equal;
 const api=I.api,source=I.source,driver=I.driver,ns=api.subject.namespace;
 for(const [name,raw,pin]of I.whole_blobs)c("wholepin:"+name,eq(H.textPin(raw),pin));
 c("module_namespace_distinct",api.subject.module==="P196.CarrySwitchMaximalCatalogue"&&ns==="N152CarrySeparation.CarrySwitchMaximalCatalogue");
 c("subject_source",api.subject.source_text===source&&eq(H.textPin(source),api.subject.source));
 c("driver_source",api.driver.source_text===driver&&eq(H.textPin(driver),api.driver.source));
 c("source_import",eq(source.split("\n").filter(l=>l.startsWith("import ")),["import P196.CarrySwitchCofinalMaximal"]));
 c("driver_import",eq(driver.split("\n").filter(l=>l.startsWith("import ")),["import P196.CarrySwitchMaximalCatalogue"]));
 c("namespace_open_close",source.includes("\nnamespace "+ns+"\n")&&source.trimEnd().endsWith("end "+ns));
 c("five_declarations",api.own_declarations.length===5&&[...source.matchAll(/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9]*/gm)].length===5);
 c("private_two",api.own_declarations.filter(d=>d.visibility==="private").length===2);
 c("public_three",api.public_types.length===3&&api.driver.public_type_count===3);
 c("no_extra_commands",eq(source.split("\n").filter(l=>l.startsWith("#")),api.ordered_audits.map(x=>"#print axioms "+x.slice(ns.length+1))));
 c("no_proof_bypass",!/^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide|unsafe)\b|^\s*#eval/m.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 c("driver_no_bypass",!/^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide|unsafe)\b|^\s*#eval/m.test(driver));
 c("source_limits",eq(source.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"]));
 c("driver_limits",eq(driver.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false"]));
 for(const d of api.own_declarations){
  c("declaration_extent:"+d.name,source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  c("header_pin:"+d.name,eq(H.textPin(d.full_header),d.header_identity));
  c("declaration_pin:"+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));
  c("header_present:"+d.name,d.full_declaration.startsWith(d.full_header));
  c("own_name:"+d.name,d.qualified_name===ns+"."+d.name&&d.module===api.subject.module);
 }
 const pub=api.own_declarations.filter(d=>d.visibility==="public");
 for(const [i,t]of api.public_types.entries()){
  c("type_order:"+i,t.declaration===pub[i].qualified_name);
  c("complete_type:"+i,t.full_header===pub[i].full_header&&t.full_type===pub[i].full_type);
  c("complete_example:"+i,driver.includes(t.example)&&driver.split(t.example).length===2);
  c("example_call:"+i,t.example.includes("exact "+t.declaration+" "+t.explicit_arguments.join(" ")));
  c("no_private_driver:"+i,!t.example.includes(ns+".masks")&&!t.example.includes(ns+".mem_masks"));
 }
 c("source_audits",eq(source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>ns+"."+l.slice(14)),api.ordered_audits));
 c("driver_audits",eq(driver.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),api.ordered_audits));
 c("driver_api_audits",eq(api.driver.ordered_audits,api.ordered_audits));
 c("three_examples",[...driver.matchAll(/^example\b/gm)].length===3);
 c("two_full_providers",api.complete_source_closure.length===2);
 let seen=new Set(["Std"]);
 for(const [i,p]of api.complete_source_closure.entries()){
  const raw=I.providers[i],r=I.cache_subset[i];
  c("provider_whole:"+i,raw===p.source_text&&eq(H.textPin(raw),p.source));
  c("provider_source_object:"+i,eq(r.source,p.source)&&eq(r.object,p.object)&&r.module===p.module);
  c("provider_scope:"+i,eq(r.origin,p.original_scope)&&r.origin.no_compile===true&&r.origin.no_replay===true&&r.origin.full_public_type_audits_granted===0);
  c("provider_imports:"+i,eq(p.imports,r.imports)&&eq(raw.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).split(/\s+/)),p.imports));
  c("provider_topology:"+i,p.imports.every(x=>seen.has(x))&&!seen.has(p.module));seen.add(p.module);
  c("provider_native_scope:"+i,r.origin.literal_recorded_status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.origin.verification_scope==="PUBLIC_THEOREM_AUDITS");
 }
 c("own_import_closed",seen.has("P196.CarrySwitchCofinalMaximal"));
 c("three_module_cone",api.counts.whole_closure_modules===3&&api.counts.provider_modules===2);
 c("six_direct_contracts",api.direct_defining_contracts.length===6);
 for(const q of api.direct_defining_contracts){
  const p=api.complete_source_closure.find(p=>p.module===q.module);
  c("contract_source:"+q.name,!!p&&eq(p.source,q.source));
  c("contract_extent:"+q.name,!!p&&p.source_text.slice(q.source_start_utf16,q.source_end_utf16)===q.full_declaration);
  c("contract_header:"+q.name,eq(H.textPin(q.full_header),q.header_identity));
  c("contract_body:"+q.name,eq(H.textPin(q.full_declaration),q.declaration_identity));
  c("contract_type:"+q.name,q.full_declaration.startsWith(q.full_header)&&q.full_type.length>0);
 }
 const parent=api.direct_defining_contracts.find(q=>q.name==="maximal_profiles_finite");
 c("exact_parent_call",source.includes("maximal_profiles_finite R x p hDown hp")&&parent.full_header.includes("Profile R x q → Extends p q → q ∈ profiles"));
 c("same_mask_extension",source.includes("exact (hqMask i).mpr ((hMask i).mp hpi)")&&source.includes("apply hProfiles q hq.1"));
 c("empty_mask_branch",source.includes("refine ⟨[], ?_⟩")&&source.includes("False.elim (hSome ⟨q, hq, hqMask⟩)"));
 c("all_masks_union",source.includes("(masks d).flatMap box")&&source.includes("⟨m, mem_masks d m, hqBox⟩"));
 c("exact_dependent_control",source.includes("Sigma.mk a p")&&source.includes("⟨a, ha, List.mem_map.mpr"));
 c("exact_filter_both_directions",source.includes("of_decide_eq_true (List.mem_filter.mp hMem).2")&&source.includes("⟨hAll c.1 hc.1 c.2 hc.2, decide_eq_true hc⟩"));
 c("no_operational_claim",api.scope.not_proved.includes("Physical successor map")&&api.scope.not_proved.includes("P196"));
 c("no_new_type_credit",api.qualification_authority.external_public_type_credit_added===0);
 c("uncompiled",api.status==="COMPLETE_SOURCE_UNCOMPILED"&&Object.values(api.execution).every(x=>x===0));
 c("index_counts",eq(I.index.counts,api.counts));
 c("index_pins",eq(I.index.source,api.subject.source)&&eq(I.index.driver,api.driver.source));
 c("handoff_counts",eq(I.handoff.counts,api.counts)&&I.handoff.no_native_entry===true);
 c("map_count",I.map.entries.length===I.map.count&&I.map.count===7);
 c("map_unique",new Set(I.map.entries.map(e=>e.path)).size===I.map.count);
 for(const e of I.map.entries){c("map_identity:"+e.path,e.sha===e.pin.git_blob&&e.mode==="100644"&&e.type==="blob"&&I.whole_blobs.some(([,raw,pin])=>eq(pin,e.pin)&&eq(H.textPin(raw),pin)))}
 return {schema:"P196_MAXIMAL_CATALOGUE_DISTINCT_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),source_invocations:0,provider_invocations:0,imported_type_invocations:0};
}
