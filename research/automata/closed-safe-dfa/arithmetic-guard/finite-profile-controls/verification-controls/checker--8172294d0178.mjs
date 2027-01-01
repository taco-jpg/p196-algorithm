export default async function(readText,textPin,canonical,pins){
 const checks=[];const ck=(topic,condition,detail={})=>checks.push({topic,pass:!!condition,...detail});const texts={};
 for(const[k,p]of Object.entries(pins)){const s=await readText(p);texts[k]=s;const h=textPin(s);ck("exact_input_"+k,h.git_blob===p.git_blob&&h.sha256===p.sha256&&h.bytes===p.bytes,{pin:p});}
 const source=texts.source,driver=texts.driver,types=JSON.parse(texts.types),contracts=JSON.parse(texts.contracts),closure=JSON.parse(texts.closure),inverse=JSON.parse(texts.inverse),pool=JSON.parse(texts.current54),coord=JSON.parse(texts.coordination);
 ck("ownership_reservation",coord.comment_id===8272658334&&coord.status==="POSTED_AND_EXACT_READBACK");
 ck("source_module",/^import P196\.CarrySwitchOriginalPeriodicFamily\n/.test(source));
 ck("own_source_pin",types.subject.source.git_blob===pins.source.git_blob);
 ck("own_driver_pin",types.subject.driver.git_blob===pins.driver.git_blob);
 ck("five_declarations",types.own_declarations.length===5);
 ck("three_public_types",types.public_types.length===3);
 ck("two_ordered_audits",types.ordered_audits.length===2);
 const declBy=new Map(types.own_declarations.map(x=>[x.name,x]));
 for(const d of types.own_declarations){
  ck("declaration_slice_"+d.name,source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("header_slice_"+d.name,source.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
  ck("header_identity_"+d.name,canonical(textPin(d.full_header))===canonical(d.header_identity));
  ck("declaration_identity_"+d.name,canonical(textPin(d.full_declaration))===canonical(d.declaration_identity));
  ck("current_declaration_owner_"+d.name,d.source.git_blob===pins.source.git_blob&&d.qualified_name===types.subject.namespace+"."+d.name);
 }
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const t of types.public_types){
  const d=types.own_declarations[t.api_declaration_locator[1]];
  ck("type_owner_"+t.name,t.source.git_blob===pins.source.git_blob&&t.driver.git_blob===pins.driver.git_blob);
  ck("type_header_"+t.name,t.full_header===d.full_header&&t.full_type===d.full_type);
  ck("example_slice_"+t.name,driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
  ck("full_type_binding_"+t.name,norm(t.full_header.replace(/^(?:def|theorem)\s+\w+/,"example"))===norm(t.full_imported_example.split(":=")[0]));
  ck("example_identity_"+t.name,canonical(textPin(t.full_imported_example))===canonical(t.example_identity));
  ck("qualified_imported_application_"+t.name,t.full_imported_example.includes(t.qualified_name));
  ck("unrestricted_profile_scope_"+t.name,!/\bGreatestActual\b|\bhRank\b|\bhPhysical\b/.test(t.full_header));
 }
 const sa=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>types.subject.namespace+"."+x[1]);
 const da=[...driver.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ck("source_audit_order",canonical(sa)===canonical(types.ordered_audits));ck("driver_audit_order",canonical(da)===canonical(types.ordered_audits));
 const owners=new Map();for(const o of contracts.owners){const s=await readText(o.source);owners.set(o.module,s);const p=textPin(s);ck("whole_contract_owner_"+o.module,p.git_blob===o.source.git_blob&&p.sha256===o.source.sha256&&p.bytes===o.source.bytes);}
 for(const c of contracts.contracts){const s=owners.get(c.module);ck("contract_slice_"+c.qualified_name,s.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck("contract_identity_"+c.qualified_name,canonical(textPin(c.full_declaration))===canonical(c.declaration_identity));}
 for(const name of ["run_labels_bounded","original_center_bounds"]){const c=contracts.contracts.find(x=>x.module==="P196.CarrySwitchOriginalPeriodicFamily"&&x.name===name);ck("literal_private_copy_"+name,declBy.get(name).full_declaration===c.full_declaration);}
 const local=contracts.local_membership_derivation;const donor=owners.get("P196.CarrySwitchOriginalPeriodicFamily");ck("whole_local_membership_donor",donor.slice(local.source_start_utf16,local.source_end_utf16)===local.full_text);
 const expected=local.full_text.split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n").trimEnd();
 const actual=declBy.get("actual_profile_control_mem").full_declaration.split("  unfold actualProfileControls\n")[1];
 ck("literal_lifted_membership_body",actual===expected);
 ck("same_catalogue_definition",declBy.get("actualProfileControls").full_declaration.includes("(labelPatterns 19 (78*(6*B+5)+1)).flatMap\n    (fun pattern => (labelPatterns 19 1).map (fun center => (pattern,center)))"));
 ck("universal_list_wrapper",declBy.get("actual_profiles_finite_controls").full_declaration.endsWith("  exact ⟨actualProfileControls B,\n    fun c hc => actual_profile_control_mem q L B threshold ha hLow c hc⟩"));
 const pby=new Map(pool.providers.map(x=>[x.module,x]));const cby=new Map(closure.providers.map(x=>[x.module,x]));
 ck("current54_count",pool.providers.length===54);ck("necessary35_count",closure.providers.length===35);ck("no_pending_provider",closure.counts.pending_providers===0);ck("own_not_compiled",closure.subject.status==="SOURCE_ONLY_UNCOMPILED"&&closure.subject.object===null);
 for(const r of closure.providers){
  ck("exact_current_provider_"+r.module,canonical(r)===canonical(pby.get(r.module)));
  for(const imp of r.imports??[])ck("closed_import_"+r.module+"_"+imp,imp==="Std"||cby.has(imp));
 }
 const derived=[];for(const r of closure.providers)for(const imp of r.imports??[])if(imp!=="Std")derived.push({from:r.module,to:imp});derived.push({from:closure.subject.module,to:"P196.CarrySwitchOriginalPeriodicFamily"});
 ck("complete_edge_array",canonical(derived)===canonical(closure.edges));ck("47_edges",closure.edges.length===47);
 ck("actual32_authority",closure.authority.actual32_adoption.git_blob==="295c5232332309764bf13e666f6d58a4bcf4af63");ck("actual953_context",closure.authority.current953.git_blob==="18221d2962f399b9e5598dc29cd165975c8a6c50");
 for(const d of inverse.documents){let s=d.before;for(const e of d.edits){ck("forward_region_"+d.name,s.slice(e.start,e.start+e.before.length)===e.before);s=s.slice(0,e.start)+e.after+s.slice(e.start+e.before.length);}ck("whole_forward_"+d.name,s===d.after);for(const e of [...d.edits].reverse())s=s.slice(0,e.start)+e.before+s.slice(e.start+e.after.length);ck("whole_reverse_"+d.name,s===d.before);ck("whole_subject_"+d.name,d.after===texts[d.name]);}
 ck("no_execution_claim",types.execution.source===0&&types.execution.driver===0&&closure.execution.native===0);
 return{schema:"P196_FINITE_CONTROL_STATIC_CHECK_RESULTS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{static_text_checks:1,lean:0,driver:0,provider:0,native:0,original_endpoints:0}};
};
