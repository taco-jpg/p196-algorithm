function checkEvenStock(H,api,sourceMap,base,overlay,inverse){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 const own=api.subject, ds=api.own_declarations, driver=api.public_type_audit;
 add("source.hash",H.equal(H.textPin(own.source_text),own.source));
 add("source.declaration_count",ds.length===11);
 add("source.public_count",ds.filter(d=>d.modifier!=="private").length===11);
 add("source.theorem_count",ds.filter(d=>d.kind==="theorem").length===9);
 add("source.no_admission",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(own.source_text.replace(/^#print axioms .*$/gm,"")));
 add("source.only_parent_import",H.equal(own.imports,["P196.OriginalArithmeticGuard.OddTwoStepNormalForm"]));
 add("source.literal_import",own.source_text.startsWith("import "+own.imports[0]+"\n"));
 for(const [i,d]of ds.entries()){
  add("own."+i+".slice",own.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add("own."+i+".source",H.equal(d.source,own.source));
  add("own."+i+".header_hash",H.equal(H.textPin(d.full_header),d.header_identity));
  add("own."+i+".body_hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  add("own."+i+".header_prefix",d.full_declaration.startsWith(d.full_header));
 }
 add("driver.hash",H.equal(H.textPin(driver.source_text),driver.source));
 add("driver.count",driver.examples.length===11&&(driver.source_text.match(/^example\b/gm)||[]).length===11);
 add("driver.namespace",driver.source_text.includes("namespace "+own.module+"\n"));
 add("driver.noncomputable",driver.source_text.includes("noncomputable section\n"));
 add("driver.import",driver.source_text.startsWith("import "+own.module+"\n"));
 for(const [i,x]of driver.examples.entries()){
  add("driver."+i+".qualified_name",x.qualified_name===ds[i].qualified_name);
  add("driver."+i+".source_header",x.source_header===ds[i].full_header);
  add("driver."+i+".exact_example",driver.source_text.includes(x.driver_header+" :=\n  "+x.application+"\n"));
 }
 const sourceAudits=[...own.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 const driverAudits=[...driver.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 add("audits.count",api.ordered_audits.length===9&&sourceAudits.length===9&&driverAudits.length===9);
 for(const [i,a]of api.ordered_audits.entries()){
  add("audit."+i+".source_command",a.command==="#print axioms "+sourceAudits[i]);
  add("audit."+i+".qualified",a.qualified_name===own.module+"."+sourceAudits[i]);
  add("audit."+i+".driver",driverAudits[i]===a.qualified_name);
  add("audit."+i+".output",a.expected_output===a.qualified_name);
 }
 add("contracts.count",api.direct_defining_contracts.length===27);
 for(const [i,d]of api.direct_defining_contracts.entries()){
  const u=sourceMap[d.module];add("contract."+i+".module",!!u);
  add("contract."+i+".source",!!u&&H.equal(u.source,d.source));
  add("contract."+i+".slice",!!u&&u.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add("contract."+i+".header",H.equal(H.textPin(d.full_header),d.header_identity));
  add("contract."+i+".body",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
 }
 const all=[...base.modules,own],mods=new Set(all.map(u=>u.module));
 add("closure.count",all.length===26&&mods.size===26);
 add("closure.pending_one",api.current_pending_prerequisites.length===1&&api.current_pending_prerequisites[0].module===own.imports[0]);
 add("closure.accepted24",api.current_provider_catalogue.length===24);
 add("closure.partition",24+1+1===mods.size);
 for(const [i,u]of all.entries()){
  add("module."+i+".hash",H.equal(H.textPin(u.source_text),u.source));
  add("module."+i+".topology",api.graph.topological_order.includes(u.module));
  if(u.module!==own.module)add("module."+i+".immutable_parent",H.equal(u.source,sourceMap[u.module]?.source)&&u.source_text===sourceMap[u.module]?.source_text);
 }
 for(const [i,p]of api.current_provider_catalogue.entries()){
  add("provider."+i+".source",H.equal(p.source,sourceMap[p.module]?.source));
  add("provider."+i+".object",typeof p.object?.git_blob==="string"&&p.object.git_blob.length===40&&p.object.bytes>0&&p.object.sha256.length===64);
  add("provider."+i+".outcome",p.status.startsWith("PASS")||(p.status==="ACTUAL_PASS_ORIGINAL_GUARD8"&&overlay.actual_guard8_outcomes.some(x=>x.module===p.module&&x.status==="PASS"&&x.usable_fresh_object===true&&x.original.status==="PASS"&&x.original.exit_code===0&&x.imported_type_audit.status==="PASS"&&H.equal(x.source,p.source)&&H.equal(x.original.candidate_object,p.object))));
  add("provider."+i+".overlay",overlay.accepted_providers.some(x=>x.module===p.module&&H.equal(x,p)));
 }
 const edges=all.flatMap(u=>(u.source_text.match(/^import .+$/gm)||[]).map(l=>[u.module,l.slice(7).trim()]));
 const project=edges.filter(e=>e[1].startsWith("P196.")),sdk=edges.filter(e=>!e[1].startsWith("P196."));
 const sorted=x=>x.map(e=>JSON.stringify(e)).sort();
 add("graph.project_count",project.length===34&&api.graph.project_edges.length===34);
 add("graph.sdk_count",sdk.length===1&&api.graph.sdk_edges.length===1);
 add("graph.project_exact",H.equal(sorted(project),sorted(api.graph.project_edges)));
 add("graph.sdk_exact",H.equal(sorted(sdk),sorted(api.graph.sdk_edges)));
 for(const [i,[a,b]]of api.graph.project_edges.entries()){
  add("graph."+i+".closed",mods.has(a)&&mods.has(b));
  add("graph."+i+".ordered",api.graph.topological_order.indexOf(b)<api.graph.topological_order.indexOf(a));
 }
 add("graph.no_open",api.graph.missing.length===0&&api.graph.cycles.length===0);
 add("inverse.whole",H.equal(inverse.after.source,own.source)&&inverse.after.source_text===own.source_text);
 add("inverse.addition",inverse.before.absent===true&&inverse.forward.length===1&&inverse.reverse.length===1);
 add("inverse.forward",inverse.forward[0].content===own.source_text&&H.equal(inverse.forward[0].identity,own.source));
 add("inverse.reverse",H.equal(inverse.reverse[0].expected,own.source)&&inverse.reverse[0].operation==="remove_exact_file");
 const profile=ds.find(d=>d.name==="profile_all_parity").full_declaration;
 add("same_history.odd_parent_reused",profile.includes("(odd_transition_cases q L m p ho).2"));
 add("same_history.even_parent_reused",ds.find(d=>d.name==="profile_even_growing_lower").full_declaration.includes("p.prior.even_caps hn"));
 add("same_history.profile_retained",ds.find(d=>d.name==="closed_safe_guarded_two_step_odd_all_parity").full_declaration.includes("exact ⟨p, profile_all_parity q L m p⟩"));
 add("same_history.provenance_retained",ds.find(d=>d.name==="provenance_all_parity").full_declaration.includes("⟨old, profile_all_parity (columns w) (width w) m old.first_edge⟩"));
 const normal=ds.find(d=>d.name==="original_all_parity_two_step_normal_form").full_declaration;
 add("same_history.normal_form_reused",normal.includes("original_odd_two_step_normal_form M hc hs hseed"));
 add("same_history.exact_witness",normal.includes("obtain ⟨w, old⟩ := hentry v m hv hshape")&&normal.includes("exact ⟨w, provenance_all_parity M v m w old⟩"));
 add("scope.pending",api.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_FIXED_GUARD9");
 add("scope.no_execution",api.source_execution===0&&api.provider_replay===0&&api.ref_actions===0);
 return {schema:"P196_ORIGINAL_ALL_PARITY_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),source_execution:0,finite_enumeration:0,provider_replay:0};
}