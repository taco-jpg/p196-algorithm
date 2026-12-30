function checkNextBaseTransport(ctx,H){
 const checks=[];const add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const src=ctx.source,api=ctx.api,byModule=ctx.refs;
 add("new_source_identity",pinEq(H.pin(src.text),src.pin));
 add("source_has_no_unproved_escape",!/(?:^|\s)(sorry|admit|axiom|unsafe|native_decide)(?:\s|$)/m.test(src.text));
 const ownNames=[...src.text.matchAll(/^(?:private )?(?:def|theorem|abbrev|structure) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("six_complete_own_declarations",JSON.stringify(ownNames)===JSON.stringify(api.own.map(x=>x.name))&&ownNames.length===6);
 const prints=[...src.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("five_exact_audits",JSON.stringify(prints)===JSON.stringify(["nextBase_allowed","nextBase_index","caps_next_base_partial_edge","caps_next_base_inlet","caps_next_base_head_domain"]));
 add("single_established_import",JSON.stringify([...src.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.W20ScalarT240.PrefixWindowCaps"]));
 for(const r of [...api.own,...api.called]){
   const s=r.module===api.module?src:byModule[r.module];
   const key=(r.qualified_name||r.name);
   add(key+":source_binding",!!s&&pinEq(s.pin,r.source));
   add(key+":full_pin",pinEq(H.pin(r.full),r.full_pin));
   add(key+":type_pin",pinEq(H.pin(r.type),r.type_pin));
   add(key+":body_pin",pinEq(H.pin(r.body),r.body_pin));
   add(key+":decomposition",r.type+r.separator+r.body===r.full);
   const b0=r.span?.byte_start??r.span?.start_byte??r.start_byte;
   const b1=r.span?.byte_end??r.span?.end_byte??r.end_byte;
   let found=false;
   if(s){const i=s.text.indexOf(r.full);found=i>=0&&H.utf8(s.text.slice(0,i)).length===b0&&b1-b0===r.full_pin.bytes;}
   add(key+":exact_utf8_interval",found);
 }
 for(const m of ctx.originalModules){
   const s=byModule[m],row=ctx.originalRows.find(x=>x.module===m);
   add(m+":accepted_source_sha",!!s&&!!row&&s.pin.sha256===row.source_sha256);
   add(m+":full_source_identity",!!s&&pinEq(H.pin(s.text),s.pin));
   const imps=s?[...s.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]):[];
   add(m+":exact_import_header",JSON.stringify(imps)===JSON.stringify(ctx.imports[m]));
   add(m+":accepted_original_only",row?.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY");
   for(const d of imps)add(m+":import:"+d,d==="Std"||ctx.originalModules.includes(d));
 }
 add("all23_foundations_retained",ctx.originalModules.length===23&&ctx.originalRows.length===23);
 add("new_current_scope",api.counts.own===6&&api.counts.called===25&&api.counts.whole_sources===24&&api.counts.print_axioms===5);
 const get=n=>api.own.find(x=>x.name===n);
 add("next_base_exact",get("nextBase").body.trim()==="(b+80)%240");
 add("next_base_three_actual_cases",get("nextBase_allowed").type.includes("nextBase b=0 ∨ nextBase b=80 ∨ nextBase b=160"));
 add("exact_modulo_index",get("nextBase_index").type.includes("(b+80+s)%240 = nextBase b+s"));
 for(const n of ["caps_next_base_partial_edge","caps_next_base_inlet"]){
  const r=get(n);add(n+":source_bound",r.type.includes("(hs : s≤2)"));
  add(n+":positive_width_bounded_prefix",r.type.includes("(hk0 : 0<k) (hkw : k≤width)"));
  add(n+":same_actual_modulo_carry",r.type.includes("(scalarCarry ((b+80+s)%240))"));
  add(n+":same_actual_source",r.type.includes("(rows.getD ((b+80+s)%240) [])"));
  add(n+":same_actual_destination",r.type.includes("(rows.getD ((b+80+(s+1))%240) [])"));
  add(n+":moving_depth_preserved",r.type.includes(".take (k-advance s)"));
 }
 add("public_edge_reuses_accepted_theorem",get("caps_next_base_partial_edge").body.includes("caps_window_partial_edge width rows hc\n    (nextBase b) (nextBase_allowed b hb)"));
 add("inlet_equality_retained",get("caps_next_base_inlet").type.includes("∃ c : Fin 2,\n      c.val=(norm"));
 add("head_bound",get("caps_next_base_head_domain").type.includes("(hs : s≤3)"));
 add("head_domain_reuses_accepted_actual_caps",get("caps_next_base_head_domain").body.includes("caps_head_domain width rows hc (nextBase b+s)"));
 add("no_late_range_extension",!src.text.includes("caps_late_partial_edge")&&!src.text.includes("caps_late_head_guard"));
 add("no_scalar_rebase",!src.text.includes("scalarCarry s"));
 add("all_declared_execution_counts_zero",Object.values(api.invocations).every(x=>x===0));
 return {schema:"p196-next-base-prefix-transport-author-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NOT_INVOKED":"FAIL",source:src.pin,scope:{own:6,called:25,whole_sources:24,originals:23,prints:5},checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},limitations:["This is static source/API/import evidence, not Lean elaboration or kernel acceptance.","The arithmetic and same-row proof arguments require independent source review and later native verification.","No physical predicate, finite recurrence, query, original proof or object installation was invoked."]};
}
