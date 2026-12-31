function checkWholeOddNormalForm(I,H) {
 const base = (function(I,H){
 const cs=[], ck=(id,ok,detail)=>cs.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(id,x,y)=>ck(id,H.equal(x,y));
 const A=JSON.parse(I.api.raw), C=JSON.parse(I.closure.raw), O=JSON.parse(I.overlay.raw), D=JSON.parse(I.inverse.raw), X=JSON.parse(I.index.raw), M=JSON.parse(I.map.raw), P=JSON.parse(I.acceptance.raw), R=JSON.parse(I.custody.raw);
 const B=I.bag, ns="P196.OriginalArithmeticGuard.OddTwoStepNormalForm";
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const audit=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const norm=s=>s.replace(/\bAgent107\.FoldedTransducer\.Word\b/g,"Word").replace(/\s+/g," ").trim();
 for(const k of ["source","api","index","closure","overlay","inverse","driver","map","h2_receipt","h2_qualified","acceptance","custody"]){eq("pin:"+k,H.textPin(I[k].raw),I[k].pin);ck("readback:"+k,I[k].readback===true);}
 eq("api:source",A.subject.source,I.source.pin);eq("api:whole_source",A.subject.source_text,I.source.raw);eq("api:imports",A.subject.imports,imports(I.source.raw));
 eq("api:index_source",X.source,I.source.pin);eq("api:index_api",X.api,I.api.pin);eq("api:index_closure",X.closure,I.closure.pin);eq("api:index_inverse",X.inverse,I.inverse.pin);eq("api:index_driver",X.driver,I.driver.pin);eq("api:index_overlay",X.overlay,I.overlay.pin);
 eq("api:closure_pin",A.complete_source_closure.container,I.closure.pin);eq("api:closure_path",A.complete_source_closure.json_path,["modules"]);ck("api:closure_count",A.complete_source_closure.module_count===25);ck("api:closure_texts",A.complete_source_closure.complete_utf8_source_texts===true);eq("api:overlay_pin",A.current_overlay,I.overlay.pin);eq("api:inverse_pin",A.whole_inverse,I.inverse.pin);
 eq("api:graph",A.graph,C.graph);eq("closure:own_pin",C.subject,I.source.pin);
 ck("closure:nodes25",C.modules.length===25);ck("closure:unique",new Set(C.modules.map(x=>x.module)).size===25);
 const by=new Map(C.modules.map(x=>[x.module,x])),top=C.graph.topological_order,edges=[],sdk=[];
 for(const r of C.modules){
  eq("closure:source:"+r.module,H.textPin(r.source_text),r.source);
  eq("closure:imports:"+r.module,imports(r.source_text),r.imports);
  ck("closure:listed_once:"+r.module,top.filter(n=>n===r.module).length===1);
  for(const q of r.imports){const e=[r.module,q];if(q.startsWith("P196.")){edges.push(e);ck("closure:resolved:"+r.module+"→"+q,by.has(q));ck("closure:order:"+r.module+"→"+q,top.indexOf(q)<top.indexOf(r.module));}else sdk.push(e);}
 }
 const sorted=xs=>xs.map(x=>JSON.stringify(x)).sort();
 eq("closure:all_project_edges",sorted(edges),sorted(C.graph.project_edges));eq("closure:all_sdk_edges",sorted(sdk),sorted(C.graph.sdk_edges));
 eq("closure:no_missing",C.graph.missing,[]);eq("closure:no_cycles",C.graph.cycles,[]);ck("closure:root_last",top.at(-1)===ns);
 eq("closure:own_text",by.get(ns).source_text,I.source.raw);
 const decls=A.own_declarations, pub=decls.filter(x=>x.modifier!=="private");
 ck("own:six",decls.length===6);ck("own:five_public",pub.length===5);eq("own:public_names",pub.map(x=>x.qualified_name),A.public_type_audit.public_names);
 for(const d of [...decls,...A.direct_defining_contracts]){
  const r=by.get(d.module),label="declaration:"+d.qualified_name;
  ck(label+":module_present",!!r);if(!r)continue;
  eq(label+":source",d.source,r.source);eq(label+":whole_extent",r.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(label+":header_pin",H.textPin(d.full_header),d.header_identity);eq(label+":body_pin",H.textPin(d.full_declaration),d.declaration_identity);
  ck(label+":header_prefix",d.full_declaration.startsWith(d.full_header));
  ck(label+":starts_at_declaration",new RegExp("^(?:private |protected )?(?:noncomputable )?"+d.kind+"\\s+"+d.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(d.full_declaration));
 }
 ck("direct:31",A.direct_defining_contracts.length===31);
 eq("audit:source_order",audit(I.source.raw).map(n=>ns+"."+n),A.ordered_audits);ck("audit:three",A.ordered_audits.length===3);
 ck("audit:public_only",A.ordered_audits.every(n=>pub.some(d=>d.qualified_name===n)));
 ck("private:one",decls.filter(d=>d.modifier==="private").length===1);ck("private:not_audited",A.private_bindings.own_private_helper_audited===false);eq("private:no_external_alias",A.private_bindings.direct_external_private_names,[]);
 eq("driver:old_embed",A.public_type_audit.source_text,I.driver.raw);eq("driver:old_pin",A.public_type_audit.source,I.driver.pin);eq("driver:old_audits",audit(I.driver.raw),A.ordered_audits);
 const oldExamples=I.driver.raw.split(/^example /m).slice(1).map(s=>"example "+s.split(":=")[0].trim());
 ck("driver:five_examples",oldExamples.length===5);
 for(let j=0;j<pub.length;j++){
   const d=pub[j],ex=d.full_header.replace(new RegExp("^"+d.kind+"\\s+"+d.name),"example");
   eq("driver:complete_type:"+d.name,norm(oldExamples[j]||""),norm(ex));
 }
 ck("driver:noncomputable",/^noncomputable section$/m.test(I.driver.raw)&&/\nend\n$/.test(I.driver.raw));
 ck("driver:historical_ambiguity_identified",/^open Agent107.FoldedTransducer Agent107.FoldedDFA$/m.test(I.driver.raw)&&/^open P196.OriginalArithmeticGuard$/m.test(I.driver.raw)&&/\bWord\b/.test(I.driver.raw));
 const shape=decls.find(x=>x.name==="OddNearFull18At").full_declaration;
 ck("semantics:literal_shape",shape.includes("3 ≤ m ∧ v.center ≠ none ∧ v.pairs.length = m")&&shape.includes("1 ≤ i → i < m - 1 → v.pairs[i]? = some 18"));
 const prov=decls.find(x=>x.name==="OddEntryProvenance").full_declaration;
 eq("semantics:all_eight_fields",[...prov.matchAll(/^  (\w+) :/gm)].map(m=>m[1]),["source_ready","source_accepted","source_guarded","image","terminal_width","terminal_run","first_edge","odd_stock_cases"]);
 ck("semantics:original_acceptance",prov.includes("source_accepted : M.accepts w"));ck("semantics:exact_image",prov.includes("image : v = stepWord (stepWord w)"));
 ck("semantics:conditional_parity",prov.includes("odd_stock_cases : (m - 2) % 2 = 1 →"));
 const h2=decls.find(x=>x.name==="H2_odd_entry_provenance").full_declaration;
 for(const [k,s] of Object.entries({disjuncts:"rcases hv with h | h | ⟨w, hr, haw, hg, heq⟩",seed:"rw [h, seed_pair_lengths.1] at hl",first:"rw [h, seed_pair_lengths.2] at hl",source:"exact ⟨w, {",acceptance:"source_accepted := haw",profile:"first_edge := p",same_case:"odd_transition_cases (columns w) (width w) m p hn",width:"terminal_width := hwidth",run:"terminal_run := hrun",fold:"(by simpa only [ready_fold hr] using haw)"}))ck("semantics:"+k,h2.includes(s));
 const end=decls.find(x=>x.name==="original_odd_two_step_normal_form");
 ck("semantics:only_original_entrance",end.full_header.includes("(hc : Closed M) (hs : Safe M)")&&end.full_header.includes("(hseed : M.accepts")&&!/ExactForwardImages|W20|T240/.test(end.full_header));
 ck("semantics:full_language_equivalence",end.full_header.includes("(∀ v : Word, P.accepts v ↔ H2 M v)"));
 ck("semantics:retain_prior",end.full_declaration.includes("refine ⟨K, P, hcP, hsP, hseedP, hP, hgood, ?_⟩"));
 ck("semantics:same_original_M",end.full_declaration.includes("H2_odd_entry_provenance M hc hs v m ((hP v).mp hv) hshape"));
 ck("source:no_proof_bypass",!/\bsorry\b|\badmit\b|\baxiom\b|native_decide|Lean\.ofReduceBool/.test(I.source.raw));
 ck("inverse:absent",D.before.state==="ABSENT"&&D.before.source_text==="");eq("inverse:empty_pin",H.textPin(""),D.before.identity);eq("inverse:after",D.after.source_text,I.source.raw);eq("inverse:pin",D.after.source,I.source.pin);eq("inverse:one_addition",D.operations,[{offset_utf16:0,before:"",after:I.source.raw}]);ck("inverse:no_existing_edit",D.existing_files_modified===0);
 let fw=D.before.source_text;for(const op of [...D.operations].sort((x,y)=>y.offset_utf16-x.offset_utf16)){eq("inverse:old_span",fw.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);fw=fw.slice(0,op.offset_utf16)+op.after+fw.slice(op.offset_utf16+op.before.length);}eq("inverse:whole_forward",fw,I.source.raw);eq("inverse:whole_reverse",fw.slice(I.source.raw.length),"");
 eq("history:20_providers",A.current_provider_catalogue,O.accepted_providers);ck("history:20",O.accepted_providers.length===20);eq("history:4_pending",A.current_pending_prerequisites,O.pending_guard8_prerequisites);ck("history:4",O.pending_guard8_prerequisites.length===4);
 for(const r of [...O.accepted_providers,...O.pending_guard8_prerequisites])eq("history:source:"+r.module,by.get(r.module)?.source,r.source);
 eq("H2:binding",A.exact_h2_original.binding,O.exact_h2_actual_evidence);eq("H2:raw_receipt",A.exact_h2_original.receipt,JSON.parse(I.h2_receipt.raw));eq("H2:raw_qualified",A.exact_h2_original.qualified_receipt,JSON.parse(I.h2_qualified.raw));
 const hr=JSON.parse(I.h2_receipt.raw),hq=JSON.parse(I.h2_qualified.raw);
 ck("H2:actual_pass",hr.status==="PASS"&&hr.adoptable_object===true&&hq.status==="PASS"&&hq.usable_fresh_object===true);eq("H2:object",hr.candidate_object,O.exact_h2_actual_evidence.object);eq("H2:original",hq.original,hr);ck("H2:imported_pass",hq.imported_type_audit.status==="PASS");
 eq("current:custody_pin",P.custody_review,I.custody.pin);ck("current:original_run",P.run===52959955222&&P.job===163970103484);ck("current:four",P.accepted.length===4);
 eq("current:exact_old_pending_set",P.accepted.map(r=>r.module).sort(),O.pending_guard8_prerequisites.map(r=>r.module).sort());
 for(const r of P.accepted){
  const label="current:"+r.module,pr=JSON.parse(B[r.receipt.git_blob].raw),pq=JSON.parse(B[r.qualified_receipt.git_blob].raw),pt=JSON.parse(B[r.imported_type_receipt.git_blob].raw);
  for(const k of ["receipt","qualified_receipt","imported_type_receipt"]){eq(label+":"+k+":pin",H.textPin(B[r[k].git_blob].raw),r[k]);ck(label+":"+k+":readback",B[r[k].git_blob].readback===true);}
  eq(label+":source",r.source,by.get(r.module).source);eq(label+":original_source",pr.source,r.source);eq(label+":object",pr.candidate_object,r.object);
  ck(label+":source_pass",pr.status==="PASS"&&pr.exit_code===0&&pr.adoptable_object===true);ck(label+":qualified_pass",pq.status==="PASS"&&pq.usable_fresh_object===true);eq(label+":qualified_original",pq.original,pr);eq(label+":qualified_type",pq.imported_type_audit,pt);
  ck(label+":type_pass",pt.status==="PASS"&&pt.exit_code===0);eq(label+":count",pt.public_type_count,r.imported_public_type_count);eq(label+":source_audits",pr.printed_axioms.map(a=>a.declaration),r.ordered_declarations);eq(label+":type_audits",pt.printed_axioms.map(a=>a.declaration),r.ordered_declarations);
  ck(label+":allowed_axioms",pr.printed_axioms.concat(pt.printed_axioms).every(x=>x.axioms.every(q=>["propext","Classical.choice","Quot.sound"].includes(q))));
  ck(label+":no_provider_replay",pr.dependency_cache_compiler_invocations===0&&pt.accepted_provider_source_invocations===0&&pt.original_subject_proof_recompilations===0);
 }
 eq("current:Root_counts_accepted",R.accepted.map(r=>r.module).sort(),P.accepted.map(r=>r.module).sort());ck("current:global_still_open",P.global_P196_status==="OPEN"&&R.global_P196_status==="OPEN");
 ck("map:13",M.entries.length===13);ck("map:unique_paths",new Set(M.entries.map(r=>r.path)).size===M.entries.length);
 for(const r of M.entries){const w=B[r.sha];ck("map:read:"+r.path,!!w&&w.readback===true);if(w){eq("map:sha:"+r.path,w.pin.git_blob,r.sha);eq("map:pin:"+r.path,w.pin,r.pin);eq("map:hash:"+r.path,H.textPin(w.raw),r.pin);}ck("map:no_activate:"+r.path,!/ACTIVATE/.test(r.path));}
 return {schema:"P196_ODD_NORMAL_FORM_INDEPENDENT_TEXT_CHECKS_V1",checks:cs,comparison_count:cs.length,failed:cs.filter(c=>!c.ok),status:cs.every(c=>c.ok)?"BASE_SOURCE_API_AND_CURRENT_PARENT_JOIN_PASS_DRIVER_AMENDMENT_PENDING":"OBSERVER_OR_SOURCE_FINDING",source_execution:0,provider_replay:0};
})(I,H);
 const amendment = (function(I,H){
 const cs=[],ck=(id,ok)=>cs.push({id,ok:!!ok}),eq=(id,a,b)=>ck(id,H.equal(a,b));
 const A0=JSON.parse(I.api.raw),A=JSON.parse(I.current_api.raw),X=JSON.parse(I.current_index.raw),O0=JSON.parse(I.overlay.raw),O=JSON.parse(I.current_status.raw),M=JSON.parse(I.current_map.raw),D=JSON.parse(I.driver_inverse.raw),J=JSON.parse(I.metadata_inverse.raw),P=JSON.parse(I.acceptance.raw),B=JSON.parse(I.batch.raw);
 const qual="Agent107.FoldedTransducer.Word",aud=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),norm=s=>s.replaceAll(qual,"Word").replace(/\s+/g," ").trim();
 for(const k of ["current_api","current_index","current_status","current_map","current_driver","driver_inverse","metadata_inverse","batch"]){eq("amend:pin:"+k,H.textPin(I[k].raw),I[k].pin);ck("amend:readback:"+k,I[k].readback===true);}
 eq("amend:source",A.subject,A0.subject);eq("amend:own",A.own_declarations,A0.own_declarations);eq("amend:direct",A.direct_defining_contracts,A0.direct_defining_contracts);eq("amend:graph",A.graph,A0.graph);eq("amend:closure",A.complete_source_closure,A0.complete_source_closure);eq("amend:audits",A.ordered_audits,A0.ordered_audits);eq("amend:source_inverse",A.whole_inverse,I.inverse.pin);
 eq("driver:inverse_source",D.source_unchanged,I.source.pin);eq("driver:old_pin",D.before.source,I.driver.pin);eq("driver:new_pin",D.after.source,I.current_driver.pin);eq("driver:old_text",D.before.source_text,I.driver.raw);eq("driver:new_text",D.after.source_text,I.current_driver.raw);ck("driver:eleven_operations",D.operations.length===11);
 let f=I.driver.raw;for(const op of D.operations){eq("driver:before_span:"+op.offset_utf16,f.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);ck("driver:only_Word:"+op.offset_utf16,op.before==="Word"&&op.after===qual);f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
 eq("driver:whole_forward",f,I.current_driver.raw);let r=I.current_driver.raw;for(const op of [...D.operations].reverse()){eq("driver:reverse_span:"+op.offset_utf16,r.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);r=r.slice(0,op.offset_utf16)+op.before+r.slice(op.offset_utf16+op.after.length);}eq("driver:whole_reverse",r,I.driver.raw);
 eq("driver:entire_replacement",I.driver.raw.replace(/\bWord\b/g,qual),I.current_driver.raw);ck("driver:no_bare_Word",!/\bWord\b/.test(I.current_driver.raw.replaceAll(qual,"TYPE")));ck("driver:eleven_qualified",(I.current_driver.raw.match(/Agent107\.FoldedTransducer\.Word/g)||[]).length===11);
 eq("driver:current_embed",A.public_type_audit.source_text,I.current_driver.raw);eq("driver:current_pin",A.public_type_audit.source,I.current_driver.pin);eq("driver:inverse_binding",A.public_type_audit.identifier_qualification.full_inverse,I.driver_inverse.pin);
 eq("driver:current_audits",aud(I.current_driver.raw),A.ordered_audits);eq("driver:unchanged_audits",aud(I.current_driver.raw),aud(I.driver.raw));ck("driver:five_examples",(I.current_driver.raw.match(/^example /gm)||[]).length===5);ck("driver:noncomputable",/^noncomputable section$/m.test(I.current_driver.raw)&&/\nend\n$/.test(I.current_driver.raw));
 const pubs=A.own_declarations.filter(x=>x.modifier!=="private"),ex=I.current_driver.raw.split(/^example /m).slice(1).map(s=>"example "+s.split(":=")[0].trim());
 for(let k=0;k<pubs.length;k++)eq("driver:complete_current_type:"+pubs[k].name,norm(ex[k]),norm(pubs[k].full_header.replace(new RegExp("^"+pubs[k].kind+"\\s+"+pubs[k].name),"example")));
 eq("meta:before",J.before,I.api.pin);eq("meta:after",J.after,I.current_api.pin);eq("meta:own_source",J.source_unchanged,I.source.pin);eq("meta:driver_inverse",J.driver_inverse,I.driver_inverse.pin);
 ck("meta:ten_fields",J.operations.length===10);
 const pathSet=J.operations.map(x=>x.path.join(".")).sort();eq("meta:only_approved_fields",pathSet,["schema","public_type_audit","current_provider_catalogue","current_pending_prerequisites","current_overlay","inherited_api_bindings","checker","checks","author_review","historical_api"].sort());
 const apply=(obj,ops,reverse)=>{const v=JSON.parse(JSON.stringify(obj));for(const op of ops){let at=v;for(const k of op.path.slice(0,-1))at=at[k];const k=op.path.at(-1),before=reverse?op.after:op.before,beforeHas=reverse?op.after_present:op.before_present,after=reverse?op.before:op.after,afterHas=reverse?op.before_present:op.after_present;
 eq("meta:"+(reverse?"reverse":"forward")+":"+k+":presence",Object.prototype.hasOwnProperty.call(at,k),beforeHas);if(beforeHas)eq("meta:"+(reverse?"reverse":"forward")+":"+k+":value",at[k],before);if(afterHas)at[k]=JSON.parse(JSON.stringify(after));else delete at[k];}return v;};
 const jf=apply(A0,J.operations,false),jr=apply(A,[...J.operations].reverse(),true);
 eq("meta:complete_forward",jf,A);eq("meta:complete_reverse",jr,A0);eq("meta:forward_whole_bytes",JSON.stringify(jf)+"\n",I.current_api.raw);eq("meta:reverse_whole_bytes",JSON.stringify(jr)+"\n",I.api.raw);
 eq("status:api_catalogue",A.current_provider_catalogue,O.accepted_providers);ck("status:24",O.accepted_providers.length===24);eq("status:old20_literal",O.accepted_providers.slice(0,20),O0.accepted_providers);eq("status:no_pending",O.pending_guard8_prerequisites,[]);eq("status:api_no_pending",A.current_pending_prerequisites,[]);eq("status:historical_overlay",O.historical_pre_guard8_overlay,I.overlay.pin);eq("status:own_unchanged",O.subject,O0.subject);
 eq("status:batch_run",B.run_id,P.run);eq("status:batch_manifest",B.manifest,O.basis.manifest);eq("status:4_exact_outcomes",O.actual_guard8_outcomes,B.results.slice(0,4));
 for(const [i,ar]of P.accepted.entries()){
  const nr=O.accepted_providers.find(x=>x.module===ar.module),q=JSON.parse(I.bag[ar.qualified_receipt.git_blob].raw);
  eq("status:"+i+":batch_original",B.results[i],q);eq("status:"+i+":source",nr.source,ar.source);eq("status:"+i+":object",nr.object,ar.object);ck("status:"+i+":PASS",nr.status==="ACTUAL_PASS_ORIGINAL_GUARD8"&&nr.imported_public_type_status==="PASS");eq("status:"+i+":container",nr.qualified_record.container,I.batch.pin);eq("status:"+i+":pointer",nr.qualified_record.json_path,["results",i]);
 }
 ck("scope:subject_uncompiled",O.subject.status==="UNCOMPILED_OUTSIDE_GUARD8"&&A.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_GUARD8");ck("scope:driver_uninvoked",A.public_type_audit.status==="UNINVOKED");
 eq("index:source",X.source,I.source.pin);eq("index:api",X.api,I.current_api.pin);eq("index:driver",X.driver,I.current_driver.pin);eq("index:driver_inverse",X.driver_inverse,I.driver_inverse.pin);eq("index:metadata_inverse",X.metadata_inverse,I.metadata_inverse.pin);eq("index:source_closure",X.source_closure,I.closure.pin);eq("index:current_overlay",X.current_overlay,I.current_status.pin);eq("index:historical",X.historical_index,I.index.pin);
 eq("map:historical",M.historical_map,I.map.pin);ck("map:10",M.entries.length===10);const historical=new Set(JSON.parse(I.map.raw).entries.map(e=>e.path));ck("map:distinct_current_paths",M.entries.every(e=>!historical.has(e.path))&&new Set(M.entries.map(e=>e.path)).size===10);
 for(const e of M.entries){const w=I.bag[e.sha];ck("map:available:"+e.path,!!w&&w.readback===true);if(w){eq("map:pin:"+e.path,w.pin,e.pin);eq("map:hash:"+e.path,H.textPin(w.raw),e.pin);}ck("map:no_activate:"+e.path,!/ACTIVATE/.test(e.path));}
 return {schema:"P196_ODD_NORMAL_FORM_CURRENT_AMENDMENT_CHECKS_V1",checks:cs,count:cs.length,failed:cs.filter(x=>!x.ok),source_execution:0,driver_execution:0,provider_replay:0,original_endpoint_requests:0};
})(I,H);
 return {base, amendment, comparison_count:base.comparison_count+amendment.count, failed:[...base.failed,...amendment.failed], source_execution:0, driver_execution:0, provider_execution:0};
}
