function checkNineStockUpdate(M, H) {
 const out=[]; const ck=(name,pass)=>out.push({name,pass:!!pass});
 const same=(a,b)=>H.equal(a,b); const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 ck("source_identity",same(H.textPin(M.source),pin(M.source_pin)));
 ck("driver_identity",same(H.textPin(M.driver),pin(M.driver_pin)));
 ck("single_import",same(M.source.match(/^import .+$/gm),["import "+M.parent_module]));
 ck("public_count",M.public_rows.length===19); ck("private_count",M.rows.filter(x=>x.private).length===4);
 ck("source_audit_count",M.local_audits.length===14); ck("driver_noncomputable",M.driver.includes("noncomputable section"));
 ck("source_no_admissions",!/(^|\\s)(sorry|admit|axiom)(\\s|$)/m.test(M.source));
 ck("no_native_decide",!M.source.includes("native_decide"));
 ck("full_word_spelling",!/:\\s*Word\\b/.test(M.driver));
 const sourceAud=[...M.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 const driverAud=[...M.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("source_ordered_labels",same(sourceAud,M.local_audits));
 ck("driver_ordered_labels",same(driverAud,M.audits));
 ck("same_full_audits",same(M.local_audits.map(x=>M.module+"."+x),M.audits));
 ck("all_examples",([...M.driver.matchAll(/^example /gm)]).length===19);
 for(const r of M.rows){
  ck(r.name+".source_slice",M.source.slice(r.start_utf16,r.end_utf16)===r.whole_declaration);
  ck(r.name+".header",r.whole_declaration.startsWith(r.header+" :="));
  ck(r.name+".header_identity",same(H.textPin(r.header),r.header_identity));
  ck(r.name+".whole_identity",same(H.textPin(r.whole_declaration),r.declaration_identity));
  ck(r.name+".full_type",r.full_type===(r.binders?"∀ "+r.binders+",\n  "+r.result_type:r.result_type));
 }
 for(const r of M.public_rows){
  ck(r.name+".driver_signature",M.driver.includes("example "+r.driver_signature+" := by\n  exact "+r.qualified_name));
  ck(r.name+".not_private",!r.private);
 }
 const bymod=new Map(M.closure.nodes.map(x=>[x.module,x]));
 ck("closure_count",bymod.size===17&&M.closure.order.length===17);
 ck("closure_order",M.closure.order.every((n,i)=>M.closure.nodes[i].module===n));
 const edges=[]; let sdk=0;
 for(const [i,n] of M.closure.nodes.entries()){
  ck(n.module+".source_hash",same(H.textPin(n.source_text),pin(n.source)));
  const imports=[...n.source_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  ck(n.module+".imports",same(imports,n.imports));
  for(const im of imports){if(im.startsWith("P196.")){edges.push([n.module,im]);ck(n.module+".ordered_"+im,M.closure.order.indexOf(im)>=0&&M.closure.order.indexOf(im)<i);}else sdk++;}
 }
 ck("exact_project_edges",same(edges.map(JSON.stringify).sort(),M.closure.edges.map(JSON.stringify).sort()));
 ck("sdk_count",sdk===1);ck("no_missing",M.closure.missing.length===0);
 ck("accepted_provider_count",M.providers.length===16);
 for(const p of M.providers){const n=bymod.get(p.module);ck(p.module+".provider_source",same(pin(p.source),pin(n.source)));ck(p.module+".object_identity",/^[0-9a-f]{40}$/.test(p.object.git_blob)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256));ck(p.module+".qualified_status",p.status.includes("PASS"));}
 for(const c of M.direct){const n=bymod.get(c.module),p=M.providers.find(p=>p.module===c.module);ck(c.qualified_name+".source",same(pin(c.source),pin(n.source)));ck(c.qualified_name+".whole",n.source_text.includes(c.full_declaration));ck(c.qualified_name+".header",c.full_declaration.startsWith(c.full_header));ck(c.qualified_name+".provider",same(c.provider_object,p.object));}
 ck("direct_contract_count",M.direct.length===30);
 ck("existing_history_count",M.history.comparisons.length===28);
 for(const j of M.history.comparisons){const decoded=j.recorded_state.pairs.flatMap(([q,n])=>Array(n).fill(q));ck("saved_"+j.k+"_"+j.t+".pairs",same(decoded,j.expected.pairs));ck("saved_"+j.k+"_"+j.t+".center",j.recorded_state.center===j.expected.center);ck("saved_"+j.k+"_"+j.t+".width",j.recorded_state.width===2*j.expected.pairs.length+(j.expected.center===null?0:1));}
 ck("original_history_scope",same(M.history.scope.stocks,[1,2,3,4,5,8,16])&&same(M.history.scope.times,[7,8,9,10]));
 ck("source_addition_inverse",M.inverse.files[0].before===null&&M.inverse.files[0].after.text===M.source);
 ck("driver_addition_inverse",M.inverse.files[1].before===null&&M.inverse.files[1].after.text===M.driver);
 ck("positive_reserve_explicit",M.public_rows.find(x=>x.name==="three_edge_positive").full_type.includes("seventhWord (n + 1)")&&M.public_rows.find(x=>x.name==="three_edge_positive").full_type.includes("tenthWord n"));
 ck("same_M_acceptance",M.public_rows.find(x=>x.name==="three_edge_accepted").full_type.includes("(hc : Closed M)")&&M.public_rows.find(x=>x.name==="three_edge_accepted").result_type==="M.accepts (tenthWord n)");
 ck("zero_exit_separate",M.public_rows.some(x=>x.name==="three_edge_zero")&&M.public_rows.some(x=>x.name==="zero_exit_ne_positive"));
 ck("nonreturn_explicit",M.public_rows.find(x=>x.name==="tenth_ne_seventh").result_type==="tenthWord n ≠ seventhWord m");
 ck("canonical_positive_ten_steps",(M.public_rows.find(x=>x.name==="canonical_tenth_positive").result_type.match(/stepWord/g)||[]).length===10);
 ck("canonical_zero_ten_steps",(M.public_rows.find(x=>x.name==="canonical_tenth_zero").result_type.match(/stepWord/g)||[]).length===10);
 return {schema:"P196_NINE_STOCK_UPDATE_AUTHOR_STATIC_CHECKS_V1",comparisons:out.length,findings:out.filter(x=>!x.pass),rows:out,execution:{source:0,driver:0,provider:0,transition_evaluation:0,new_history_search:0}};
}
