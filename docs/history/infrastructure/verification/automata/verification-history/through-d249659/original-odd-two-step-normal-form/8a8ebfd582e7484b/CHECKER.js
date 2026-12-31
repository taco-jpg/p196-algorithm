function checkOddNormalForm(I,H){
 const checks=[];const ck=(topic,label,value)=>checks.push({topic,label,pass:!!value});
 const sources=new Map(I.bundle.modules.map(u=>[u.module,u]));
 const root=I.subject.module,unit=sources.get(root);
 ck("subject","exact source",H.equal(H.textPin(unit.source_text),I.subject.source));
 ck("subject","six own declarations",I.own.length===6);
 ck("subject","five public declarations",I.own.filter(d=>d.modifier==="public").length===5);
 ck("subject","one private helper",I.own.filter(d=>d.modifier==="private").length===1);
 ck("subject","three ordered audits",I.audits.length===3);
 ck("subject","no admissions",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(unit.source_text.replace(/^#print axioms.*$/gm,"")));
 for(const u of I.bundle.modules){
  ck("whole source",u.module+" identity",H.equal(H.textPin(u.source_text),u.source));
  ck("whole source",u.module+" imports",H.equal([...u.source_text.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]),u.imports));
 }
 function decl(d,topic){
  const u=sources.get(d.module);
  ck(topic,d.qualified_name+" supplier",!!u&&H.equal(d.source,u.source));
  ck(topic,d.qualified_name+" complete span",!!u&&u.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(topic,d.qualified_name+" declaration identity",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck(topic,d.qualified_name+" header identity",H.equal(H.textPin(d.full_header),d.header_identity));
  ck(topic,d.qualified_name+" header in declaration",d.full_declaration.startsWith(d.full_header));
 }
 I.own.forEach(d=>decl(d,"own declarations"));
 I.contracts.forEach(d=>decl(d,"direct contracts"));
 const graph=I.bundle.graph;const positions=new Map(graph.topological_order.map((m,i)=>[m,i]));
 ck("graph","twenty-five nodes",graph.topological_order.length===25&&sources.size===25);
 ck("graph","exact root",graph.root===root);
 ck("graph","no missing or cycles",graph.missing.length===0&&graph.cycles.length===0);
 ck("graph","thirty-three project edges",graph.project_edges.length===33);
 for(const[a,b]of graph.project_edges){
  ck("graph",a+" imports "+b,sources.get(a).imports.includes(b));
  ck("graph",a+" ordered after "+b,positions.get(b)<positions.get(a));
 }
 ck("graph","one exact SDK edge",H.equal(graph.sdk_edges,[["P196.Foundations.LychrelDigitSums","Std"]]));
 ck("status","twenty-four actual providers",I.overlay.accepted_providers.length===24);
 ck("status","no remaining Guard8 prerequisite",I.overlay.pending_guard8_prerequisites.length===0);
 for(const p of I.overlay.accepted_providers){
  ck("status",p.module+" exact accepted source",H.equal(sources.get(p.module).source,p.source));
  ck("status",p.module+" recorded compiled object",typeof p.object.git_blob==="string"&&p.object.bytes>0&&["PASS_COPIED_NO_REENTRY","ACTUAL_PASS_ORIGINAL_GUARD8"].includes(p.status));
 }
 for(const p of I.overlay.pending_guard8_prerequisites){
  ck("status",p.module+" exact pending source",H.equal(sources.get(p.module).source,p.source));
  ck("status",p.module+" no acceptance promotion",p.status==="SELECTED_GUARD8_OUTCOME_PENDING_NO_ACCEPTANCE_CLAIM");
 }
 ck("status","current own uncompiled",I.overlay.subject.status==="UNCOMPILED_OUTSIDE_GUARD8");
 for(const r of I.overlay.actual_guard8_outcomes){ck("Guard8 original","PASS source "+r.module,r.status==="PASS"&&r.original.status==="PASS"&&r.original.exit_code===0);ck("Guard8 original","PASS imported types "+r.module,r.imported_type_audit.status==="PASS"&&r.usable_fresh_object===true);const p=I.overlay.accepted_providers.find(p=>p.module===r.module);ck("Guard8 original","exact object "+r.module,H.equal(p.source,r.source)&&H.equal(p.object,r.original.candidate_object));}
 ck("H2 evidence","original PASS exit0",I.h2_receipt.status==="PASS"&&I.h2_receipt.exit_code===0);
 ck("H2 evidence","qualified PASS",I.h2_qualified.status==="PASS");
 ck("H2 evidence","original exact source",H.equal(I.h2_receipt.source,I.overlay.exact_h2_actual_evidence.source));
 ck("H2 evidence","qualified exact source",H.equal(I.h2_qualified.source,I.overlay.exact_h2_actual_evidence.source));
 ck("H2 evidence","qualified exact object",I.h2_qualified.usable_fresh_object===true&&H.equal(I.h2_qualified.original.candidate_object,I.overlay.exact_h2_actual_evidence.object));
 ck("H2 evidence","nested original equals exact receipt",H.equal(I.h2_qualified.original,I.h2_receipt));
 const extracted=[...unit.source_text.matchAll(/^#print axioms (\S+)/gm)].map(x=>root+"."+x[1]);
 ck("audits","source order",H.equal(extracted,I.audits));
 ck("driver","whole identity",H.equal(H.textPin(I.driver),I.driver_pin));
 ck("driver","noncomputable scope",I.driver.includes("noncomputable section"));
 ck("driver","no ambiguous bare Word",!/(?<![.\w])Word\b/.test(I.driver));
 ck("driver","five complete type examples",(I.driver.match(/^example\b/gm)||[]).length===5);
 ck("driver","exact audit order",H.equal([...I.driver.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),I.audits));
 for(const d of I.own.filter(x=>x.modifier==="public")){
  ck("driver",d.qualified_name+" complete header",I.driver.includes(d.full_header.replace(/^(?:def|theorem|structure)\s+\S+/,"example").replace(/\bWord\b/g,"Agent107.FoldedTransducer.Word")+" :="));
 }
 ck("inverse","absent baseline",I.inverse.before.state==="ABSENT"&&I.inverse.before.source_text==="");
 ck("inverse","whole inserted source",I.inverse.after.source_text===unit.source_text&&H.equal(I.inverse.after.source,I.subject.source));
 ck("inverse","exact insertion",I.inverse.operations.length===1&&I.inverse.operations[0].offset_utf16===0&&I.inverse.operations[0].before===""&&I.inverse.operations[0].after===unit.source_text);
 ck("inverse","no existing source mutations",I.inverse.existing_files_modified===0);
 const required=[
 ["original acceptance retained","source_accepted : M.accepts w"],
 ["exact H2 witness retained","image : v = stepWord (stepWord w)"],
 ["actual first-edge profile","first_edge : FirstEdgeProfile (columns w) (width w) m"],
 ["odd-stock restriction conditional","odd_stock_cases : (m - 2) % 2 = 1"],
 ["seed length helper","seedWord.pairs.length = 1"],
 ["first-output length helper","(stepWord seedWord).pairs.length = 1"],
 ["existing numeric transport","exact stepWord_foldPrefix"],
 ["existing admissible successor","NormalizationBridge.admissible_next"],
 ["existing exact first-edge caller","have p := closed_safe_guarded_two_step_odd_first_edge"],
 ["same original field","source_accepted := haw"],
 ["same image field","image := heq"],
 ["same profile field","first_edge := p"],
 ["same cap profile","odd_transition_cases (columns w) (width w) m p hn"],
 ["existing normal form reused","original_two_step_normal_form M hc hs hseed"],
 ["exact accepted-language H2 implication","((hP v).mp hv)"]
 ];
 for(const[label,text]of required)ck("composition",label,unit.source_text.includes(text));
 ck("composition","no W20 imports",!unit.imports.some(x=>/W20|ScalarT240/.test(x)));
 return{schema:"P196_ODD_NORMAL_FORM_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),source_or_provider_execution:false};
}
