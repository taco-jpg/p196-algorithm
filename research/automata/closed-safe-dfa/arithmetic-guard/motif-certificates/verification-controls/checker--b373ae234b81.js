function checkPotentialLoss(I){
 const W=I.documents,J=k=>JSON.parse(W[k].raw),H=I.textPin,C=[],F=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,ck=(n,b)=>{C.push({name:n,pass:!!b});if(!b)F.push({name:n});};
 for(const[k,w]of Object.entries(W))ck("whole immutable "+k,pin(H(w.raw),w.pin));
 const S=W.source.raw,D=W.driver.raw,DD=J("declarations"),T=J("types"),K=J("contracts"),SDK=J("sdk"),G=J("closure"),R=J("reuse"),N=J("addition"),P=J("actual124");
 const aud=x=>[...x.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),imp=x=>[...x.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
 ck("five declarations",DD.declarations.length===5);ck("two private adapters",DD.declarations.filter(r=>r.private).length===2);ck("three full types",T.types.length===3);
 ck("source audits exact",eq(aud(S),T.ordered_axiom_audits));ck("driver audits exact",eq(aud(D),T.ordered_axiom_audits));
 ck("single current width import",eq(imp(S),["P196.OriginalMotifWidthBudget"]));ck("driver own module only",eq(imp(D),[G.root]));
 for(const r of DD.declarations){
  ck(r.name+" complete source slice",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" full source owner",pin(r.source,W.source.pin));ck(r.name+" header hash",pin(H(r.full_header),r.header_identity));ck(r.name+" declaration hash",pin(H(r.full_declaration),r.declaration_identity));
 }
 const pub=DD.declarations.filter(r=>!r.private);
 for(let i=0;i<T.types.length;i++){
  const r=T.types[i],d=pub[i];ck(r.name+" current full header",r.full_header===d.full_header);
  ck(r.name+" complete source declaration",r.full_declaration===d.full_declaration&&S.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16)===r.full_declaration);
  ck(r.name+" source and driver owners",pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));
  ck(r.name+" complete quantified example",D.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example&&r.full_imported_example.startsWith("example : ∀")&&r.full_imported_example.endsWith("@"+r.qualified_name));
  ck(r.name+" full example hash",pin(H(r.full_imported_example),r.example_identity));
  const header=r.full_header.replace(/^theorem\s+\S+\s*/,""),body=r.full_imported_example.slice("example : ∀ ".length).split(" :=\n")[0];
  let dep=0,at=-1;for(let k=0;k<header.length;k++){if("({[".includes(header[k]))dep++;if(")}]".includes(header[k]))dep--;if(header[k]===":"&&dep===0){at=k;break;}}
  const norm=x=>x.replace(/\s+/g,"");
  ck(r.name+" every quantified type token",at>=0&&norm(body)===norm(header.slice(0,at).trim()+","+header.slice(at+1).trim()));
 }
 ck("twenty-eight contracts",K.contracts.length===28&&K.whole_suppliers.length===8);
 for(const r of K.contracts){
  const w=K.whole_suppliers.find(w=>pin(w.source,r.source));
  ck(r.qualified_name+" full source slice",w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" header hash",pin(H(r.full_header),r.header_identity));ck(r.qualified_name+" whole declaration hash",pin(H(r.full_declaration),r.declaration_identity));
  const q=P.providers[r.current_qualification.path[1]];ck(r.qualified_name+" exact qualified owner",q?.module===r.module&&pin(q.source,r.source)&&pin(q.object,r.current_qualification.object));
 }
 for(const w of K.whole_suppliers)ck(w.module+" supplier whole hash",pin(H(w.full_source_utf8),w.source));
 ck("six exact SDK contracts",SDK.contracts.length===6&&SDK.whole_sources.length===4);
 for(const r of SDK.contracts){const w=SDK.whole_sources.find(w=>pin(w.source,r.source));ck(r.qualified_name+" exact SDK span",w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+" exact SDK header",pin(H(r.full_header),r.header_identity));ck(r.qualified_name+" exact SDK body",pin(H(r.full_declaration),r.declaration_identity));}
 for(const w of SDK.whole_sources)ck("whole official SDK "+w.source.git_blob,pin(H(w.full_source_utf8),w.source));
 ck("29-module closure",G.nodes.length===29&&G.counts.qualified_project_providers===28&&G.counts.pending_parent_sources===0&&G.counts.own_uncompiled===1);
 for(const n of G.nodes){
  ck(n.module+" graph source identity",pin(H(n.full_source_utf8),n.source));ck(n.module+" exact graph imports",eq(imp(n.full_source_utf8),n.imports));
  const p=P.providers.find(p=>p.module===n.module);
  if(p)ck(n.module+" exact actual124 source/object",pin(p.source,n.source)&&pin(p.object,n.object));
  else ck(n.module+" exact permitted pending source",[W.source.pin.git_blob].includes(n.source.git_blob)&&n.object===null);
 }
 for(const e of G.edges)ck(e.from+" imports "+e.to,G.topological_order.indexOf(e.to)>=0&&G.topological_order.indexOf(e.to)<G.topological_order.indexOf(e.from));
 ck("no old clock or donor import",!G.nodes.some(n=>/UpperClock|LowCentres\.Recurrence/.test(n.module)));
 ck("literal composition adapter",R.recipient.full_declaration.replace(/^private /,"")===R.donor.full_declaration&&R.compiled_dependency===false);
 ck("recipient composition whole slice",S.slice(R.recipient.source_start_utf16,R.recipient.source_end_utf16)===R.recipient.full_declaration);
 ck("credited donor whole identity",pin(H(R.donor.whole_source_utf8),R.donor.source));
 ck("old potential proof absent",!S.includes("finite_lower_clock")&&!S.includes("quarter_clock_of_outer")&&!S.includes("induction n with"));
 ck("original two telescope applications",S.includes("have hleft := iterPairs_lower_potential q L j ha")&&S.includes("have hright := iterPairs_lower_potential"));
 for(const r of N.regions)ck("whole fresh addition "+r.name,r.before===""&&pin(H(r.after),r.after_identity)&&(r.after===S||r.after===D));
 const A=J("adoption"),CTX=J("current1029"),RAT=J("ratification");
 ck("actual124 table count",P.providers.length===124&&P.counts.providers===124);
 ck("table adoption exact",pin(P.adoption,W.adoption.pin));
 ck("table consumption exact",pin(P.current1029,W.current1029.pin));
 ck("current1029 count",CTX.count===1029&&CTX.excluded_source_ids.length===1029);
 ck("own source not consumed",!CTX.excluded_source_ids.includes(W.source.pin.git_blob));
 ck("Root ratification joins",pin(RAT.authority.adoption,W.adoption.pin)&&pin(RAT.authority.actual124,W.actual124.pin)&&pin(RAT.authority.current1029,W.current1029.pin));
 for(const n of G.nodes.filter(n=>n.module!==G.root)){const r=P.providers[n.qualification.path[1]];ck(n.module+" current124 exact locator",pin(n.qualification.document,W.actual124.pin)&&r?.module===n.module&&pin(r.source,n.source)&&pin(r.object,n.object));}
 ck("all imported parents qualified",G.nodes.filter(n=>n.object!==null).length===28&&G.nodes.filter(n=>n.object===null).length===1);
 return {schema:"P196_ORIGINAL_MOTIF_POTENTIAL_LOSS_STATIC_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,findings:F,checks:C,scope:"Pure static source, type, contract and import identities. No Lean, kernel, helper, source or endpoint execution."};
}
