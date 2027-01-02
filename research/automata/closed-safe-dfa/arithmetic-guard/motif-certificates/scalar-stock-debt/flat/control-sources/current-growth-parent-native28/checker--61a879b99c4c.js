
const C=[];const ck=(name,pass)=>C.push({name,pass:!!pass});
const F=I.flatAPI,G=I.growthAPI,A=I.authority;
const fs=F.subject.full_source_utf8,fd=F.subject.full_driver_utf8;
for(const [name,v,p] of [["flat source",fs,F.subject.source],["flat driver",fd,F.subject.driver],["growth source",G.subject.full_source_utf8,G.subject.source]])ck(name,H.equal(H.textPin(v),p));
for(const [name,P,S,API]of[["flat",I.flatPeer,F.subject,I.pins.flatAPI],["growth",I.growthPeer,G.subject,I.pins.growthAPI]])for(const k of["source","driver","API"])ck(name+" peer "+k,H.equal(P.subject[k],k==="API"?API:S[k]));
const old=H.contractDeclarations(I.flatClosure.nodes.find(n=>n.module===G.subject.module).full_source_utf8),now=H.contractDeclarations(G.subject.full_source_utf8);
for(const x of old){const y=now.find(d=>d.name===x.name);ck("parent header "+x.name,y&&y.full_header===x.full_header);if(x.name!=="growth_charge_input")ck("parent body "+x.name,y&&y.full_declaration===x.full_declaration);}
const rej=I.adoption.rejected_sources.find(x=>x.module===G.subject.module);ck("consumed old rejection",rej&&H.equal(rej.source,F.parents[0].source)&&rej.status==="SOURCE_REJECTED");
ck("fresh parent unadmitted",!A.providers.some(x=>x.module===G.subject.module&&H.equal(x.source,G.subject.source)));
for(const r of I.reuse.records.filter(x=>x.donor_module===G.subject.module)){const d=now.find(x=>x.name===r.name);ck("donor "+r.name,d&&d.full_declaration===r.donor_extent.full_declaration);ck("consumer copy "+r.name,d&&fs.slice(r.current_extent.source_start_utf16,r.current_extent.source_end_utf16)===d.full_declaration);}
for(const c of I.contracts.contracts.filter(x=>x.module===G.subject.module)){const d=now.find(x=>x.name===c.name);ck("used full body "+c.name,d&&d.full_declaration===c.full_declaration);ck("used full let header "+c.name,d&&d.full_declaration.slice(0,d.full_declaration.indexOf(" := by\n")).trimEnd()===c.full_header);}
for(const n of I.flatClosure.nodes.filter(n=>n.module!==F.subject.module&&n.module!==G.subject.module)){const p=A.providers.find(x=>x.module===n.module);ck("qualified source "+n.module,p&&H.equal(p.source,n.source));ck("qualified object "+n.module,p&&H.equal(p.object,n.object));}
const audits=[...fd.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);ck("three full types",F.public_types.length===3);ck("ordered audits",audits.length===3&&H.equal(audits,F.ordered_axiom_audits));
for(const t of F.public_types){ck("whole type "+t.name,fs.includes(t.complete_source_type));ck("whole example "+t.name,fd.includes(t.complete_imported_example));}
return {schema:"P196_FLAT_DEBT_CURRENT_GROWTH_PARENT_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),native_invocations:0};
