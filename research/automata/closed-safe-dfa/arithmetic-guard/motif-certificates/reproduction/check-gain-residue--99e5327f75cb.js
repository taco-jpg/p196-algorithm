function checkGainResiduePacket(I,H,T){
const rows=[],check=(name,ok)=>rows.push({name,ok:!!ok}),eq=H.equal,norm=s=>s.replace(/\s+/g,""),pin=(name,raw,p)=>check(name,eq(H.textPin(raw),p));
pin("current source",I.source,I.source_pin);pin("unchanged driver",I.driver,I.driver_pin);
check("two exact imports",eq(I.source.match(/^import .+$/gm),["import P196.OriginalMotifStateCount","import P196.OriginalMotifPortBalance"]));
check("proof-token gate",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source+"\n"+I.driver));
check("no unavailable pow_mod",!I.source.includes("Nat.pow_mod"));
check("16 declarations 12 private 4 public",I.declarations.declarations.length===16&&I.declarations.declarations.filter(d=>d.private).length===12);
for(const d of I.declarations.declarations){
 check("own extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 check("own source "+d.name,eq(d.source,I.source_pin));pin("own header "+d.name,d.full_header,d.header_identity);pin("own body "+d.name,d.full_declaration,d.declaration_identity);
 const old=I.draft.declarations.find(x=>x.name===d.name);check("literal old header "+d.name,old.full_header===d.full_header);
 if(d.name!=="pow_two_mod_nine")check("literal old body "+d.name,old.full_declaration===d.full_declaration);
}
check("four types",I.types.types.length===4);
for(const t of I.types.types){const d=I.declarations.declarations.find(d=>d.name===t.name);
 check("public header "+t.name,!!d&&!d.private&&d.full_header===t.source_header);
 check("full quantified type "+t.name,norm(T.typeFromHeader(d.full_header))===norm(t.complete_imported_type));
 check("current full body "+t.name,t.full_declaration===d.full_declaration);
 check("whole imported example "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.driver_example);
 check("explicit RHS "+t.name,t.driver_example.includes("@"+t.qualified_name));pin("example hash "+t.name,t.driver_example,t.driver_example_identity);
}
const sa=[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),da=[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
check("ordered four audits",sa.length===4&&eq(sa,da)&&eq(sa,I.types.ordered_qualified_audits)&&eq(sa,I.types.types.map(t=>t.qualified_name)));
let f=I.inverse.before.whole_utf8;pin("inverse before",f,I.inverse.before.pin);
for(const r of I.inverse.regions){check("exact before region",f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
check("whole forward",f===I.source&&I.inverse.after.whole_utf8===I.source);
let b=I.source;for(const r of [...I.inverse.regions].reverse()){check("exact after region",b.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}
check("whole reverse",b===I.inverse.before.whole_utf8);check("one private proof region",I.inverse.regions.length===1&&I.inverse.regions[0].before.startsWith("private theorem pow_two_mod_nine"));
check("historical finding exact",I.inverse.finding===I.finding_pin.git_blob);
check("six literal donors",I.reuse.literal_adapters.length===6);
for(const r of I.reuse.literal_adapters){const n=I.closure.nodes.find(n=>n.module===r.donor.module);
 check("full donor extent "+r.donor.name,n.full_source_utf8.slice(r.donor.source_start_utf16,r.donor.source_end_utf16)===r.donor.full_declaration);
 check("literal donor "+r.donor.name,r.donor.full_declaration===r.target.full_declaration);
 check("own donor extent "+r.donor.name,I.source.slice(r.target.source_start_utf16,r.target.source_end_utf16)===r.target.full_declaration);
}
check("27 project contracts 11 suppliers",I.contracts.contracts.length===27&&I.contracts.whole_suppliers.length===11);
check("28 SDK contracts 9 sources",I.standard.contracts.length===28&&I.standard.whole_sources.length===9);
for(const [label,rs,ws] of [["project",I.contracts.contracts,I.contracts.whole_suppliers],["SDK",I.standard.contracts,I.standard.whole_sources]]){
 for(const w of ws){pin(label+" whole "+w.module,w.full_source_utf8,w.source);if(label==="SDK")check("official419 "+w.module,w.official_url.includes("leanprover/lean4")&&w.official_url.includes("v4.19.0"));}
 for(const r of rs){const w=ws.find(w=>w.source.git_blob===r.source.git_blob);
 check(label+" exact source "+r.qualified_name,!!w&&eq(w.source,r.source));check(label+" full extent "+r.qualified_name,w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
 check(label+" full header "+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&r.full_header.includes(r.name.split(".").pop()));
 pin(label+" header hash "+r.qualified_name,r.full_header,r.header_identity);pin(label+" body hash "+r.qualified_name,r.full_declaration,r.declaration_identity);
 }
}
for(const q of [...new Set(I.source.match(/\b(?:Nat|List|Classical)\.[A-Za-z_][A-Za-z0-9_']*/g)||[])])check("explicit SDK reference "+q,I.standard.contracts.some(r=>r.qualified_name===q));
check("no pow_mod SDK import",!I.standard.contracts.some(r=>r.qualified_name==="Nat.pow_mod"));
check("current124 and unique1029",I.providers.providers.length===124&&I.current.excluded_source_ids.length===1029&&new Set(I.current.excluded_source_ids).size===1029);
check("own source fresh",!I.current.excluded_source_ids.includes(I.source_pin.git_blob));
check("Port source fresh",!I.current.excluded_source_ids.includes(I.port_API.subject.source.git_blob));
check("complete29 unique graph",I.closure.nodes.length===29&&new Set(I.closure.nodes.map(n=>n.module)).size===29);
let nq=0,np=0;for(const n of I.closure.nodes){pin("graph source "+n.module,n.full_source_utf8,n.source);
 const imp=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));check("literal imports "+n.module,eq(imp,n.imports));
 if(n.object){nq++;const r=I.providers.providers.find(r=>r.module===n.module&&r.source.git_blob===n.source.git_blob);check("current provider source/object "+n.module,!!r&&eq(r.source,n.source)&&eq(r.object,n.object));check("provider locator "+n.module,eq(I.providers.providers[n.qualification.path[1]].source,n.source));}else np++;
}
check("27 qualified plus two pending",nq===27&&np===2);
const pos=new Map(I.closure.topological_order.map((m,i)=>[m,i]));for(const e of I.closure.edges)check("dependency order "+e.from+" -> "+e.to,pos.has(e.from)&&pos.has(e.to)&&pos.get(e.to)<pos.get(e.from));
check("two exact SDK boundaries",eq(I.closure.standard_edges,[{from:"P196.Foundations.LychrelDigitSums",to:"Std"},{from:"P196.SaturatedProfile.PrefixModel",to:"Lean.Elab.Tactic.Omega"}]));
const port=I.closure.nodes.find(n=>n.module==="P196.OriginalMotifPortBalance");
check("Port API exact source",eq(port.source,I.port_API.subject.source)&&port.full_source_utf8===I.port_API.whole_source_utf8);
check("Port peer source/driver/API",eq(port.source,I.port_peer.subject.source)&&eq(I.port_API.subject.driver,I.port_peer.subject.driver)&&eq(I.port_API_pin,I.port_peer.subject.API));
check("Port peer closed status",I.port_peer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
check("own final graph node",eq(I.closure.nodes.at(-1).source,I.source_pin)&&I.closure.nodes.at(-1).full_source_utf8===I.source);
check("Native9 authority exact",eq(I.closure.current_authority,I.authority));
return{schema:"P196_GAIN_RESIDUE_COMPLETE_STATIC_CHECKS_V1",status:rows.every(r=>r.ok)?"PASS":"FINDINGS",checks:rows,counts:{comparisons:rows.length,passed:rows.filter(r=>r.ok).length,failed:rows.filter(r=>!r.ok).length},execution:{Lean_invocations:0,provider_compiler_invocations:0,native_observer_invocations:0,original_endpoint_requests:0}};
}