function checkRepair45(A,V,R,P,parse){
const checks=[];const c=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});const eq=(id,a,b)=>c(id,P.equal(a,b),{actual:a,expected:b});
eq("source.pin",P.textPin(A.full_source),A.source);eq("source.new_pin",A.source,V.current);eq("source.old_pin",P.textPin(V.old_text),V.old);eq("source.old_new_differ",V.old.git_blob===V.current.git_blob,false);c("source.exact_successor",V.new_text===A.full_source);eq("inverse.regions",V.operations.length,3);
let t=V.old_text;for(const[i,o]of V.operations.entries()){c("inverse.forward."+i,t.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);t=t.slice(0,o.offset_utf16)+o.after+t.slice(o.offset_utf16+o.before.length);}c("inverse.forward_whole",t===V.new_text);
for(const[i,o]of [...V.operations].reverse().entries()){c("inverse.reverse."+i,t.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);t=t.slice(0,o.offset_utf16)+o.before+t.slice(o.offset_utf16+o.after.length);}c("inverse.reverse_whole",t===V.old_text);
const old=parse(V.old_text,A.module,V.old,P),fresh=parse(A.full_source,A.module,A.source,P);
eq("own.count",fresh.declarations.length,20);eq("own.audits",fresh.audits,old.audits);eq("own.audit_count",fresh.audits.length,12);eq("own.options",fresh.options,old.options);
eq("imports.original",old.imports,["P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedAlgebra"]);eq("imports.current",fresh.imports,[...old.imports,"P196.W20ScalarT240.Terminal65EightSeventhRefinedAlgebra"]);
const changes=[];for(const d of fresh.declarations){const prev=old.declarations.find(x=>x.name===d.name);c("header.exists."+d.name,!!prev);eq("header.exact."+d.name,d.full_type,prev.full_type);if(d.full_declaration!==prev.full_declaration)changes.push(d.name);}
eq("changed_bodies",changes,["ninth_certificate","ninth_ports"]);eq("unchanged_bodies",fresh.declarations.length-changes.length,18);
eq("api.own",A.own_declarations,fresh.declarations);
c("certificate.normalization",fresh.declarations.find(x=>x.name==="ninth_certificate").full_declaration.includes("dsimp only [NinthGate, NinthPort, NoTrap]\n  decide +kernel"));
c("ports.normalization",fresh.declarations.find(x=>x.name==="ninth_ports").full_declaration.includes("dsimp only [NinthGate]\n    rw [←image66,←image67,←image68]"));
c("first_certificate_unchanged",fresh.declarations.find(x=>x.name==="first_certificate").full_declaration===old.declarations.find(x=>x.name==="first_certificate").full_declaration);
for(const token of ["sorry","admit","native_decide","#eval","axiom "])c("new_source.absent."+token,!A.full_source.includes(token));
const E=A.original_evidence;eq("evidence.stdout_pin",P.textPin(E.stdout.text),E.stdout.pin);eq("evidence.source",E.receipt.value.source,V.old);eq("evidence.status",E.receipt.value.status,"REJECTED");eq("evidence.exit",E.receipt.value.exit_code,1);eq("evidence.invocation",E.receipt.value.original_invocations,1);eq("evidence.provider_replay",E.receipt.value.accepted_provider_invocations,0);
eq("evidence.stdout_digest",E.receipt.value.stdout,{bytes:E.stdout.pin.bytes,sha256:E.stdout.pin.sha256});
eq("evidence.consumed_source",E.consumed.value.target.source,V.old);eq("evidence.consumed_index",E.consumed.value.target.index,45);eq("evidence.reentry_false",E.consumed.value.reentry_allowed,false);eq("evidence.preentry_status",E.consumed.value.status,"CONSUMED_BEFORE_PROCESS_ENTRY");
for(const token of ["11:2: error: unknown identifier 'Terminal65EightSeventhRefined.eighth67'","22:2: error: unknown identifier 'Terminal65EightSeventhRefined.image66_eighth'","28:2: error: tactic 'decide' failed","95:2: error: failed to synthesize","107:17: error: tactic 'rewrite' failed"])c("evidence.measured."+token,E.stdout.text.includes(token));
const B=A.runtime_import_closure;eq("graph.missing",B.missing,[]);eq("graph.cycles",B.cycles,[]);eq("graph.nodes",B.nodes.length,20);eq("graph.project_edges",B.edges.filter(x=>x.kind==="project").length,22);eq("graph.sdk_edges",B.edges.filter(x=>x.kind==="sdk").length,1);
eq("graph.accepted",B.nodes.filter(x=>x.kind==="accepted_provider").length,18);eq("graph.pending_external",B.nodes.filter(x=>x.kind==="original64_subject").length,0);
const nmap=new Map(B.nodes.map(x=>[x.module,x]));eq("graph.unique_nodes",nmap.size,B.nodes.length);eq("whole.count",A.whole_sources.length,19);
const all=[];
for(const w of A.whole_sources){eq("whole.hash."+w.module,P.textPin(w.full_source),w.source);eq("whole.current."+w.module,w.source,nmap.get(w.module).source);const q=parse(w.full_source,w.module,w.source,P);eq("whole.imports."+w.module,q.imports,nmap.get(w.module).imports);all.push(...q.declarations);for(const imp of q.imports)c("graph.edge."+w.module+"->"+imp,B.edges.some(e=>e.from===w.module&&e.to===imp));}
for(const n of B.nodes.filter(x=>x.kind==="accepted_provider")){const row=R.find(x=>x.module===n.module);c("registry.present."+n.module,!!row);eq("registry.source."+n.module,n.source,row.source);eq("registry.object."+n.module,n.object,row.object);eq("registry.imports."+n.module,n.imports,row.imports);}
const added=nmap.get("P196.W20ScalarT240.Terminal65EightSeventhRefinedAlgebra");eq("added.accepted",added.kind,"accepted_provider");eq("added.source",added.source,V.accepted_added_supplier.source);eq("added.object",added.object,V.accepted_added_supplier.object);
eq("retained.count",A.retained_defining_contracts.length,275);eq("all.count",all.length,295);
const pool=new Map(A.whole_sources.map(x=>[x.module,x]));
for(const d of [...A.own_declarations,...A.retained_defining_contracts]){
 const w=pool.get(d.module);c("contract.module."+d.qualified_name,!!w);eq("contract.source."+d.qualified_name,d.source,w.source);c("contract.offset."+d.qualified_name,w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
 const id=P.textPin(d.full_declaration);eq("contract.body_pin."+d.qualified_name,{git_blob:d.declaration_identity.git_blob,bytes:d.declaration_identity.bytes,sha256:d.declaration_identity.sha256},id);
 c("contract.no_truncated_let."+d.qualified_name,!/\blet\s+\w+\s*$/.test(d.full_type));
}
eq("direct.count",A.direct_defining_contracts.length,7);
for(const d of A.direct_defining_contracts)c("direct.whole_binding."+d.qualified_name,A.retained_defining_contracts.some(x=>P.equal(x,d)));
eq("downstream.source",A.downstream_unchanged.subject.source.git_blob,"a4282bd2dfffda370f14521d774689886de56428");eq("downstream.disposition",A.downstream_unchanged.original_disposition.status,"UNINVOKED_MISSING_ACCEPTED_SUPPLIER");eq("downstream.invocations",A.downstream_unchanged.original_disposition.original_invocations,0);
const failures=checks.filter(x=>!x.ok);return{schema:"P196_NATIVE64_SOURCE45_REPAIR_AUTHOR_CHECKS_V1",summary:{checks:checks.length,findings:failures.length},checks,findings:failures,scope:"Static text/API/inverse/evidence comparison only; no Lean source, certificate, provider, controller or native execution."};
}
