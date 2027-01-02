function checkNative43ReturnedAuditNameAlias(input,H){
const checks=[],findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const c=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push(name);};
const docs=input.documents;
for(const k of Object.keys(docs).sort()){const w=docs[k];c("whole document "+k,H.equal(H.textPin(w.raw),w.pin));}
for(const name of ["returned"]){
 const w=k=>docs[name+"_"+k],j=k=>JSON.parse(w(k).raw);
 const before=j("API_before"),after=j("API_after"),oldPeer=j("peer_before"),peer=j("peer_after"),inv=j("inverse"),names=before.ordered_axiom_audits.map(x=>x.slice("#print axioms ".length));
 const reduced=JSON.parse(w("API_after").raw);delete reduced.native43_ordered_axiom_audit_names;
 c(name+" exactly one additional API field",Object.keys(after).length===Object.keys(before).length+1&&!Object.hasOwn(before,"native43_ordered_axiom_audit_names")&&eq(reduced,before));
 c(name+" commands are complete qualified audit commands",before.ordered_axiom_audits.every(x=>/^#print axioms P196\.[A-Za-z0-9_.]+$/.test(x)));
 c(name+" exact ordered names",eq(after.native43_ordered_axiom_audit_names,names));
 const sourceNames=[...w("source").raw.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1].includes(".")?x[1]:before.subject.namespace+"."+x[1]);
 const driverNames=[...w("driver").raw.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1]);
 c(name+" source audit names",eq(names,sourceNames));
 c(name+" driver audit names",eq(names,driverNames));
 c(name+" source complete API text",before.subject.full_source_utf8===w("source").raw&&after.subject.full_source_utf8===w("source").raw);
 c(name+" driver complete API text",before.subject.full_driver_utf8===w("driver").raw&&after.subject.full_driver_utf8===w("driver").raw);
 c(name+" source identity",H.equal(before.subject.source,w("source").pin)&&H.equal(after.subject.source,w("source").pin));
 c(name+" driver identity",H.equal(before.subject.driver,w("driver").pin)&&H.equal(after.subject.driver,w("driver").pin));
 c(name+" original peer source",H.equal(oldPeer.subject.source,w("source").pin));
 c(name+" original peer driver",H.equal(oldPeer.subject.driver,w("driver").pin));
 c(name+" original peer API",H.equal(oldPeer.subject.API,w("API_before").pin));
 c(name+" current peer source",H.equal(peer.subject.source,w("source").pin));
 c(name+" current peer driver",H.equal(peer.subject.driver,w("driver").pin));
 c(name+" current peer API",H.equal(peer.subject.API,w("API_after").pin));
 c(name+" current peer retains whole peer",H.equal(peer.retained_whole_source_type_API_peer,w("peer_before").pin));
 c(name+" current peer retains original API",H.equal(peer.retained_original_API,w("API_before").pin));
 c(name+" exact status retained",peer.status===oldPeer.status);
 c(name+" complete mathematical peer findings retained",eq(oldPeer.findings,[])&&eq(peer.findings,[]));
 c(name+" public type count unchanged",eq(after.public_types,before.public_types)&&peer.full_public_types===before.public_types.length);
 c(name+" exact type qualified names",eq(before.public_types.map(x=>x.qualified_name),names));
 c(name+" inverse pins",H.equal(inv.before,w("API_before").pin)&&H.equal(inv.after,w("API_after").pin));
 c(name+" inverse selector",inv.exact_added_field==="native43_ordered_axiom_audit_names");
 const r=inv.region;
 c(name+" inverse before span",w("API_before").raw.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);
 c(name+" inverse after span",w("API_after").raw.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);
 c(name+" whole forward inverse",w("API_before").raw.slice(0,r.start_utf16)+r.after+w("API_before").raw.slice(r.start_utf16+r.before.length)===w("API_after").raw);
 c(name+" whole reverse inverse",w("API_after").raw.slice(0,r.start_utf16)+r.before+w("API_after").raw.slice(r.start_utf16+r.after.length)===w("API_before").raw);
 c(name+" peer exact inverse",H.equal(peer.whole_API_inverse,w("inverse").pin));
 c(name+" zero subject invocations",Object.values(peer.execution).every(x=>x===0));
}
return {schema:"P196_NATIVE43_AUDIT_NAME_ALIAS_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_EXACT_METADATA_ONLY_AUDIT_ALIAS",comparisons:checks.length,checks,findings,actual_invocations:0};
}
