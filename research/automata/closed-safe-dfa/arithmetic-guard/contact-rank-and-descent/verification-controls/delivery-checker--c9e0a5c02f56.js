function checkActualDescentDelivery(input,readText,identity){
const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p));
const peq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const M=doc(input.MAP),E=doc(input.APPEND),A=doc(input.API),I=doc(input.INDEX),H=doc(input.HANDOFF),C=doc(I.checks);
const files=M.files.concat(E.files),paths=files.map(x=>x.path);
ok("author map whole identity",peq(identity(raw(input.MAP)),input.MAP));
ok("author append whole identity and parent",peq(identity(raw(input.APPEND)),input.APPEND)&&peq(E.parent_map,input.MAP));
ok("exact18 independent delivery readbacks",files.length===18&&input.readbacks.length===18);
ok("unique complete research paths",new Set(paths).size===18&&paths.every(x=>x.startsWith(M.root+"/")&&!x.includes("..")&&!x.endsWith("ACTIVATE.json")));
for(const [i,r]of files.entries()){
 ok("delivery "+i+" complete content identity",peq(identity(raw(r.pin)),r.pin));
 const rb=input.readbacks.find(x=>x.path===r.path);
 ok("delivery "+i+" independent whole readback",!!rb&&peq(rb.pin,r.pin)&&rb.whole_utf8_readback===true);
}
for(const [path,p]of Object.entries({
 "FULL_API.json":input.API,"INDEX.json":input.INDEX,"DEFINING_CONTRACTS.json":I.contracts,
 "COMPLETE_SOURCE_CLOSURE.json":I.closure,"COMPLETE_DECLARATIONS.json":I.declarations,
 "FULL_PUBLIC_TYPES.json":I.full_types,"CURRENT_PARENT_PEER_QUALIFICATION.json":I.current_parent_qualification,
 "sources/CarrySwitchOriginalActualContactDescent.lean.txt":A.subject.source,
 "drivers/CarrySwitchOriginalActualContactDescentImportedPublicTypes.lean.txt":A.subject.driver
}))ok("canonical author role "+path,files.some(x=>x.path===M.root+"/"+path&&peq(x.pin,p)));
ok("author reported442static zero failures retained",C.comparisons===442&&C.failures===0&&I.comparisons===442&&I.failures===0);
ok("handoff exact subject/API/INDEX",peq(H.source,A.subject.source)&&peq(H.driver,A.subject.driver)&&peq(H.API,input.API)&&peq(H.INDEX,input.INDEX));
ok("handoff exact parent qualification",peq(H.current_parent_peer,I.current_parent_peer)&&peq(H.parent_qualification,I.current_parent_qualification));
ok("handoff complete type audit and closure counts",H.counts.public_types===2&&H.counts.ordered_audits===2&&H.counts.modules===78&&H.counts.qualified_providers===56&&H.counts.pending_parent_sources===21);
ok("latest zeroentry history exact",peq(H.latest_original35_preentry,A.latest_original35_preentry_authority));
ok("source/driver unchanged",M.source_and_driver_unchanged===true&&H.source_and_driver_unchanged===true);
return{schema:"P196_ACTUAL_CONTACT_DESCENT_FRONTIER_DELIVERY_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,execution:{native:false,source:false,driver:false,original_endpoints:false,refs:false}};
}
