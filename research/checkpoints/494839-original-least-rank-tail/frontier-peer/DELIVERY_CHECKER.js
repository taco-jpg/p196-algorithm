function checkLeastRankTailDelivery(input,readText,identity){
const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),peq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),M=doc(input.MAP),E=doc(input.APPEND),A=doc(input.API),I=doc(input.INDEX),files=M.files.concat(E.files).map(r=>({path:r.path,pin:r.pin||r}));
ok("complete map and append identities",peq(identity(raw(input.MAP)),input.MAP)&&peq(identity(raw(input.APPEND)),input.APPEND));
ok("append exact main map",peq(E.main_map,input.MAP));
ok("exact20 unique research placements",files.length===20&&new Set(files.map(r=>r.path)).size===20&&files.every(r=>r.path.startsWith(M.root+"/")&&!r.path.includes("..")&&!r.path.endsWith("ACTIVATE.json")));
for(const [i,r]of files.entries()){
 ok("whole author placement "+i,peq(identity(raw(r.pin)),r.pin));
 const b=input.readbacks.find(x=>x.path===r.path);
 ok("independent author readback "+i,!!b&&peq(b.pin,r.pin)&&b.whole_utf8_readback===true);
}
for(const[key,p]of Object.entries({source:A.subject.source,driver:A.subject.driver,API:input.API,INDEX:input.INDEX,contracts:A.direct_defining_contracts.document,closure:A.complete_source_closure.document,declarations:A.declaration_document,full_types:A.public_type_document,addition:A.whole_addition_inverse,parent_qualification:A.current_parent_peer_qualification,minimum_credit:A.private_minimum_credit,suppliers:A.whole_supplier_sources.document}))
 ok("mapped complete role "+key,files.some(r=>peq(r.pin,p)));
ok("all16 INDEX leaves mapped",I.files.length===16&&I.files.every(r=>files.some(m=>r.path===m.path&&peq(r.pin||r,m.pin))));
ok("author625 static zero findings retained",A.author_static_checks.comparisons===625&&A.author_static_checks.findings===0);
ok("Markdown handoff exact and pending",peq(identity(raw(input.HANDOFF)),input.HANDOFF)&&raw(input.HANDOFF).includes("41024c0b2613f85882962032ce639db4a170c4b0")&&raw(input.HANDOFF).includes("1c6b627c4ee5dd153eccbf1849db12728ee05fc6"));
return{schema:"P196_LEAST_RANK_TAIL_FRONTIER_DELIVERY_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,execution:{source:false,driver:false,native:false,original_endpoints:false,refs:false}};
}
