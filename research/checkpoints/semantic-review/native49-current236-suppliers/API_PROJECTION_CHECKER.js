function projectNative49Subject(S,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true});
 const A=JSON.parse(S.API.raw),C=JSON.parse(S.closure.raw),P=JSON.parse(S.peer.raw),t=S.target;
 for(const k of ["source","driver","API","closure","peer"])ck("whole."+k,H.equal(H.textPin(S[k].raw),S[k].pin));
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const imports=s=>[...H.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=s=>[...H.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 ck("fixed.source",H.equal(t.source,S.source.pin));ck("fixed.driver",H.equal(t.public_type_audit.source,S.driver.pin));
 ck("fixed.API",H.equal(t.api,S.API.pin));ck("fixed.peer",H.equal(t.peer,S.peer.pin));
 ck("source.full_text",at(A,t.api_source_text_path)===S.source.raw);ck("driver.full_text",at(A,t.api_driver_text_path)===S.driver.raw);
 ck("fixed.imports",H.equal(t.imports,imports(S.source.raw)));
 const da=audits(S.driver.raw),sa=audits(S.source.raw),qa=sa.map(n=>n.includes(".")?n:t.namespace+"."+n);
 ck("driver.ordered_audits",H.equal(da,t.audits));ck("source.namespace_audits",H.equal(qa,t.audits));
 ck("API.ordered_audits",H.equal(at(A,t.api_ordered_audits_path),t.audits));
 ck("peer.status",P.status===t.peer_status);ck("peer.findings",H.equal(at(P,t.peer_findings_check.path),t.peer_findings_check.expected));
 const sub=P.subject||P;
 for(const k of ["source","driver","API"])ck("peer."+k,H.equal(sub[k],S[k].pin));
 ck("peer.module_when_present",sub.module===undefined||sub.module===t.module);
 ck("API.complete_type_count",Array.isArray(A.public_types)&&A.public_types.length===t.public_type_audit.public_type_count);
 ck("driver.complete_type_commands",[...H.maskLean(S.driver.raw).matchAll(/^\s*(?:#check\b|example\b)/gm)].length===t.public_type_audit.public_type_count);
 const candidates=[["used_defining_contracts","complete_contracts"],["used_defining_contracts","contracts"],["direct_defining_contracts"]];
 const cp=candidates.find(p=>{try{return Array.isArray(at(A,p));}catch{return false;}});
 ck("API.complete_contract_path",!!cp);if(!cp)throw Error("No contracts "+t.module);
 const cs=at(A,cp);
 ck("closure.nodes",Array.isArray(C.nodes));
 const root=C.nodes.find(n=>n.module===t.module);
 ck("closure.root.source",!!root&&H.equal(root.source,S.source.pin));
 ck("closure.root.full_source",!!root&&root.full_source_utf8===S.source.raw);
 if(root?.driver)ck("closure.root.driver",H.equal(root.driver,S.driver.pin));
 const nodes=C.nodes.map(n=>{if(n.full_source_utf8!==undefined)ck("closure.whole_source."+n.module,H.equal(H.textPin(n.full_source_utf8),n.source));const {full_source_utf8,full_driver_utf8,...v}=n;return v;});
 for(const [i,c]of cs.entries()){
  ck("contract."+i+".complete",typeof c.full_header==="string"&&typeof c.full_declaration==="string");
  if(c.header_identity)ck("contract."+i+".header_identity",H.equal(H.textPin(c.full_header),c.header_identity));
  if(c.declaration_identity)ck("contract."+i+".body_identity",H.equal(H.textPin(c.full_declaration),c.declaration_identity));
 }
 const projection={schema:"P196_NATIVE49_SUBJECT_COMPACT_EXACT_API_PROJECTION_V1",index:t.index,module:t.module,
 source:S.source.pin,driver:S.driver.pin,API:S.API.pin,closure:S.closure.pin,peer:S.peer.pin,
 peer_status:P.status,peer_identity_layout:t.peer_identity_layout,peer_findings_check:t.peer_findings_check,
 source_text_paths:[t.api_source_text_path],driver_text_paths:[t.api_driver_text_path],ordered_audit_paths:[t.api_ordered_audits_path],
 imports:imports(S.source.raw),raw_source_audits:sa,ordered_audits:da,public_type_count:A.public_types.length,
 complete_public_types:A.public_types,contract_path:cp,contracts:cs,historical_closure_nodes:nodes,
 primary_API_and_closure_unchanged:true,source_and_driver_unchanged:true};
 return{schema:"P196_NATIVE49_SUBJECT_COMPACT_API_CHECKS_V1",index:t.index,module:t.module,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),projection,execution:{native:0,source:0,driver:0,graph:0,original_helpers:0}};
}
