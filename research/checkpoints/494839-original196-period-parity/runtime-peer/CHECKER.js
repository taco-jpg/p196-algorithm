function reviewParityPacket(I,H){
const Q=[],D={},eq=(a,b)=>H.equal(a,b),t=(n,p)=>Q.push({name:n,pass:!!p}),P=k=>I.docs[k].pin,R=k=>I.docs[k].raw;
for(const[k,r]of Object.entries(I.docs)){t("bytes."+k,eq(H.textPin(r.raw),r.pin));if(!["source","driver"].includes(k))D[k]=JSON.parse(r.raw);}
const A=D.current_api,S=R("source"),V=R("driver"),ds=D.declarations.declarations,T=D.types.types,C=D.current_contracts,Z=D.current_stdlib,G=D.closure;
t("subject",eq(A.subject.source,P("source"))&&eq(A.subject.driver,P("driver"))&&A.whole_source_utf8===S);
t("declarations",eq(A.own_declarations,ds)&&ds.length===9&&ds.filter(x=>x.private).length===7&&eq(A.declaration_document,P("declarations")));
for(const[i,r]of ds.entries()){t("declaration."+i,r.index===i&&eq(r.source,P("source"))&&S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header)&&eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity));}
t("complete-driver",A.complete_public_type_driver.whole_utf8===V&&eq(A.complete_public_type_driver.source,P("driver")));
t("type-packet",eq(A.public_types,T)&&eq(A.public_type_document,P("types"))&&T.length===2);
const pub=ds.filter(x=>!x.private);
for(const[i,r]of T.entries()){const d=pub[i],e=A.complete_public_type_driver.examples[i],h=r.full_header,j=h.lastIndexOf(" :\n"),full="example :\n  ∀\n"+h.slice(h.indexOf("\n")+1,j)+",\n"+h.slice(j+3)+" :=\n  "+r.qualified_name+"\n";t("full-type."+i,r.qualified_name===d.qualified_name&&r.full_header===d.full_header&&r.full_declaration===d.full_declaration&&r.full_example===full&&e.full_example===full&&V.slice(e.start_utf16,e.end_utf16)===full);}
const audits=[...V.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);t("ordered-audits",audits.length===2&&eq(audits,A.ordered_audits)&&eq(audits,D.types.ordered_audits)&&eq(audits,[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>A.subject.namespace+"."+m[1])));
const pm=new Map(I.project.map(r=>[r.module,r]));for(const[i,r]of I.project.entries())t("supplier."+i,eq(H.textPin(r.raw),r.pin)&&eq(C.whole_suppliers[i].source,r.pin));
t("42-contracts",C.contracts.length===42&&eq(A.direct_defining_contracts,C.contracts)&&eq(A.contract_document,P("current_contracts")));
for(const[i,r]of C.contracts.entries()){const w=pm.get(r.module);t("project-contract."+i,!!w&&eq(w.pin,r.source)&&w.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header)&&eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity));}
const sm=new Map(I.std.map(r=>[r.pin.git_blob,r]));for(const[i,r]of I.std.entries())t("Std-source."+i,eq(H.textPin(r.raw),r.pin));
t("28-Std-contracts",Z.contracts.length===28&&eq(A.standard_library_reuse.document,P("current_stdlib")));
for(const[i,r]of Z.contracts.entries()){const w=sm.get(r.source.git_blob),n=r.qualified_name.split(".").at(-1);t("Std-complete-contract."+i,!!w&&w.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&eq(H.textPin(r.full_declaration),r.declaration_identity)&&new RegExp("\\b(?:theorem|def|abbrev)\\s+"+n+"\\b").test(r.full_declaration));}
const cp=A.private_adapter_credit,fit=ds.find(r=>r.name==="realizes_fits"),oldfit=C.contracts.find(r=>r.name==="realizes_fits");t("literal-realizes-fits",fit.full_declaration===cp.full_declaration_utf8&&fit.full_declaration===oldfit.full_declaration&&eq(cp.supplier_source,oldfit.source));
const v=D.prepublication_correction;let f=v.prior_whole_utf8;
t("preflight-pins",eq(H.textPin(f),v.prior_source)&&v.current_whole_utf8===S);
for(const[i,e]of v.edits.entries()){t("preflight-forward."+i,f.split(e.old).length===2);f=f.replace(e.old,e.new);}t("preflight-result",f===S);
for(let i=v.edits.length-1;i>=0;i--){const e=v.edits[i];t("preflight-inverse."+i,f.split(e.new).length===2);f=f.replace(e.new,e.old);}t("preflight-original",f===v.prior_whole_utf8);
for(const k of["source","driver"]){const a=D.addition[k];t("whole-addition."+k,a.before_utf8===""&&a.after_utf8===R(k)&&eq(a.after,P(k))&&eq(a.before,H.textPin("")));}
const names={standard:["stdlib","current_stdlib"],contracts:["contracts","current_contracts"],api:["api","current_api"]};
for(const r of D.metadata_inverse.documents){const[b,a]=names[r.name];t("metadata-inverse."+r.name,eq(r.before.pin,P(b))&&eq(r.after.pin,P(a))&&r.before.full_utf8===R(b)&&r.after.full_utf8===R(a));}
const clone=x=>JSON.parse(JSON.stringify(x)),patched={STANDARD_LIBRARY_CONTRACTS:clone(D.stdlib),IMPORTED_CONTRACTS:clone(D.contracts)};
for(const[i,r]of D.metadata_inverse.rows.entries()){let a=patched[r.document];for(const k of r.path.slice(0,-1))a=a[k];let k=r.path.at(-1);t("metadata-four-corrections."+i,eq(a[k],r.before));a[k]=r.after;}
t("complete-corrected-Std",eq(patched.STANDARD_LIBRARY_CONTRACTS,Z));t("complete-corrected-project",eq(patched.IMPORTED_CONTRACTS,C));
for(const k of["subject","whole_source_utf8","own_declarations","public_types","complete_public_type_driver","complete_source_closure","ordered_audits","counts"])t("unchanged-own-scope."+k,eq(D.api[k],A[k]));
t("iterPairs-header",C.contracts[36].full_header==="def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)");
const table=D.current106.providers,mods=new Map(G.nodes.map(r=>[r.module,r]));
t("current106-preserves98",eq(table.slice(0,98),D.actual98.providers)&&table.length===106&&D.current106.counts.new_mathematical_admissions===0);
t("76-nodes",G.nodes.length===76&&mods.size===76&&G.topological_order.length===76&&new Set(G.topological_order).size===76);
let qualified=0,external=0,own=0;
for(const[i,n]of G.nodes.entries()){
t("node-index."+i,n.index===i);
if(n.qualified_provider){qualified++;const r=n.qualified_provider.path.reduce((a,k)=>a[k],D.actual94),now=table.find(a=>a.module===n.module);t("qualified-node."+i,eq(r,n.original_scope_row)&&eq(r,now)&&eq(r.source,n.source)&&eq(r.imports,n.imports));}
else if(n.module===A.subject.module){own++;t("own-node."+i,eq(n.source,P("source"))&&eq(n.imports,[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1])));}
else{external++;const r=table.find(a=>a.module===n.module);t("archived-node."+i,!!r&&eq(r.source,n.source)&&eq(r.imports,n.imports)&&r.object.sha256===n.historical_object_sha256&&n.provider_replay_authorized===false);}
}
t("72-plus3-plus-own",qualified===72&&external===3&&own===1);
const edges=G.nodes.flatMap(n=>n.imports.filter(m=>mods.has(m)).map(m=>n.module+" -> "+m)).sort(),declared=G.edges.map(r=>r.importer+" -> "+r.imported).sort();
t("107-edges",edges.length===107&&eq(edges,declared));t("topological",G.edges.every(r=>G.topological_order.indexOf(r.imported)<G.topological_order.indexOf(r.importer)));
t("current-subject-unconsumed",D.current1004.count===1004&&!D.current1004.excluded_source_ids.includes(P("source").git_blob));
const readback=D.modular_readback;
t("three-objects-readback",readback.rows.length===3&&readback.lean_invocations===0&&readback.original_log_requests===0);
for(let i=0;i<3;i++){
 const p=table[103+i],e=I.archived[i],c=JSON.parse(e.compile_json.raw),a=JSON.parse(e.audit_json.raw),r=JSON.parse(e.replay_json.raw),h=JSON.parse(e.hashes_json.raw),rb=readback.rows.find(x=>x.module===p.module);
 for(const[k,x]of Object.entries(e))t("archive-bytes."+i+"."+k,eq(H.textPin(x.raw),x.pin)&&eq(x.pin,p.qualification.archived_receipts[k]));
 t("archive-accepted-processes."+i,c.exit===0&&a.exit===0&&r.exit===0&&c.cmd.at(-1)===p.module.replaceAll(".","/")+".lean"&&r.cmd.at(-1)===p.module);
 t("archive-object-source-runtime."+i,h.src===p.source.sha256&&h.obj===p.object.sha256&&h.lean==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 t("archive-full-binary-readback."+i,rb.whole_bytes_read===true&&eq(rb.pin,p.object)&&eq(p.qualification.whole_object_readback,P("modular_readback")));
 t("archive-log-digests."+i,a.sha256_log===H.textPin(e.audit_log.raw).sha256&&c.sha256_log===H.textPin("").sha256&&r.sha256_log===H.textPin("").sha256);
 const ns=e.audit_lean_txt.raw.match(/^namespace (.+)$/m)[1],expected=[...e.audit_lean_txt.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]);
 const printed=[...e.audit_log.raw.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({name:m[1],axioms:m[2]?m[2].split(",").map(s=>s.trim()):[]}));
 t("archive-ordered-audits."+i,eq(printed.map(x=>x.name),expected)&&printed.length>0&&printed.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 t("archive-no-new-credit."+i,p.provider_compiler_invocations===0&&p.imported_type_audit_invocations===0&&p.new_full_public_type_credit===0&&p.original_endpoint_requests===0);
}
t("same-full-period-start",T.every(r=>r.full_header.includes("(hReturn : iterate profileSuccessor p c=c)")&&r.full_header.includes("(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)")));
t("parity-only",T[1].full_header.endsWith("p%2=0"));
const phase=[7,5,1,2,4,8],grid=[];
for(let n=0;n<6;n++)for(let p=0;p<6;p++){const values=[phase[n],phase[(n+p)%6],phase[(n+2*p)%6]],z=((values[0]+values[2]-2*values[1])%9+9)%9;grid.push({nMod6:n,pMod6:p,values,secondDifferenceMod9:z});t("finite-clock."+n+"."+p,(z===0)===(p%2===0));}
t("independent-grid-join",eq(grid,D.finite_grid.rows)&&D.finite_grid.completeCases===36);
return{schema:"P196_PERIOD_PARITY_WHOLE_PEER_CHECKS_V1",comparisons:Q.length,findings:Q.filter(r=>!r.pass),checks:Q,finite_residue_cases:36,source_invocations:0,driver_invocations:0,provider_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
