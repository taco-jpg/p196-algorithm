function peerPortBalance(I){
 const W=I.documents,J=k=>JSON.parse(W[k].raw),H=I.textPin,C=[],F=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(name,pass)=>{C.push({name,pass:!!pass});if(!pass)F.push({name});};
 const im=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(r=>r[1]),au=x=>[...x.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(r=>r[1]);
 for(const[k,w]of Object.entries(W))ck("whole immutable input "+k,pin(H(w.raw),w.pin));
 const s=W.source.raw,d=W.driver.raw,A=J("API"),D=J("declarations"),T=J("types"),K=J("contracts"),S=J("sdk"),G=J("closure"),R=J("reuse"),N=J("addition"),P=J("actual121"),Old=J("actual118"),X=J("current1025");
 ck("API exact source",pin(A.subject.source,W.source.pin)&&A.whole_source_utf8===s);
 ck("API exact driver",pin(A.subject.driver,W.driver.pin)&&pin(A.complete_public_type_driver.source,W.driver.pin)&&A.complete_public_type_driver.whole_utf8===d);
 ck("API exact declaration document",pin(A.declaration_document,W.declarations.pin));
 ck("API exact type document",pin(A.public_type_document,W.types.pin));
 ck("API exact contract document",pin(A.contract_document,W.contracts.pin));
 ck("API exact closure",pin(A.complete_source_closure,W.closure.pin));
 ck("API exact SDK document",pin(A.standard_library_reuse.document,W.sdk.pin));
 ck("nine own declarations",D.declarations.length===9&&A.own_declarations.length===9);
 ck("eight complete public types",T.types.length===8&&A.public_types.length===8);
 ck("seven ordered audits",A.ordered_audits.length===7&&eq(A.ordered_audits,T.ordered_qualified_audits));
 ck("source ordered audits",eq(au(s),A.ordered_audits));ck("driver ordered audits",eq(au(d),A.ordered_audits));
 const pub=D.declarations.filter(r=>!r.private);
 for(let i=0;i<D.declarations.length;i++){const r=D.declarations[i];ck("source declaration extent "+i,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("source declaration owner "+i,pin(r.source,W.source.pin));ck("header hash "+i,pin(H(r.full_header),r.header_identity));ck("declaration hash "+i,pin(H(r.full_declaration),r.declaration_identity));ck("API declaration literal "+i,eq(A.own_declarations[i],r));}
 for(let i=0;i<T.types.length;i++){const r=T.types[i],o=pub[i];ck("public type source header "+i,r.name===o.name&&r.full_header===o.full_header);ck("source complete declaration "+i,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("driver complete example "+i,d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);ck("type source and driver "+i,pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));ck("bare theorem fully quantified "+i,r.full_imported_example.startsWith("example :")&&r.full_imported_example.endsWith("@"+r.qualified_name));ck("API type literal "+i,eq(A.public_types[i],r));}
 ck("single original source import",eq(im(s),["P196.OriginalMotifCertificate"]));ck("driver only own import",eq(im(d),[G.root]));
 ck("two whole source additions",N.regions.length===2);
 for(const r of N.regions){const target=r.after_identity.git_blob===W.source.pin.git_blob?s:d;ck("complete addition "+r.name,r.before===""&&r.after===target&&pin(H(r.after),r.after_identity));}
 ck("eight complete imported contracts",K.contracts.length===8&&A.direct_defining_contracts.length===8);
 for(let i=0;i<K.contracts.length;i++){const r=K.contracts[i],w=K.whole_sources.find(w=>pin(w.source,r.source));ck("contract extent "+i,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("contract header hash "+i,pin(H(r.full_header),r.header_identity));ck("contract full hash "+i,pin(H(r.full_declaration),r.declaration_identity));ck("API contract full row "+i,eq(A.direct_defining_contracts[i],r));}
 for(const w of K.whole_sources){ck("project whole supplier hash "+w.module,pin(H(w.full_source_utf8),w.source));ck("project actual121 supplier "+w.module,P.providers.some(p=>p.module===w.module&&pin(p.source,w.source)));}
 ck("18 SDK contracts",S.contracts.length===18&&S.whole_sources.length===6);
 for(let i=0;i<S.contracts.length;i++){const r=S.contracts[i],w=S.whole_sources.find(w=>pin(w.source,r.source));ck("SDK exact full span "+i,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("SDK exact header hash "+i,pin(H(r.full_header),r.header_identity));ck("SDK exact body hash "+i,pin(H(r.full_declaration),r.declaration_identity));}
 for(const w of S.whole_sources)ck("SDK whole source "+w.source.git_blob,pin(H(w.full_source_utf8),w.source));
 ck("private reuse full equality",R.identical_whole_declaration===true&&R.donor.full_declaration===R.recipient.full_declaration&&s.slice(R.recipient.source_start_utf16,R.recipient.source_end_utf16)===R.donor.full_declaration);
 ck("private donor outside imports",!G.nodes.some(n=>n.module===R.donor.module)&&R.compiled_dependency===false);
 ck("14-module graph",G.nodes.length===14&&G.counts.qualified_providers===13&&G.counts.pending_parents===0&&G.counts.own_pending===1);
 for(const n of G.nodes){ck("graph whole source hash "+n.module,pin(H(n.full_source_utf8),n.source));ck("graph literal imports "+n.module,eq(im(n.full_source_utf8),n.imports));if(n.module===G.root){ck("own graph source",pin(n.source,W.source.pin)&&n.object===null);}else{const p=Old.providers[n.qualification.provider_index],q=P.providers.find(p=>p.module===n.module);ck("historical118 provider path "+n.module,p?.module===n.module&&pin(p?.source,n.source)&&pin(p?.object,n.object)&&pin(n.qualification.table,W.actual118.pin));ck("current121 exact retained provider "+n.module,q?.module===n.module&&pin(q?.source,n.source)&&pin(q?.object,n.object));}}
 for(const e of G.edges)ck("exact topology "+e.from+" → "+e.to,G.topological_order.indexOf(e.to)>=0&&G.topological_order.indexOf(e.to)<G.topological_order.indexOf(e.from));
 ck("current1025 own unconsumed",X.count===1025&&!X.excluded_source_ids.includes(W.source.pin.git_blob));
 ck("all author delivery whole reads",I.delivery_rows.length===20&&I.delivery_rows.every(r=>r.exact&&pin(r.pin,r.observed)));
 ck("no execution claims",Object.values(A.execution).every(x=>x===0));
 return {schema:"P196_ORIGINAL_MOTIF_PORT_BALANCE_DISTINCT_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,passed:C.length-F.length,findings:F,checks:C};
}
