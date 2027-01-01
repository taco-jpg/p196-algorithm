function checkPhaseNative8Repair(I) {
 const C=[],F=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass)=>{C.push({name,pass:!!pass});if(!pass)F.push({name});};
 const pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const W=I.documents,J=k=>JSON.parse(W[k].raw),H=I.textPin;
 for(const [k,w] of Object.entries(W))ck("whole pin "+k,pin(H(w.raw),w.pin));
 const s=W.source.raw,d=W.driver.raw,old=W.old_source.raw;
 const V=J("inverse"),D=J("declarations"),OD=J("old_declarations"),T=J("types"),OT=J("old_types");
 const K=J("contracts"),OK=J("old_contracts"),G=J("closure"),OG=J("old_closure"),P=J("actual121"),X=J("current1025"),A=J("adoption");
 ck("four changed regions",V.regions.length===4);
 let f=old;for(const r of V.regions){ck("unique old region "+r.declaration,f.split(r.old).length===2);f=f.replace(r.old,r.new);}
 ck("whole forward source",f===s);
 let b=s;for(const r of [...V.regions].reverse()){ck("unique new region "+r.declaration,b.split(r.new).length===2);b=b.replace(r.new,r.old);}
 ck("whole inverse source",b===old);
 ck("inverse complete before/after",V.full_before_utf8===old&&V.full_after_utf8===s);
 ck("unchanged imported driver",d===W.old_driver.raw);
 ck("declaration count",D.declarations.length===17&&OD.declarations.length===17);
 const changed=new Set(V.regions.map(r=>r.declaration));
 D.declarations.forEach((r,i)=>{const o=OD.declarations[i];ck("literal header "+r.name,r.full_header===o.full_header);ck("current declaration extent "+r.name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("current declaration owner "+r.name,pin(r.source,W.source.pin));if(!changed.has(r.name))ck("unchanged complete declaration "+r.name,r.full_declaration===o.full_declaration);});
 ck("four public types",T.types.length===4&&OT.types.length===4);
 for(let i=0;i<T.types.length;i++){const r=T.types[i],o=OT.types[i];ck("literal full type "+i,r.complete_source_type===o.complete_source_type&&r.complete_imported_type===o.complete_imported_type);ck("literal imported example "+i,r.full_imported_example===o.full_imported_example);ck("source type extent "+i,s.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16)===r.full_declaration);ck("driver example extent "+i,d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);ck("type owner "+i,pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));}
 ck("literal audit order",eq(T.ordered_axiom_audits,OT.ordered_axiom_audits));
 ck("source audits literal",eq([...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[...old.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1])));
 ck("all imported contracts retained",K.contracts.length===OK.contracts.length&&K.contracts.length===33);
 for(let i=0;i<K.contracts.length;i++){const r=K.contracts[i],o=OK.contracts[i],w=K.whole_suppliers.find(w=>w.module===r.module&&pin(w.source,r.source)),p=r.current_owner,q=P.providers[p.path[1]];
 ck("contract body/header literal "+i,r.full_declaration===o.full_declaration&&r.full_header===o.full_header);
 ck("contract source extent "+i,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
 ck("contract exact qualified owner "+i,pin(p.document,W.actual121.pin)&&q?.module===r.module&&pin(q?.source,r.source)&&pin(q?.object,p.object));}
 for(let i=0;i<K.whole_suppliers.length;i++){const w=K.whole_suppliers[i],o=OK.whole_suppliers[i];ck("whole supplier literal "+i,w.full_source_utf8===o.full_source_utf8&&pin(w.source,o.source));ck("whole supplier hash "+i,pin(H(w.full_source_utf8),w.source));}
 ck("exact current121 provider count",P.providers.length===121&&P.counts.providers===121);
 ck("current1025 consumed count",X.count===1025&&X.excluded_source_ids.length===1025);
 ck("old source consumed",X.excluded_source_ids.includes(W.old_source.pin.git_blob));
 ck("fresh source unconsumed",!X.excluded_source_ids.includes(W.source.pin.git_blob));
 ck("exact original rejection",A.rejected_sources.length===1&&pin(A.rejected_sources[0].source,W.old_source.pin));
 ck("source receipt binding",J("receipt").source?.git_blob===W.old_source.pin.git_blob||V.source_receipt.git_blob===W.receipt.pin.git_blob);
 ck("all26 graph modules retained",G.nodes.length===26&&G.nodes.length===OG.nodes.length);
 const seen=new Set();
 for(let i=0;i<G.nodes.length;i++){const n=G.nodes[i],o=OG.nodes[i];ck("topology module "+i,n.module===o.module);ck("whole node hash "+i,pin(H(n.full_source_utf8),n.source));ck("literal import edges "+i,eq(n.imports,o.imports));ck("topology unique "+i,!seen.has(n.module));seen.add(n.module);
 if(n.module===G.root){ck("fresh own node "+i,pin(n.source,W.source.pin)&&n.full_source_utf8===s&&n.object===null);}
 else{const q=P.providers[n.qualification.path[1]];ck("qualified node exact "+i,pin(n.qualification.document,W.actual121.pin)&&q?.module===n.module&&pin(q?.source,n.source)&&pin(q?.object,n.object));ck("inherited node source literal "+i,n.full_source_utf8===o.full_source_utf8&&pin(n.source,o.source));}}
 ck("literal project graph edges",eq(G.edges,OG.edges));ck("literal SDK edges",eq(G.standard_edges,OG.standard_edges));
 ck("current graph counts",G.counts.qualified_project_providers===25&&G.counts.pending_parent_sources===0&&G.counts.own_uncompiled===1);
 ck("ratified current authority",pin(G.current_authority.qualified121,W.actual121.pin)&&pin(G.current_authority.native8_adoption,W.adoption.pin)&&pin(G.current_authority.current1025,W.current1025.pin)&&pin(G.current_authority.root_ratification,W.ratification.pin));
 ck("SDK unchanged",pin(W.sdk.pin,I.retained_sdk));
 ck("driver has four full examples",([...d.matchAll(/^example\b/gm)]).length===4);
 return {schema:"P196_PHASE_NATIVE8_REPAIR_STATIC_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,passed:C.length-F.length,findings:F,checks:C};
}
