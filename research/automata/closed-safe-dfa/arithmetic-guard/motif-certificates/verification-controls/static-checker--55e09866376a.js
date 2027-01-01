function checkPositiveReturn(b,H){
const rows=[],ck=(id,pass)=>rows.push({id,pass:!!pass}),eq=H.equal,pin=H.textPin;
const {source,driver,declarations:D,types:T,closure:C,contracts:K,standard:S,reuse:R,inverse:I,qualification:Q,parentPeer:P,actual116:A,current1017:X}=b;
ck("source.identity",eq(pin(source),D.source));ck("driver.identity",eq(pin(driver),T.driver));
ck("source.whole",D.whole_source_utf8===source);ck("driver.whole",T.whole_driver_utf8===driver);
ck("declarations7",D.declarations.length===7);ck("public3",D.declarations.filter(d=>!d.private).length===3);ck("private4",D.declarations.filter(d=>d.private).length===4);
for(const d of D.declarations){
ck(d.name+".extent",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
ck(d.name+".header",d.full_declaration.startsWith(d.full_header));
ck(d.name+".header_hash",eq(pin(d.full_header),d.header_identity));
ck(d.name+".body_hash",eq(pin(d.full_declaration),d.declaration_identity));
ck(d.name+".source",eq(d.source,D.source));}
ck("types3",T.types.length===3);
for(const t of T.types){const d=D.declarations.find(d=>d.name===t.name);
ck(t.name+".source_type",d&&!d.private&&t.full_header===d.full_header&&t.full_declaration===d.full_declaration);
ck(t.name+".example_extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
ck(t.name+".quantified_example",t.full_imported_example==="example : "+t.full_type+" :=\n  @"+t.qualified_name);
ck(t.name+".example_hash",eq(pin(t.full_imported_example),t.example_identity));}
const audits=x=>[...x.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
ck("source.audits",eq(audits(source),T.ordered_audits));ck("driver.audits",eq(audits(driver),T.ordered_audits));ck("audits3",T.ordered_audits.length===3);
for(const [n,r] of [["source",source],["driver",driver]]){ck(n+".implicit",r.includes("set_option autoImplicit false"));ck(n+".forbidden",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(r)));}
const names=new Set(C.nodes.map(n=>n.module));
ck("closure20",names.size===20&&C.nodes.length===20);ck("qualified18",C.nodes.filter(n=>n.status==="QUALIFIED_CURRENT116_EXACT_SOURCE_AND_OBJECT").length===18);
ck("pending1",C.nodes.filter(n=>n.status==="SOURCE_AND_TYPE_PEER_CLOSED_NATIVE_PENDING").length===1);
ck("own1",C.nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_NATIVE_UNINVOKED").length===1);ck("order",eq(C.nodes.map(n=>n.module),C.topological_order));
for(const n of C.nodes){ck(n.module+".hash",eq(pin(n.full_source_utf8),n.source));const im=[...n.full_source_utf8.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));ck(n.module+".imports",eq(im,n.imports));
if(n.status==="QUALIFIED_CURRENT116_EXACT_SOURCE_AND_OBJECT"){const ix=n.qualification.path[1],ar=A.providers[ix];ck(n.module+".actual_source",eq(ar.source,n.source));ck(n.module+".actual_object",eq(ar.object,n.object));}else ck(n.module+".no_object",n.object===null);
for(const i of n.imports.filter(x=>x.startsWith("P196.")))ck(n.module+"->"+i,names.has(i)&&C.topological_order.indexOf(i)<C.topological_order.indexOf(n.module));}
const pn=C.nodes.find(n=>n.module==="P196.OriginalMotifPrefixCycle");ck("parent.source",eq(P.subject.source,pn.source));ck("parent.API",eq(P.subject.API,pn.qualification.API));ck("parent.closed",P.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
ck("current1017",X.excluded_source_ids.length===1017);ck("own.unconsumed",!X.excluded_source_ids.includes(D.source.git_blob));ck("parent.unconsumed",!X.excluded_source_ids.includes(pn.source.git_blob));
for(const [kind,packet] of [["project",K],["standard",S]]){const whole=packet.whole_suppliers||packet.whole_sources;
for(const w of whole)ck(kind+"."+w.module+".whole_hash",eq(pin(w.full_source_utf8),w.source));
for(const c of packet.contracts){const w=whole.find(w=>w.source.git_blob===c.source.git_blob);ck(kind+"."+c.qualified_name+".supplier",!!w);ck(kind+"."+c.qualified_name+".extent",w&&w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck(kind+"."+c.qualified_name+".header",c.full_declaration.startsWith(c.full_header)&&/\b(?:theorem|def|structure|abbrev)\b/.test(c.full_header));ck(kind+"."+c.qualified_name+".header_hash",eq(pin(c.full_header),c.header_identity));ck(kind+"."+c.qualified_name+".body_hash",eq(pin(c.full_declaration),c.declaration_identity));}}
const d=R.donors[0],f=C.nodes.find(n=>n.module===d.module);ck("donor373",d.complete_literal_span.length===373);ck("donor.old",f.full_source_utf8.slice(d.donor_source_start_utf16,d.donor_source_end_utf16)===d.complete_literal_span);ck("donor.new",source.slice(d.new_source_start_utf16,d.new_source_end_utf16)===d.complete_literal_span);ck("donor.hash",eq(pin(d.complete_literal_span),d.span_identity));
ck("inverse.source",I.complete_forward.source_utf8===source);ck("inverse.driver",I.complete_forward.driver_utf8===driver);ck("inverse.before",I.before.source===null&&I.before.driver===null);ck("inverse.reverse",I.complete_inverse.operation==="remove_only_added_source_and_driver"&&I.all_prior_modules_unchanged===true);
ck("qualification.source",eq(Q.subject.source,D.source));ck("qualification.driver",eq(Q.subject.driver,T.driver));ck("qualification.authority",eq(Q.current_authority,C.current_authority));ck("no_native",Object.values(Q.execution).every(v=>v===0));
return {schema:"P196_ORIGINAL_MOTIF_POSITIVE_RETURN_STATIC_CHECKS_V1",status:rows.every(r=>r.pass)?"PASS":"FAIL",comparisons:rows.length,failures:rows.filter(r=>!r.pass),checks:rows,scope:"Pure immutable-byte/type/closure/reuse checks. No Lean invocation, original endpoint request or proof evaluation. Native6 qualification is the explicit saved Root adoption."};
}
