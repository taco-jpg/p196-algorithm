
const D=I.documents,R=[],ck=(label,ok)=>R.push({label,ok:!!ok});
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),norm=s=>s.replace(/\s+/g,"");
const imports=s=>[...H.maskLean(s).matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const own=D.DECLARATIONS.module,decls=D.DECLARATIONS.declarations,types=D.TYPES.types;
for(const[k,p]of Object.entries(I.manifest.documents))ck("whole document "+k,eq(H.textPin(I.raws[k]),p));
ck("whole original source",eq(H.textPin(I.source),I.manifest.source));
ck("whole original driver",eq(H.textPin(I.driver),I.manifest.driver));
ck("exact current providers",I.providers.providers.length===185);
ck("exact current entered registry",I.current.count===1114);
ck("ratified providers",eq(I.ratification.providers,I.manifest.authority.providers));
ck("ratified current",eq(I.ratification.current,I.manifest.authority.current));
ck("ratified adoption",eq(I.ratification.adoption,I.manifest.authority.adoption));
const parsed=H.contractDeclarations(I.source);
ck("all declarations",decls.length===7&&parsed.length===7);
for(let i=0;i<decls.length;i++){const d=decls[i],p=parsed[i];
 ck("name "+i,d.name===p.name);ck("visibility "+d.name,d.private===p.private);
 ck("whole declaration "+d.name,d.full_declaration===p.full_declaration);
 ck("complete header "+d.name,d.full_header===p.full_header);
 ck("declaration extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck("declaration hash "+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));
 ck("header hash "+d.name,eq(H.textPin(d.full_header),d.header_identity));
 ck("declaration start bytes "+d.name,H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);
 ck("declaration end bytes "+d.name,H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
}
ck("two complete public types",types.length===2&&decls.filter(d=>!d.private).length===2);
for(const t of types){const d=decls.find(d=>d.name===t.name);
 ck("public source type "+t.name,t.complete_source_type===d.full_header);
 ck("complete forall "+t.name,norm(t.complete_imported_type)===norm(H.typeFromHeader(d.full_header)));
 ck("example exact extent "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
 ck("example has complete type "+t.name,t.complete_imported_example.startsWith("example : "+t.complete_imported_type));
 ck("whole example identity "+t.name,eq(H.textPin(t.complete_imported_example),t.example_identity));
 ck("whole type identity "+t.name,eq(H.textPin(t.complete_imported_type),t.type_identity));
 ck("type source extent "+t.name,I.source.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);
}
const sa=[...I.source.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]),da=[...I.driver.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
ck("ordered source audits",eq(sa,D.TYPES.ordered_axiom_audits));ck("ordered driver audits",eq(da,sa));
ck("two complete theorem audits",sa.length===2&&eq(sa,types.map(t=>t.qualified_name)));
ck("driver exact single subject import",eq(imports(I.driver),[own]));
for(const key of ["CONTRACTS","SDK"]){const P=D[key];
 for(const o of P.whole_sources)ck(key+" whole defining owner "+o.module,eq(H.textPin(o.full_source_utf8),o.source));
 for(const c of P.contracts){const o=P.whole_sources.find(x=>x.module===c.module);
  ck(key+" owner identity "+c.qualified_name,!!o&&eq(o.source,c.source));
  ck(key+" complete declaration extent "+c.qualified_name,o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck(key+" full header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header)&&c.full_header.length>12);
  ck(key+" full header identity "+c.qualified_name,eq(H.textPin(c.full_header),c.header_identity));
  ck(key+" full declaration identity "+c.qualified_name,eq(H.textPin(c.full_declaration),c.declaration_identity));
  ck(key+" exact byte start "+c.qualified_name,H.textPin(o.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
  ck(key+" exact byte end "+c.qualified_name,H.textPin(o.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
  if(key==="SDK")ck("official4.19 defining source "+c.qualified_name,/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(c.official_url));
  else {const p=I.providers.providers.find(p=>p.module===c.module),pending=D.QUALIFICATION.pending_parent_rows.find(p=>p.module===c.module);
   ck("project qualified or exact pending "+c.qualified_name,!!p&&eq(p.source,c.source)||!!pending&&eq(pending.source,c.source));
   ck("project scope exact "+c.qualified_name,p?eq(c.current_qualification.authority,I.manifest.authority.providers):eq(c.current_qualification.source_peer,pending.source_peer));
  }
 }
}
ck("project contract count",D.CONTRACTS.contracts.length===21&&D.CONTRACTS.whole_sources.length===9);
ck("SDK contract count",D.SDK.contracts.length===16&&D.SDK.whole_sources.length===8);
const nodes=D.CLOSURE.nodes,order=D.CLOSURE.topological_order;
ck("39-module cone",nodes.length===39&&new Set(nodes.map(n=>n.module)).size===39);
ck("36 qualified plus2 pending",D.CLOSURE.counts.qualified_providers===36&&D.CLOSURE.counts.pending_parents===2&&D.CLOSURE.counts.own_pending===1);
for(const n of nodes){
 ck("closure full source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
 ck("closure exact imports "+n.module,eq(imports(n.full_source_utf8),n.imports));
 const p=I.providers.providers.find(p=>p.module===n.module),pp=D.QUALIFICATION.pending_parent_rows.find(p=>p.module===n.module);
 if(p){ck("qualified source "+n.module,eq(n.source,p.source));ck("qualified object "+n.module,eq(n.object,p.object));ck("qualified authority "+n.module,eq(n.qualification.authority,I.manifest.authority.providers));
  const m=/providers\[(\d+)\]/.exec(n.qualification.path??"");ck("exact qualified locator "+n.module,!!m&&eq(I.providers.providers[+m[1]].source,n.source)&&I.providers.providers[+m[1]].module===n.module);
 }else if(pp){ck("pending exact source "+n.module,eq(n.source,pp.source));ck("pending closed peer "+n.module,eq(n.qualification.source_peer,pp.source_peer));ck("pending object absent "+n.module,n.object===null);}
 else{ck("only own remaining "+n.module,n.module===own);ck("own exact source "+n.module,eq(n.source,I.manifest.source));ck("own object absent "+n.module,n.object===null);}
}
for(const e of D.CLOSURE.edges)ck("topological import "+e.from+" -> "+e.to,order.includes(e.from)&&order.includes(e.to)&&order.indexOf(e.to)<order.indexOf(e.from));
const expectedEdges=nodes.flatMap(n=>n.imports.filter(m=>nodes.some(z=>z.module===m)).map(m=>({from:n.module,to:m})));
const edgeKeys=es=>es.map(e=>e.from+" -> "+e.to).sort();
ck("all project edges retained",eq(edgeKeys(expectedEdges),edgeKeys(D.CLOSURE.edges)));
ck("own direct imports preserved",eq(imports(I.source),["P196.OriginalMotifScalarRightBirthSign","P196.OriginalMotifStrictRightResource","P196.OriginalMotifZeroDefectTransport"]));
ck("own absent current entries",!JSON.stringify(I.current).includes(I.manifest.source.git_blob));
ck("own absent adopted pool",!I.providers.providers.some(p=>p.module===own));
for(const [tag,prefix] of [["STRICT","P196.OriginalMotifStrictRightResource"],["LOCAL","P196.OriginalMotifScalarRightBirthSign"]]){
 const a=D[tag+"_API"],peer=D[tag+"_PEER"],pp=D.QUALIFICATION.pending_parent_rows.find(p=>p.module===prefix),node=nodes.find(n=>n.module===prefix);
 ck(tag+" full API source",eq(a.subject.source,pp.source));ck(tag+" full API driver",eq(a.subject.driver,pp.driver));
 ck(tag+" whole source bytes",a.subject.full_source_utf8===node.full_source_utf8);
 ck(tag+" independent peer source",eq(peer.subject.source,pp.source));ck(tag+" independent peer driver",eq(peer.subject.driver,pp.driver));
 ck(tag+" independent peer API",eq(peer.subject.API,pp.API));ck(tag+" exact closed status",peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
 ck(tag+" no peer findings",Array.isArray(peer.findings)&&peer.findings.length===0);
 ck(tag+" still uncompiled parent",pp.object===null&&pp.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
}
for(const o of D.REUSE.whole_sources)ck("reuse full donor "+o.module,eq(H.textPin(o.full_source_utf8),o.source));
for(const r of D.REUSE.records){const o=D.REUSE.whole_sources.find(o=>o.module===r.donor_module),x=r.donor_extent,y=r.current_extent;
 ck("reuse donor extent "+r.name,o.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_text);
 ck("reuse current extent "+r.name,I.source.slice(y.source_start_utf16,y.source_end_utf16)===y.full_text);
 ck("reuse literal text "+r.name,x.full_text===y.full_text);
 for(const [label,text,z]of [["donor",o.full_source_utf8,x],["current",I.source,y]]){ck("reuse "+label+" text hash "+r.name,eq(H.textPin(z.full_text),z.text_identity));ck("reuse "+label+" byte start "+r.name,H.textPin(text.slice(0,z.source_start_utf16)).bytes===z.source_start_byte);ck("reuse "+label+" byte end "+r.name,H.textPin(text.slice(0,z.source_end_utf16)).bytes===z.source_end_byte);}
 ck("no private import "+r.name,r.imported_private_name===false);
}
ck("six exact reuse records",D.REUSE.records.length===6);
ck("four whole private adapters",D.REUSE.counts.whole_private_declarations===4);
ck("two literal fragments",D.REUSE.counts.literal_fragments===2);
for(const o of D.REUSE.whole_sources)ck("donor outside import cone "+o.module,!nodes.some(n=>n.module===o.module));
const flat=D.REUSE.whole_sources[0],fp=I.providers.providers.find(p=>p.module===flat.module);
ck("FlatDebt donor source admitted",eq(flat.source,fp.source));
ck("FlatDebt donor object admitted",eq(flat.qualification.object,fp.object));
ck("FlatDebt donor authority current185",eq(flat.qualification.authority,I.manifest.authority.providers));
ck("fragment donor reviewed source",eq(D.RETURNED_PEER.subject.source,D.REUSE.whole_sources[1].source));
ck("fragment donor reviewed API",eq(D.RETURNED_PEER.subject.API,I.manifest.documents.RETURNED_API));
ck("whole source addition",D.ADDITION.after.source.full_text===I.source);
ck("whole driver addition",D.ADDITION.after.driver.full_text===I.driver);
ck("source packet source",D.SOURCE_PACKET.subject.full_source_utf8===I.source);
ck("source packet driver",D.SOURCE_PACKET.subject.full_driver_utf8===I.driver);
ck("source packet counts",D.SOURCE_PACKET.counts.public_types===2&&D.SOURCE_PACKET.counts.ordered_audits===2);
ck("both bounded division equations",I.source.split("Nat.div_eq_of_lt_le").length===3);
ck("no proof placeholder",!/\b(sorry|admit|native_decide|axiom)\b/.test(H.maskLean(I.source)));
return {schema:"P196.ScalarRightStockPositive.CompleteChecks.v1",comparisons:R.length,records:R,findings:R.filter(r=>!r.ok),execution:{native_invocations:0,original_endpoint_requests:0,ref_mutations:0}};