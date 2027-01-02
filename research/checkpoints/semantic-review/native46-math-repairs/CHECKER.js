
function checkNative46MathRepair(I,H){
 const checks=[], findings=[];
 function ok(name,value){const pass=!!value;checks.push({name,pass});if(!pass)findings.push(name);}
 function eq(name,a,b){ok(name,H.equal(a,b));}
 function whole(name,w){ok(name+".wrapper",!!w&&typeof w.raw==="string"&&!!w.pin);if(w&&typeof w.raw==="string")eq(name+".identity",H.textPin(w.raw),w.pin);}
 function header(d){const i=d.full_declaration.indexOf(" := by");return /\btheorem\b/.test(d.full_header)&&i>=0?d.full_declaration.slice(0,i):d.full_header;}
 function imports(raw){return [...H.maskLean(raw).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);}
 function audits(raw){return [...H.maskLean(raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);}
 function resolve(xs){return xs.map(n=>n.includes(".")?n:I.module+"."+n);}
 function pinOf(x){return x&&x.document?x.document:x;}
 const defs={
 core:{module:"P196.OriginalMotifScalarCoreBoundary",old:"4124dabcf46427c04039a8e42ca4f3c0e142d28c",fresh:"4deed5d98bb46bf1ca1d8d55a8be83dd55b0d23e",driver:"c7ae7fa3b1ad12edf967637cacfb684d34011970",oldAPI:"200d56a00f3be209bcdbf5da8f4b13ac3d3563b4",stdout:"a3e7a3d6ce04ee0ac3918682688d3c42d37eea9b",index:3,all:6,changed:["scalar_core_edge_legal"],qualified:42,pending:3},
 infinite:{module:"P196.OriginalMotifInfiniteScalarCoreReturn",old:"58e980800865646ffdafc1316138e1abf24d6150",fresh:"4531d6bf518a16052b2a629e970804b2a8ea1adf",driver:"4bddbe298e1f8eb7ad7e6d199228b94094969c88",oldAPI:"8e0331c7389af03ff913e9ebc331b7b69be6bb0a",stdout:"057bc10f4a30830772ec5dccb644b7d2584a9849",index:7,all:5,changed:["infinite_scalar_core_tail","infinite_scalar_core_return"],qualified:41,pending:1}
 }, E=defs[I.name];
 ok("known_subject",!!E);if(!E)return{checks,findings,comparison_count:checks.length};
 eq("module",I.module,E.module);
 for(const k of ["source","driver","old_source","old_API","metadata_builder","helper","metadata_inverse_index"])whole(k,I[k]);
 for(const [k,w]of Object.entries(I.previous_components))whole("previous."+k,w);
 for(const [k,w]of Object.entries(I.current_components))whole("current."+k,w);
 for(const [k,w]of Object.entries(I.evidence))whole("evidence."+k,w);
 for(const [k,w]of Object.entries(I.authority_documents))whole("authority."+k,w);
 eq("source.pin",I.source.pin.git_blob,E.fresh);eq("old_source.pin",I.old_source.pin.git_blob,E.old);
 eq("driver.pin",I.driver.pin.git_blob,E.driver);eq("old_API.pin",I.old_API.pin.git_blob,E.oldAPI);
 eq("original_stdout.pin",I.evidence.stdout.pin.git_blob,E.stdout);
 const C=Object.fromEntries(Object.entries(I.current_components).map(([k,w])=>[k,JSON.parse(w.raw)]));
 const O=Object.fromEntries(Object.entries(I.previous_components).map(([k,w])=>[k,JSON.parse(w.raw)]));
 const oldAPI=JSON.parse(I.old_API.raw), S={module:I.module,source:I.source.pin,driver:I.driver.pin};
 for(const[k,c]of Object.entries(C))eq("subject."+k,c.subject,S);
 eq("decl.full_source",C.DECLS.full_source_utf8,I.source.raw);eq("types.full_driver",C.TYPES.full_driver_utf8,I.driver.raw);
 eq("work.full_source",C.WORK.full_source_utf8,I.source.raw);eq("work.full_driver",C.WORK.full_driver_utf8,I.driver.raw);
 ok("ordinary_proof_only",!/\b(sorry|admit|native_decide|axiom)\b/.test(H.maskLean(I.source.raw)));
 const oldDriver=oldAPI.complete_public_type_driver?.full_driver_utf8||oldAPI.subject?.full_driver_utf8;
 eq("driver.literal_to_original_API",I.driver.raw,oldDriver);
 const inv=JSON.parse(I.evidence.source_inverse.raw);
 eq("inverse.before",inv.before,I.old_source.pin);eq("inverse.after",inv.after,I.source.pin);
 eq("inverse.full_before",inv.full_before_utf8,I.old_source.raw);eq("inverse.full_after",inv.full_after_utf8,I.source.raw);
 eq("inverse.driver_before",inv.driver_before,I.driver.pin);eq("inverse.driver_after",inv.driver_after,I.driver.pin);
 eq("inverse.two_regions",inv.regions.length,2);
 let delta=0;const regions=inv.regions.map(r=>{const before=r.before_start_utf16??r.start_utf16,after=r.after_start_utf16??before+delta;delta+=r.after_utf8.length-r.before_utf8.length;return{before,after,a:r.before_utf8,b:r.after_utf8};});
 let forward=I.old_source.raw,reverse=I.source.raw;
 for(const [j,r]of regions.entries()){eq("inverse.before_slice."+j,I.old_source.raw.slice(r.before,r.before+r.a.length),r.a);eq("inverse.after_slice."+j,I.source.raw.slice(r.after,r.after+r.b.length),r.b);}
 for(const r of [...regions].sort((a,b)=>b.before-a.before))forward=forward.slice(0,r.before)+r.b+forward.slice(r.before+r.a.length);
 for(const r of [...regions].sort((a,b)=>b.after-a.after))reverse=reverse.slice(0,r.after)+r.a+reverse.slice(r.after+r.b.length);
 eq("inverse.forward",forward,I.source.raw);eq("inverse.reverse",reverse,I.old_source.raw);
 if(I.name==="core"){
   eq("repair.deletions",regions.map(r=>r.b),["",""]);
   eq("repair.original_lines",regions.map(r=>r.a),["    dsimp only at aa bb\n","  dsimp only at aa bb\n"]);
   ok("repair.retained_157",I.source.raw.includes("dsimp only at ha hb"));
 }else{
   ok("repair.association",regions[0].b.includes("simp only [Nat.add_assoc] at hb"));
   ok("repair.explicit_congruence",regions[1].b.includes("(Nat.add_assoc T b j).symm")&&(regions[1].b.match(/congrArg/g)||[]).length===3);
   ok("repair.conditional_gain",regions[1].b.includes("if (e t).overflow = 0 then 0\n        else (f t).center.toList.length"));
 }
 const parsed=H.contractDeclarations(I.source.raw),oldParsed=H.contractDeclarations(I.old_source.raw);
 eq("declaration.count",parsed.length,E.all);eq("declaration.records",C.DECLS.declarations.length,E.all);
 eq("declaration.names",parsed.map(d=>d.name),oldParsed.map(d=>d.name));
 for(const d of C.DECLS.declarations){
   const p=parsed.find(x=>x.name===d.name),o=oldParsed.find(x=>x.name===d.name);
   ok("decl.exists."+d.name,!!p&&!!o);if(!p||!o)continue;
   eq("decl.source."+d.name,d.source,I.source.pin);eq("decl.header."+d.name,d.full_header,header(p));
   eq("decl.header_literal."+d.name,header(p),header(o));eq("decl.full."+d.name,d.full_declaration,p.full_declaration);
   eq("decl.extent16."+d.name,[d.source_start_utf16,d.source_end_utf16],[p.source_start_utf16,p.source_end_utf16]);
   eq("decl.extent8."+d.name,[d.source_start_byte,d.source_end_byte],[H.utf8(I.source.raw.slice(0,p.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,p.source_end_utf16)).length]);
   eq("decl.header_identity."+d.name,d.header_identity,H.textPin(d.full_header));eq("decl.body_identity."+d.name,d.declaration_identity,H.textPin(d.full_declaration));
   if(!E.changed.includes(d.name))eq("decl.unaffected_body."+d.name,d.full_declaration,o.full_declaration);
 }
 eq("public.count",C.TYPES.types.length,2);
 const names=C.TYPES.types.map(t=>t.qualified_name);
 eq("public.names",names,parsed.filter(d=>!d.private).map(d=>I.module+"."+d.name));
 eq("audit.source",resolve(audits(I.source.raw)),names);eq("audit.driver",resolve(audits(I.driver.raw)),names);
 for(let i=0;i<C.TYPES.types.length;i++){
   const t=C.TYPES.types[i],o=O.TYPES.types[i],d=C.DECLS.declarations.find(d=>d.name===t.name);
   eq("type.source."+i,t.source,I.source.pin);
   for(const k of ["name","qualified_name","complete_source_header","complete_source_type","complete_imported_type","complete_imported_header","complete_imported_example","driver_start_utf16","driver_end_utf16","driver_start_byte","driver_end_byte","type_identity","example_identity"])eq("type.literal."+i+"."+k,t[k],o[k]);
   eq("type.full_header."+i,t.complete_source_header,d.full_header);eq("type.forall."+i,t.complete_source_type,H.typeFromHeader(d.full_header));
   eq("type.imported_equivalence."+i,t.complete_source_type,t.complete_imported_type);
   eq("type.driver_slice."+i,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
   eq("type.start."+i,t.source_start_utf16,d.source_start_utf16);
   const end="source_declaration_end_utf16" in t?d.source_start_utf16+d.full_header.length:d.source_end_utf16;
   eq("type.end."+i,t.source_end_utf16,end);
   eq("type.bytes."+i,[t.source_start_byte,t.source_end_byte],[H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,end)).length]);
   if("source_declaration_end_utf16"in t)eq("type.declaration_end."+i,[t.source_declaration_end_utf16,t.source_declaration_end_byte],[d.source_end_utf16,d.source_end_byte]);
 }
 const receipt=JSON.parse(I.evidence.receipt.raw),qr=JSON.parse(I.evidence.qualified_receipt.raw),consumed=JSON.parse(I.evidence.consumed.raw),inventory=JSON.parse(I.evidence.inventory.raw);
 eq("measured.status",receipt.status,"REJECTED");eq("measured.source",receipt.source,I.old_source.pin);eq("measured.module",receipt.module,I.module);
 eq("measured.exit",receipt.exit_code,1);eq("measured.invocations",receipt.original_invocations,1);eq("measured.no_object",receipt.adoptable_object,false);
 eq("measured.stdout",{bytes:receipt.stdout.bytes,sha256:receipt.stdout.sha256},{bytes:I.evidence.stdout.pin.bytes,sha256:I.evidence.stdout.pin.sha256});
 eq("measured.qualified_original",qr.original,receipt);eq("measured.qualified_status",qr.status,"REJECTED");eq("measured.unusable",qr.usable_fresh_object,false);
 eq("measured.consumed_source",consumed.target.source,I.old_source.pin);eq("measured.consumed_API",consumed.target.api,I.old_API.pin);eq("measured.consumed_driver",consumed.target.public_type_audit.source,I.driver.pin);
 for(const[k,file]of [["stdout","STDOUT.txt"],["receipt","RECEIPT.json"],["qualified_receipt","QUALIFIED_RECEIPT.json"],["consumed","SOURCE_CONSUMED.json"]]){
   const row=inventory.files.find(r=>r.path.endsWith("source_"+E.index+"/"+file));ok("inventory.member."+k,!!row);if(row)eq("inventory.identity."+k,row.pin,I.evidence[k].pin);
 }
 eq("binding.run",C.BINDING.run_id,inventory.run_id);eq("binding.head",C.BINDING.head,inventory.head);
 eq("history.original_status",C.HISTORY.original_status,"REJECTED_NATIVE46");eq("work.fresh_status",C.WORK.status,"SOURCE_ONLY_UNCOMPILED");
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations"])eq("work.zero."+k,C.WORK[k],0);
 const prior=JSON.parse(I.evidence.prior_peer.raw),body=JSON.parse(I.evidence.body_peer.raw);
 eq("prior.peer.subject_source",prior.subject.source,I.old_source.pin);eq("prior.peer.subject_driver",prior.subject.driver,I.driver.pin);eq("prior.peer.subject_API",prior.subject.API,I.old_API.pin);eq("prior.peer.findings",prior.findings,[]);
 eq("body.peer.source",body.subject?.source||body.source,I.source.pin);
 eq("body.peer.driver",body.subject?.driver||body.driver||{git_blob:body.driver_git_blob},body.driver_git_blob?{git_blob:I.driver.pin.git_blob}:I.driver.pin);
 eq("body.peer.findings",body.findings,[]);
 const providers=JSON.parse(I.authority_documents.PROVIDERS.raw),current=JSON.parse(I.authority_documents.CURRENT.raw),rat=JSON.parse(I.authority_documents.RATIFICATION.raw);
 const AP=Object.fromEntries(Object.entries(I.authority_documents).map(([k,w])=>[k.toLowerCase(),w.pin]));
 eq("authority.exact_provider_pin",AP.providers.git_blob,"fc18489c7c51fd8e599f2c192a25274691fff890");
 eq("authority.providers_count",providers.providers.length,225);eq("authority.current_count",current.count,1177);
 for(const k of ["providers","current","adoption"])eq("authority.ratification."+k,rat[k],AP[k]);
 eq("closure.authority",C.CLOSURE.current_authority,AP);eq("qualification.authority",C.QUALIFICATION.current_authority,AP);
 const nodes=C.CLOSURE.nodes,nodeBy=Object.fromEntries(nodes.map(n=>[n.module,n]));
 eq("closure.unique_nodes",new Set(nodes.map(n=>n.module)).size,nodes.length);
 eq("closure.counts",[C.CLOSURE.counts.qualified,C.CLOSURE.counts.pending,C.CLOSURE.counts.own],[E.qualified,E.pending,1]);
 const expectedEdges=[],expectedStd=[];
 for(const n of nodes){
   eq("node.source_identity."+n.module,H.textPin(n.full_source_utf8),n.source);eq("node.imports."+n.module,imports(n.full_source_utf8),n.imports);
   for(const m of n.imports)if(m.startsWith("P196.")){ok("node.import_present."+n.module+"."+m,!!nodeBy[m]);expectedEdges.push(n.module+"->"+m);}else expectedStd.push(n.module+"->"+m);
   if(n.status==="QUALIFIED_ACTUAL225"){
     const row=providers.providers[n.qualification.provider_index];
     eq("node.provider."+n.module,n.provider_row,row);eq("node.provider_source."+n.module,row?.source,n.source);eq("node.provider_object."+n.module,row?.object,n.object);eq("node.provider_authority."+n.module,n.qualification.providers,AP.providers);
   }else if(n.module===I.module){eq("node.own_source",n.source,I.source.pin);eq("node.own_uncompiled",n.status,"SUBJECT_SOURCE_ONLY_UNCOMPILED");}
   else ok("node.pending_explicit."+n.module,C.CLOSURE.reviewed_pending_parents.some(p=>p.module===n.module&&H.equal(p.source,n.source)));
 }
 eq("closure.project_edges",C.CLOSURE.edges.map(e=>e.from+"->"+e.to).sort(),expectedEdges.sort());
 eq("closure.standard_edges",C.CLOSURE.standard_edges.map(e=>e.from+"->"+e.to).sort(),expectedStd.sort());
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const p of nodeBy[m]?.imports||[])if(p.startsWith("P196."))visit(p);}visit(I.module);
 eq("closure.reachable",Array.from(seen).sort(),nodes.map(n=>n.module).sort());
 eq("closure.topological_members",[...C.CLOSURE.topological_order].sort(),nodes.map(n=>n.module).sort());
 for(const e of C.CLOSURE.edges)ok("closure.topological."+e.from+"."+e.to,C.CLOSURE.topological_order.indexOf(e.to)<C.CLOSURE.topological_order.indexOf(e.from));
 eq("qualification.qualified_count",C.QUALIFICATION.qualified_suppliers.length,E.qualified);eq("qualification.pending",C.QUALIFICATION.pending_suppliers,C.CLOSURE.reviewed_pending_parents);
 for(const p of I.pending_parents){
   for(const k of ["API","peer","driver"])whole("parent."+p.module+"."+k,p[k]);
   const a=JSON.parse(p.API.raw),q=JSON.parse(p.peer.raw),row=C.CLOSURE.reviewed_pending_parents.find(r=>r.module===p.module),n=nodeBy[p.module];
   ok("parent.in_cone."+p.module,!!row);if(!row||!n)continue;
   eq("parent.current_tuple."+p.module,row,p.tuple);eq("parent.API_source."+p.module,a.subject.source,n.source);eq("parent.API_driver."+p.module,a.subject.driver,row.driver);
   eq("parent.API_text."+p.module,a.full_source_utf8||a.subject.full_source_utf8,n.full_source_utf8);
   eq("parent.driver_text."+p.module,a.complete_public_type_driver?.full_driver_utf8||a.subject.full_driver_utf8,p.driver.raw);
   eq("parent.peer_source."+p.module,q.subject.source,n.source);eq("parent.peer_driver."+p.module,q.subject.driver,row.driver);eq("parent.peer_API."+p.module,q.subject.API,p.API.pin);
   eq("parent.findings."+p.module,q.findings,[]);ok("parent.closed_pending."+p.module,/CLOSED/.test(q.status)&&/PENDING_NATIVE/.test(q.status));
   eq("parent.closure."+p.module,pinOf(a.dependency_closure),row.closure);eq("parent.not_admitted_in_snapshot."+p.module,row.native_qualification,false);
 }
 eq("contracts.count",C.CONTRACTS.contracts.length,O.CONTRACTS.contracts.length);
 const owners=Object.fromEntries(C.CONTRACTS.whole_sources.map(o=>[o.module,o]));
 for(const o of C.CONTRACTS.whole_sources)eq("contract.owner_identity."+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const r of C.CONTRACTS.contracts){
   const o=owners[r.module],old=O.CONTRACTS.contracts.find(x=>x.qualified_name===r.qualified_name&&x.index===r.index);
   ok("contract.owner."+r.index,!!o);if(!o)continue;
   eq("contract.source."+r.index,r.source,o.source);eq("contract.slice."+r.index,o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
   eq("contract.bytes."+r.index,[r.source_start_byte,r.source_end_byte],[H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length,H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length]);
   eq("contract.header_identity."+r.index,H.textPin(r.full_header),r.header_identity);eq("contract.body_identity."+r.index,H.textPin(r.full_declaration),r.declaration_identity);
   eq("contract.header_literal."+r.index,r.full_header,old?.full_header);
   if(old&&H.equal(old.source,r.source))eq("contract.unchanged_owner_body."+r.index,r.full_declaration,old.full_declaration);
   if(nodeBy[r.module])eq("contract.current_owner."+r.index,r.current_qualification,nodeBy[r.module].qualification);
 }
 for(const k of ["contracts","whole_sources","generated_declaration_bindings","default_import_route","omega"])eq("SDK.literal."+k,C.SDK[k],O.SDK[k]);
 const sdkOwners=Object.fromEntries(C.SDK.whole_sources.map(o=>[o.module,o]));
 for(const o of C.SDK.whole_sources)eq("SDK.owner_identity."+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const r of C.SDK.contracts){
   const o=sdkOwners[r.module];ok("SDK.owner."+r.index,!!o);if(!o)continue;
   eq("SDK.source."+r.index,r.source,o.source);eq("SDK.slice."+r.index,o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
   eq("SDK.bytes."+r.index,[r.source_start_byte,r.source_end_byte],[H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length,H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length]);
   eq("SDK.header_identity."+r.index,H.textPin(r.full_header),r.header_identity);eq("SDK.body_identity."+r.index,H.textPin(r.full_declaration),r.declaration_identity);
 }
 for(const r of C.REUSE.adapters||[]){const local=C.DECLS.declarations.find(d=>d.name===r.name);eq("reuse.local."+r.name,r.local,local);eq("reuse.literal."+r.name,local.full_declaration,r.full_declaration);}
 for(const r of C.REUSE.literal_private_donors||[]){const local=C.DECLS.declarations.find(d=>d.name===r.local_name);eq("reuse.local."+r.local_name,r.local,local);eq("reuse.literal."+r.local_name,local.full_declaration,r.donor_full_declaration);}
 const IX=JSON.parse(I.metadata_inverse_index.raw);
 eq("metadata_inverse.count",IX.entries.length,10);
 for(const r of IX.entries){
   const old=I.previous_components[r.component]||null,now=I.current_components[r.component];
   eq("metadata_inverse.before."+r.component,r.before,old?.pin||null);eq("metadata_inverse.after."+r.component,r.after,now.pin);
   const v={schema:"NATIVE46_MATH_REPAIR_COMPLETE_METADATA_INVERSE_V1",module:I.module,component:r.component,kind:old?"COMPLETE_BEFORE_AFTER":"ADDITIVE_DOCUMENT",before:old?.pin||null,after:now.pin,full_before_utf8:old?.raw||null,full_after_utf8:now.raw,original_source:I.old_source.pin,current_source:I.source.pin,unchanged_driver:I.driver.pin,source_inverse:I.evidence.source_inverse.pin};
   eq("metadata_inverse.whole_identity."+r.component,H.textPin(JSON.stringify(v,null,2)+"\n"),r.inverse);
 }
 return{schema:"NATIVE46_MATH_REPAIR_STATIC_CHECKS_V1",module:I.module,source:I.source.pin,driver:I.driver.pin,status:findings.length?"FINDINGS":"PASS",comparison_count:checks.length,findings,checks,scope:"Pure byte, complete-contract, dependency and measured-delta comparisons. No Lean/source/imported-driver/native invocation; no source qualification is inferred.",native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0};
}
