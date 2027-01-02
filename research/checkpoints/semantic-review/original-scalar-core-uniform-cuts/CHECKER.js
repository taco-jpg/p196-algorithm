function checkScalarCoreUniformCuts(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal,pin=H.textPin,bytes=s=>H.utf8(s).length,norm=s=>s.replace(/\s+/g," ").trim();
 ck("input.schema",I.schema==="P196_SCALAR_CORE_UNIFORM_CUTS_STATIC_INPUT_V1");
 ck("source.identity",eq(pin(I.source.raw),I.source.pin)&&eq(I.subject.source,I.source.pin));
 ck("driver.identity",eq(pin(I.driver.raw),I.driver.pin)&&eq(I.subject.driver,I.driver.pin));
 for(const[k,d]of Object.entries(I.docs))ck("document.identity."+k,eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
 const own=H.contractDeclarations(I.source.raw),expected=I.docs.DECLARATIONS.declarations;
 ck("seven_declarations",own.length===7&&expected.length===7);
 for(let i=0;i<own.length;i++){const a=own[i],b=expected[i];ck("declaration.body."+a.name,a.full_declaration===b.full_declaration);ck("declaration.header."+a.name,a.full_header===b.full_header);ck("declaration.visibility."+a.name,a.private===b.private&&b.visibility===(a.private?"private":"public"));ck("declaration.current_owner."+a.name,eq(b.source,I.source.pin)&&b.module===I.subject.module);ck("declaration.utf16."+a.name,a.source_start_utf16===b.source_start_utf16&&a.source_end_utf16===b.source_end_utf16);ck("declaration.byte."+a.name,bytes(I.source.raw.slice(0,a.source_start_utf16))===b.source_start_byte&&bytes(I.source.raw.slice(0,a.source_end_utf16))===b.source_end_byte);}
 const pubs=own.filter(x=>!x.private),types=I.docs.TYPES.types,audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("exact_two_types",pubs.length===2&&types.length===2);
 for(let i=0;i<types.length;i++){const t=types[i],a=pubs[i];ck("type.name."+i,t.qualified_name===I.subject.namespace+"."+a.name);ck("type.whole_quantifiers."+i,norm(t.complete_source_type)===norm(H.typeFromHeader(a.full_header))&&norm(t.complete_imported_type)===norm(t.complete_source_type));ck("type.exact_example."+i,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);ck("type.exact_rhs."+i,t.direct_rhs==="@"+t.qualified_name&&t.complete_imported_example.trim().endsWith(t.direct_rhs));ck("type.identity."+i,eq(pin(t.complete_imported_type),t.type_identity)&&eq(pin(t.complete_imported_example),t.example_identity));ck("type.current_provenance."+i,eq(t.source,I.source.pin)&&t.source_start_utf16===a.source_start_utf16&&t.source_end_utf16===a.source_end_utf16&&t.source_start_byte===bytes(I.source.raw.slice(0,a.source_start_utf16))&&t.source_end_byte===bytes(I.source.raw.slice(0,a.source_end_utf16)));}
 ck("all_ordered_audits",eq(audits(I.source.raw),audits(I.driver.raw))&&eq(audits(I.source.raw),types.map(t=>t.qualified_name))&&eq(audits(I.source.raw),I.docs.TYPES.ordered_axiom_audits));
 ck("full_driver_document",I.docs.TYPES.full_driver_utf8===I.driver.raw);
 for(const[k,w]of Object.entries(I.authority_records))ck("whole_authority."+k,eq(pin(w.raw),w.pin)&&eq(w.pin,I.authority[k]));
 const providers=JSON.parse(I.authority_records.providers.raw).providers,rat=JSON.parse(I.authority_records.ratification.raw),cl=I.docs.CLOSURE,qual=I.docs.QUALIFICATION;
 ck("actual208.authority",providers.length===208&&rat.providers===208&&rat.current_source_exclusions===1152&&eq(rat.actual_authority,{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption}));
 ck("closure.counts",eq(cl.counts,{qualified_parents:40,pending_parents:2,own:1,total:43})&&cl.nodes.length===43);
 ck("closure.root",cl.root===I.subject.module&&cl.topological_order.at(-1)===I.subject.module);
 const byModule=new Map(cl.nodes.map(n=>[n.module,n])),positions=new Map(cl.topological_order.map((m,i)=>[m,i]));
 ck("closure.unique_modules",byModule.size===43&&positions.size===43);
 const imports=s=>[...H.maskLean(s).matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 for(const n of cl.nodes){ck("closure.whole_source."+n.module,eq(pin(n.full_source_utf8),n.source));ck("closure.imports."+n.module,eq(imports(n.full_source_utf8),n.imports));for(const imp of n.imports.filter(x=>x.startsWith("P196."))){ck("closure.edge."+n.module+"."+imp,byModule.has(imp)&&cl.edges.some(e=>e.from===n.module&&e.to===imp));ck("closure.order."+n.module+"."+imp,positions.get(imp)<positions.get(n.module));}
  if(n.status==="QUALIFIED_ACTUAL208"){const j=providers.findIndex(p=>p.module===n.module),r=providers[j],q=n.qualification;ck("qualified.source_object."+n.module,j>=0&&eq(r.source,n.source)&&eq(r.object,n.object));ck("qualified.current_row."+n.module,q.provider_index===j&&q.path==="providers["+j+"]"&&eq(q.authority,I.authority.providers));const row=qual.qualified_imports.find(x=>x.module===n.module);ck("qualified.complete_scope."+n.module,!!row&&eq(row.complete_provider_record,r)&&eq(row.qualification,q));}
  else{ck("pending.no_object."+n.module,n.object===null&&n.qualification.object===null);ck("pending.not_qualified."+n.module,!providers.some(p=>p.module===n.module&&eq(p.source,n.source)));}
 }
 ck("exact_qualified_pending_own",cl.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL208").length===40&&cl.nodes.filter(n=>n.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE").length===2&&cl.nodes.filter(n=>n.status==="SOURCE_ONLY_UNCOMPILED").length===1);
 for(const p of I.parents){ck("parent.API_whole."+p.module,eq(pin(p.API.raw),p.API.pin));ck("parent.peer_whole."+p.module,eq(pin(p.peer.raw),p.peer.pin));const a=JSON.parse(p.API.raw),r=JSON.parse(p.peer.raw),n=byModule.get(p.module);ck("parent.exact_source."+p.module,eq(a.subject.source,n.source)&&eq(r.subject.source,n.source));ck("parent.exact_driver."+p.module,eq(r.subject.driver,a.subject.driver));ck("parent.exact_API."+p.module,eq(r.subject.API,p.API.pin)&&eq(n.qualification.API,p.API.pin));ck("parent.closed_source_only."+p.module,r.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&r.findings.length===0&&eq(n.qualification.peer,p.peer.pin));}
 const owners=new Map(I.docs.CONTRACTS.whole_sources.map(w=>[w.module,w]));
 for(const w of owners.values())ck("project.whole_owner."+w.module,eq(pin(w.full_source_utf8),w.source));
 for(const r of I.docs.CONTRACTS.contracts){const w=owners.get(r.module),s=w.full_source_utf8;ck("project.complete_body."+r.qualified_name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("project.complete_header."+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity));ck("project.body_identity."+r.qualified_name,eq(pin(r.full_declaration),r.declaration_identity));ck("project.source_identity."+r.qualified_name,eq(r.source,w.source));ck("project.byte_extents."+r.qualified_name,r.source_start_byte===bytes(s.slice(0,r.source_start_utf16))&&r.source_end_byte===bytes(s.slice(0,r.source_end_utf16)));const n=byModule.get(r.module);ck("project.qualified_or_explicit_local_donor."+r.qualified_name,n?eq(r.qualification,n.qualification):r.private&&r.qualification.status==="LITERAL_LOCAL_ADAPTER_DONOR_NATIVE_PENDING_NOT_IMPORTED");}
 ck("project.counts",I.docs.CONTRACTS.contracts.length===35&&owners.size===12);
 const sdkOwners=new Map(I.docs.SDK.whole_sources.map(w=>[w.module,w]));
 for(const w of sdkOwners.values())ck("SDK.whole_official_owner."+w.module,eq(pin(w.full_source_utf8),w.source)&&w.official_url.includes("leanprover/lean4/")&&w.official_url.includes("v4.19.0/"));
 for(const r of I.docs.SDK.contracts){const w=sdkOwners.get(r.module),s=w.full_source_utf8;ck("SDK.complete_declaration."+r.qualified_name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("SDK.complete_header."+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity));ck("SDK.body_identity."+r.qualified_name,eq(pin(r.full_declaration),r.declaration_identity));ck("SDK.current_source."+r.qualified_name,eq(r.source,w.source));ck("SDK.byte_extents."+r.qualified_name,r.source_start_byte===bytes(s.slice(0,r.source_start_utf16))&&r.source_end_byte===bytes(s.slice(0,r.source_end_utf16)));}
 for(const b of I.docs.SDK.generated_declaration_bindings){const r=I.docs.SDK.contracts[b.contract_index];ck("SDK.generated_owner."+b.name,!!r&&r.qualified_name===b.owner&&eq(r.source,b.source)&&r.full_header===b.owner_header);}
 ck("SDK.counts",I.docs.SDK.contracts.length===66&&sdkOwners.size===12&&I.docs.SDK.generated_declaration_bindings.length===17);
 ck("SDK.alias_target",I.docs.SDK.contracts.some(r=>r.qualified_name==="List.length_eq_zero"&&r.kind==="abbrev")&&I.docs.SDK.contracts.some(r=>r.qualified_name==="List.length_eq_zero_iff"));
 const donors=[...I.docs.REUSE.literal_private_adapters,...I.docs.REUSE.external_literal_private_adapters];ck("three_literal_donors",donors.length===3);
 for(const r of donors){const cur=own.find(x=>x.name===r.name);ck("literal_adapter."+r.name,r.old_declaration.full_declaration===cur.full_declaration&&r.new_declaration.full_declaration===cur.full_declaration);ck("donor_whole_source."+r.name,eq(pin(r.whole_source_utf8),r.source));ck("donor_exact_extent."+r.name,r.whole_source_utf8.slice(r.old_declaration.source_start_utf16,r.old_declaration.source_end_utf16)===r.old_declaration.full_declaration);}
 ck("addition.whole_source_driver",I.docs.ADDITION.after.full_source_utf8===I.source.raw&&I.docs.ADDITION.after.full_driver_utf8===I.driver.raw&&eq(I.docs.ADDITION.after.source,I.source.pin)&&eq(I.docs.ADDITION.after.driver,I.driver.pin));
 ck("working_packet_whole",eq(pin(I.working_packet.raw),I.working_packet.pin));
 const work=JSON.parse(I.working_packet.raw);ck("working_packet_source_driver",work.full_source_utf8===I.source.raw&&work.full_driver_utf8===I.driver.raw);
 ck("body_review_scope",I.docs.BODY_REVIEW.findings.length===0&&I.docs.BODY_REVIEW.comparisons===26&&I.docs.BODY_REVIEW.mathematical_topics.length===8&&eq(I.docs.BODY_REVIEW.subject.source,I.source.pin));
 ck("native_pending",I.docs.WORK.status==="SOURCE_ONLY_UNCOMPILED"&&I.docs.WORK.execution.Lean===0&&I.docs.WORK.execution.native===0);
 return{schema:"P196_SCALAR_CORE_UNIFORM_CUTS_STATIC_CHECKS_V1",subject:I.subject,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{Lean:0,native:0,finite_grid:0,original_endpoint:0}};
}

function checkScalarCoreUniformCuts41ParentRebind(I,O,H){
 const R=checkScalarCoreUniformCuts(I,H),C=R.checks,eq=(name,a,b)=>C.push({name,ok:H.equal(a,b)});
 eq("rebind.literal_source",I.source,O.source);eq("rebind.literal_driver",I.driver,O.driver);eq("rebind.literal_subject",I.subject,O.subject);
 for(const k of ["DECLARATIONS","TYPES","SDK","ADDITION","BODY_REVIEW"])eq("rebind.literal_document."+k,I.docs[k],O.docs[k]);
 eq("rebind.literal_authority",I.authority,O.authority);eq("rebind.whole_authority",I.authority_records,O.authority_records);
 eq("rebind.qualified40_complete_rows",I.docs.QUALIFICATION.qualified_imports,O.docs.QUALIFICATION.qualified_imports);
 eq("rebind.graph_edges",I.docs.CLOSURE.edges,O.docs.CLOSURE.edges);eq("rebind.graph_order",I.docs.CLOSURE.topological_order,O.docs.CLOSURE.topological_order);
 eq("rebind.standard_edges",I.docs.CLOSURE.standard_edges,O.docs.CLOSURE.standard_edges);
 for(const n of I.docs.CLOSURE.nodes.filter(n=>n.module!=="P196.OriginalMotifScalarCoreMiddlePacket"))eq("rebind.literal_other_node."+n.module,n,O.docs.CLOSURE.nodes.find(x=>x.module===n.module));
 const middle="P196.OriginalMotifScalarCoreMiddlePacket",p=I.parents.find(p=>p.module===middle),oldp=O.parents.find(p=>p.module===middle),A=JSON.parse(p.API.raw),Q=JSON.parse(p.peer.raw);
 eq("rebind.current_middle_source",A.subject.source.git_blob,"9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf");
 eq("rebind.current_middle_API",p.API.pin.git_blob,"db425df696ad3f4350eece742cfc8d72fd69ee5e");
 eq("rebind.current_middle_peer",p.peer.pin.git_blob,"4c2e29c42377a76158ee8fce6ce7279667d38da9");
 eq("rebind.measured_root_peer_counts",Q.comparisons,1778);
 eq("rebind.old_middle_source",JSON.parse(oldp.API.raw).subject.source.git_blob,"65f8ad946217be002577d7e350725cadecd9c212");
 for(const c of I.docs.CONTRACTS.contracts){const o=O.docs.CONTRACTS.contracts.find(x=>x.qualified_name===c.qualified_name);if(c.module===middle){eq("rebind.literal_used_header."+c.name,c.full_header,o.full_header);eq("rebind.literal_used_body."+c.name,c.full_declaration,o.full_declaration);}else eq("rebind.literal_other_contract."+c.qualified_name,c,o);}
 eq("rebind.literal_private_donors",I.docs.REUSE.literal_private_adapters,O.docs.REUSE.literal_private_adapters);
 eq("rebind.literal_external_donor",I.docs.REUSE.external_literal_private_adapters,O.docs.REUSE.external_literal_private_adapters);
 const nw=JSON.parse(I.working_packet.raw),ow=JSON.parse(O.working_packet.raw);
 eq("rebind.packet_literal_source",nw.full_source_utf8,ow.full_source_utf8);eq("rebind.packet_literal_driver",nw.full_driver_utf8,ow.full_driver_utf8);
 eq("rebind.packet_literal_public_statements",nw.public_statements,ow.public_statements);eq("rebind.packet_literal_mathematics",nw.mathematical_work,ow.mathematical_work);
 eq("rebind.packet_history",nw.history.initial_working_packet,O.working_packet.pin);
 eq("rebind.own_no_source_edit",nw.history.source_edits,[]);eq("rebind.own_no_driver_edit",nw.history.driver_edits,[]);
 return {...R,schema:"P196_SCALAR_CORE_UNIFORM_CUTS_PARENT_REBIND_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.ok),prior_primary_comparisons:R.comparisons,metadata_only:true};
}
