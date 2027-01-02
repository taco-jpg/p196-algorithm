function checkScalarSingleStockDigits(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal,pin=H.textPin,bytes=s=>H.utf8(s).length,norm=s=>s.replace(/\s+/g," ").trim();
 ck("input.schema",I.schema==="P196_SCALAR_SINGLE_STOCK_DIGITS_STATIC_INPUT_V1");
 ck("source.identity",eq(pin(I.source.raw),I.source.pin)&&eq(I.subject.source,I.source.pin));
 ck("driver.identity",eq(pin(I.driver.raw),I.driver.pin)&&eq(I.subject.driver,I.driver.pin));
 for(const[k,d]of Object.entries(I.docs))ck("document.identity."+k,eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
 const own=H.contractDeclarations(I.source.raw),expected=I.docs.DECLARATIONS.declarations;
 ck("thirteen_declarations",own.length===13&&expected.length===13);
 for(let i=0;i<own.length;i++){const a=own[i],b=expected[i];ck("declaration.body."+a.name,a.full_declaration===b.full_declaration);ck("declaration.header."+a.name,a.full_header===b.full_header);ck("declaration.visibility."+a.name,a.private===b.private&&b.visibility===(a.private?"private":"public"));ck("declaration.current_owner."+a.name,eq(b.source,I.source.pin)&&b.module===I.subject.module);ck("declaration.utf16."+a.name,a.source_start_utf16===b.source_start_utf16&&a.source_end_utf16===b.source_end_utf16);ck("declaration.byte."+a.name,bytes(I.source.raw.slice(0,a.source_start_utf16))===b.source_start_byte&&bytes(I.source.raw.slice(0,a.source_end_utf16))===b.source_end_byte);ck("declaration.identities."+a.name,eq(pin(a.full_header),b.header_identity)&&eq(pin(a.full_declaration),b.declaration_identity));}
 const pubs=own.filter(x=>!x.private),types=I.docs.TYPES.types,audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("exact_one_type",pubs.length===1&&types.length===1);
 const t=types[0],a=pubs[0],e=t.complete_imported_example,split=e.lastIndexOf(":="),eh=e.slice(0,split).trimEnd();
 ck("type.name",t.qualified_name===I.subject.namespace+"."+a.name);
 ck("type.whole_quantifiers",norm(t.complete_source_type)===norm(H.typeFromHeader(a.full_header))&&norm(t.complete_imported_type)===norm(t.complete_source_type));
 ck("type.imported_binder_normalization",norm(H.typeFromHeader("theorem imported"+eh.slice("example".length)))===norm(t.complete_source_type));
 ck("type.exact_example",I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===e);
 ck("type.exact_application",norm(t.direct_rhs)===t.qualified_name+" f A r q k hcase hleft hm hReady"&&norm(e.slice(split+2))===norm(t.direct_rhs));
 ck("type.identity",eq(pin(t.complete_imported_type),t.type_identity)&&eq(pin(e),t.example_identity));
 ck("type.current_provenance",eq(t.source,I.source.pin)&&t.source_start_utf16===a.source_start_utf16&&t.source_end_utf16===a.source_end_utf16&&t.source_start_byte===bytes(I.source.raw.slice(0,a.source_start_utf16))&&t.source_end_byte===bytes(I.source.raw.slice(0,a.source_end_utf16)));
 ck("all_ordered_audits",eq(audits(I.source.raw),audits(I.driver.raw))&&eq(audits(I.source.raw),types.map(t=>t.qualified_name))&&eq(audits(I.source.raw),I.docs.TYPES.ordered_axiom_audits));
 ck("full_driver_document",I.docs.TYPES.full_driver_utf8===I.driver.raw);
 for(const[k,w]of Object.entries(I.authority_records))ck("whole_authority."+k,eq(pin(w.raw),w.pin)&&eq(w.pin,I.authority[k]));
 const providers=JSON.parse(I.authority_records.providers.raw).providers,rat=JSON.parse(I.authority_records.ratification.raw),cl=I.docs.CLOSURE,qual=I.docs.QUALIFICATION;
 ck("actual211.authority",providers.length===211&&rat.providers===211&&rat.current_source_exclusions===1158&&eq(rat.actual_authority,{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption}));
 ck("closure.counts",eq(cl.counts,{qualified_parents:41,pending_parents:1,own:1,total:43})&&cl.nodes.length===43);
 ck("closure.root",cl.root===I.subject.module&&cl.topological_order.at(-1)===I.subject.module);
 const byModule=new Map(cl.nodes.map(n=>[n.module,n])),positions=new Map(cl.topological_order.map((m,i)=>[m,i]));
 ck("closure.unique_modules",byModule.size===43&&positions.size===43);
 const imports=s=>[...H.maskLean(s).matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 for(const n of cl.nodes){ck("closure.whole_source."+n.module,eq(pin(n.full_source_utf8),n.source));ck("closure.imports."+n.module,eq(imports(n.full_source_utf8),n.imports));for(const imp of n.imports.filter(x=>x.startsWith("P196."))){ck("closure.edge."+n.module+"."+imp,byModule.has(imp)&&cl.edges.some(e=>e.from===n.module&&e.to===imp));ck("closure.order."+n.module+"."+imp,positions.get(imp)<positions.get(n.module));}
  if(n.status==="QUALIFIED_ACTUAL211"){const j=providers.findIndex(p=>p.module===n.module),r=providers[j],q=n.qualification;ck("qualified.source_object."+n.module,j>=0&&eq(r.source,n.source)&&eq(r.object,n.object));ck("qualified.current_row."+n.module,q.provider_index===j&&q.path==="providers["+j+"]"&&eq(q.authority,I.authority.providers));const row=qual.qualified_imports.find(x=>x.module===n.module);ck("qualified.complete_scope."+n.module,!!row&&eq(row.complete_provider_record,r)&&eq(row.qualification,q));}
  else{ck("pending.no_object."+n.module,n.object===null&&n.qualification.object===null);ck("pending.not_qualified."+n.module,!providers.some(p=>p.module===n.module&&eq(p.source,n.source)));}
 }
 ck("exact_qualified_pending_own",cl.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL211").length===41&&cl.nodes.filter(n=>n.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE").length===1&&cl.nodes.filter(n=>n.status==="SOURCE_ONLY_UNCOMPILED").length===1);
 for(const p of I.parents){ck("parent.API_whole."+p.module,eq(pin(p.API.raw),p.API.pin));ck("parent.peer_whole."+p.module,eq(pin(p.peer.raw),p.peer.pin));const a=JSON.parse(p.API.raw),r=JSON.parse(p.peer.raw),n=byModule.get(p.module);ck("parent.exact_source."+p.module,eq(a.subject.source,n.source)&&eq(r.subject.source,n.source));ck("parent.exact_driver."+p.module,eq(r.subject.driver,a.subject.driver));ck("parent.exact_API."+p.module,eq(r.subject.API,p.API.pin)&&eq(n.qualification.API,p.API.pin));ck("parent.closed_source_only."+p.module,r.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&r.findings.length===0&&eq(n.qualification.peer,p.peer.pin));}
 const owners=new Map(I.docs.CONTRACTS.whole_sources.map(w=>[w.module,w]));
 for(const w of owners.values())ck("project.whole_owner."+w.module,eq(pin(w.full_source_utf8),w.source));
 for(const r of I.docs.CONTRACTS.contracts){const w=owners.get(r.module),s=w.full_source_utf8;ck("project.complete_body."+r.qualified_name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("project.complete_header."+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity));ck("project.body_identity."+r.qualified_name,eq(pin(r.full_declaration),r.declaration_identity));ck("project.source_identity."+r.qualified_name,eq(r.source,w.source));ck("project.byte_extents."+r.qualified_name,r.source_start_byte===bytes(s.slice(0,r.source_start_utf16))&&r.source_end_byte===bytes(s.slice(0,r.source_end_utf16)));const n=byModule.get(r.module);ck("project.current_qualification."+r.qualified_name,!!n&&eq(r.qualification,n.qualification));}
 ck("project.counts",I.docs.CONTRACTS.contracts.length===29&&owners.size===7);
 const sdkOwners=new Map(I.docs.SDK.whole_sources.map(w=>[w.module,w]));
 for(const w of sdkOwners.values())ck("SDK.whole_official_owner."+w.module,eq(pin(w.full_source_utf8),w.source)&&w.official_url.includes("leanprover/lean4/")&&w.official_url.includes("v4.19.0/"));
 for(const r of I.docs.SDK.contracts){const w=sdkOwners.get(r.module),s=w.full_source_utf8;ck("SDK.complete_declaration."+r.qualified_name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("SDK.complete_header."+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity));ck("SDK.body_identity."+r.qualified_name,eq(pin(r.full_declaration),r.declaration_identity));ck("SDK.current_source."+r.qualified_name,eq(r.source,w.source));ck("SDK.byte_extents."+r.qualified_name,r.source_start_byte===bytes(s.slice(0,r.source_start_utf16))&&r.source_end_byte===bytes(s.slice(0,r.source_end_utf16)));}
 for(const b of I.docs.SDK.generated_declaration_bindings){const r=I.docs.SDK.contracts[b.contract_index];ck("SDK.generated_owner."+b.name,!!r&&r.qualified_name===b.owner&&eq(r.source,b.source)&&r.full_header===b.owner_header);}
 ck("SDK.counts",I.docs.SDK.contracts.length===60&&sdkOwners.size===12&&I.docs.SDK.generated_declaration_bindings.length===14);
 ck("SDK.exact_added_reverse_nil",I.docs.SDK.contracts.at(-1).qualified_name==="List.reverse_nil"&&I.docs.SDK.contracts.at(-1).full_declaration==="@[simp] theorem reverse_nil : reverse ([] : List α) = [] := rfl");
 const donors=I.docs.REUSE.entries;ck("nine_literal_donors",donors.length===9);
 for(const r of donors){const cur=own.find(x=>x.name===r.name),w=owners.get(r.donor_module);ck("literal_adapter."+r.name,r.donor_full_declaration===cur.full_declaration&&r.target_full_declaration===cur.full_declaration);ck("literal_adapter_header."+r.name,r.donor_full_header===cur.full_header&&r.target_full_header===cur.full_header);ck("donor_exact_extent."+r.name,w.full_source_utf8.slice(r.donor_source_start_utf16,r.donor_source_end_utf16)===r.donor_full_declaration);}
 ck("addition.whole_source_driver",I.docs.ADDITION.after.source.raw===I.source.raw&&I.docs.ADDITION.after.driver.raw===I.driver.raw&&eq(I.docs.ADDITION.after.source.pin,I.source.pin)&&eq(I.docs.ADDITION.after.driver.pin,I.driver.pin));
 ck("working_packet_whole",eq(pin(I.working_packet.raw),I.working_packet.pin));
 const work=JSON.parse(I.working_packet.raw);ck("working_packet_source_driver",work.full_source_utf8===I.source.raw&&work.full_driver_utf8===I.driver.raw);
 ck("body_review_scope",I.docs.BODY_REVIEW.findings.length===0&&I.docs.BODY_REVIEW.comparisons===26&&I.docs.BODY_REVIEW.mathematical_topics.length===8&&eq(I.docs.BODY_REVIEW.subject.source,I.source.pin));
 ck("native_pending",I.docs.WORK.status==="SOURCE_ONLY_UNCOMPILED"&&I.docs.WORK.execution.native===0&&I.docs.WORK.execution.source===0&&I.docs.WORK.execution.driver===0);
 ck("no_unproved_or_external_proof",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(I.source.raw)));
 ck("coefficient_width_scope",a.full_header.includes("width ((scalarCore f).word k)")&&!a.full_header.includes("decimalLength")&&!a.full_header.includes("orbit196"));
 return{schema:"P196_SCALAR_SINGLE_STOCK_DIGITS_STATIC_CHECKS_V1",subject:I.subject,comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{Lean:0,native:0,finite_grid:0,original_endpoint:0}};
}

function checkScalarSingleStockDigitsPreventive(I,O,H){
 const B=checkScalarSingleStockDigits(I,H),checks=[...B.checks],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal,pin=H.textPin;
 const R=I.repair,inv=JSON.parse(R.source_inverse.raw);
 ck("repair.kind",R.kind==="PRE_ENTRY_ONE_REGION_TACTIC_SEQUENCING");
 ck("history.full_inputs",eq(pin(JSON.stringify(O,null,2)+"\n"),R.initial.inputs));
 ck("history.source",eq(pin(O.source.raw),R.initial.source));
 ck("history.driver",eq(pin(O.driver.raw),R.initial.driver));
 ck("inverse.whole_identity",eq(pin(R.source_inverse.raw),R.source_inverse.pin));
 ck("inverse.before",inv.before.raw===O.source.raw&&eq(inv.before.pin,O.source.pin));
 ck("inverse.after",inv.after.raw===I.source.raw&&eq(inv.after.pin,I.source.pin));
 ck("inverse.one_region",inv.regions.length===1);
 const x=inv.regions[0];
 ck("inverse.exact_before",x.before==="    rw [hsR, he, getD_append_shift]\n    rfl");
 ck("inverse.exact_after",x.after==="    rw [hsR, he, getD_append_shift] <;> rfl");
 ck("inverse.forward",O.source.raw.slice(0,x.before_start_utf16)+x.after+O.source.raw.slice(x.before_end_utf16)===I.source.raw);
 ck("inverse.reverse",I.source.raw.slice(0,x.after_start_utf16)+x.before+I.source.raw.slice(x.after_end_utf16)===O.source.raw);
 ck("inverse.old_slice",O.source.raw.slice(x.before_start_utf16,x.before_end_utf16)===x.before);
 ck("inverse.new_slice",I.source.raw.slice(x.after_start_utf16,x.after_end_utf16)===x.after);
 ck("driver.literal",I.driver.raw===O.driver.raw&&eq(I.driver.pin,O.driver.pin));
 const old=H.contractDeclarations(O.source.raw),now=H.contractDeclarations(I.source.raw);
 ck("declarations.counts",old.length===13&&now.length===13);
 for(let i=0;i<now.length;i++){
   ck("header.literal."+now[i].name,now[i].full_header===old[i].full_header);
   if(now[i].name!=="aliased_band_boundary")ck("other_declaration.literal."+now[i].name,now[i].full_declaration===old[i].full_declaration);
 }
 ck("one_changed_declaration",now.filter((d,i)=>d.full_declaration!==old[i].full_declaration).length===1);
 for(const k of ["complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","driver_start_utf16","driver_end_utf16","axiom_audit","direct_rhs"])ck("public_type.literal."+k,eq(I.docs.TYPES.types[0][k],O.docs.TYPES.types[0][k]));
 ck("ordered_audits.literal",eq(I.docs.TYPES.ordered_axiom_audits,O.docs.TYPES.ordered_axiom_audits));
 ck("project_contract_rows.literal",eq(I.docs.CONTRACTS.contracts,O.docs.CONTRACTS.contracts));
 ck("project_whole_sources.literal",eq(I.docs.CONTRACTS.whole_sources,O.docs.CONTRACTS.whole_sources));
 for(const k of ["contracts","whole_sources","generated_declaration_bindings","default_import_route","inherited_Omega_SDK"])ck("SDK.literal."+k,eq(I.docs.SDK[k],O.docs.SDK[k]));
 ck("qualified_rows.literal",eq(I.docs.QUALIFICATION.qualified_imports,O.docs.QUALIFICATION.qualified_imports));
 ck("pending_rows.literal",eq(I.docs.QUALIFICATION.pending_imports,O.docs.QUALIFICATION.pending_imports));
 ck("all_import_owners.literal",eq(I.docs.CLOSURE.nodes.slice(0,-1),O.docs.CLOSURE.nodes.slice(0,-1)));
 for(const k of ["edges","standard_edges","topological_order","reviewed_pending_parents"])ck("closure.literal."+k,eq(I.docs.CLOSURE[k],O.docs.CLOSURE[k]));
 ck("authority.literal",eq(I.authority,O.authority)&&eq(I.authority_records,O.authority_records));
 ck("literal_donors",eq(I.docs.REUSE.entries,O.docs.REUSE.entries));
 ck("finding.identity",eq(pin(R.finding.raw),R.finding.pin));
 ck("resolution.identity",eq(pin(R.resolution.raw),R.resolution.pin));
 const resolution=JSON.parse(R.resolution.raw);
 ck("resolution.closed",resolution.status==="BOUNDED_FINDING_CLOSED_SOURCE_ONLY"&&resolution.comparisons===28&&resolution.findings.length===0);
 ck("resolution.current_source",eq(resolution.source,I.source.pin));
 ck("resolution.no_native",resolution.source_compiler_invocations===0&&resolution.native_invocations===0);
 ck("metadata.ten_whole_inverses",R.metadata_inverse_index.inverses.length===10);
 for(const row of R.metadata_inverse_index.inverses){
   const beforeRaw=JSON.stringify(O.docs[row.component],null,2)+"\n",afterRaw=JSON.stringify(I.docs[row.component],null,2)+"\n";
   ck("metadata.before."+row.component,eq(pin(beforeRaw),row.before));
   ck("metadata.after."+row.component,eq(pin(afterRaw),row.after));
   const expected={schema:"P196_WHOLE_METADATA_SUCCESSOR_INVERSE_V1",component:row.component,subject:I.subject,change:"PRE_ENTRY_ONE_REGION_SEQUENCING_SOURCE_REBIND",before:{pin:pin(beforeRaw),raw:beforeRaw},after:{pin:pin(afterRaw),raw:afterRaw},source_inverse:R.source_inverse.pin,native_execution:false};
   ck("metadata.whole_inverse."+row.component,eq(pin(JSON.stringify(expected,null,2)+"\n"),row.inverse));
 }
 return{schema:"P196_SCALAR_SINGLE_STOCK_DIGITS_PREVENTIVE_CHECKS_V1",subject:I.subject,comparisons:checks.length,retained_full_checks:B.comparisons,checks,findings:checks.filter(x=>!x.ok),execution:{Lean:0,native:0,finite_grid:0,original_endpoint:0}};
}
