function buildCellPacket(I,H) {
 const S=I.source.raw,D=I.driver.raw,module=I.module,ns=module;
 const fullDs=H.contractDeclarations(S).map((d,index)=>{
  const k=/\b(theorem|def|abbrev|structure)\s/.exec(d.full_header)[1];
  return {...d,index,module,namespace:ns,qualified_name:ns+"."+d.name,kind:k,visibility:d.private?"PRIVATE_LOCAL":"PUBLIC",source:I.source.pin,source_start_byte:H.utf8(S.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(S.slice(0,d.source_end_utf16)).length,header_identity:H.textPin(d.full_header),declaration_identity:H.textPin(d.full_declaration)};
 });
 const pubs=fullDs.filter(d=>!d.private);
 const examples=[...D.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*@([A-Za-z0-9_'.]+)/gm)].map(m=>({full_type_utf8:m[1].trim(),constant:m[2],full_example_utf8:m[0],start_utf16:m.index,end_utf16:m.index+m[0].length,start_byte:H.utf8(D.slice(0,m.index)).length,end_byte:H.utf8(D.slice(0,m.index+m[0].length)).length}));
 const srcAud=[...S.matchAll(/^#print axioms\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({name:m[1],qualified_name:m[1].includes(".")?m[1]:ns+"."+m[1],command:m[0],start_utf16:m.index,end_utf16:m.index+m[0].length}));
 const drvAud=[...D.matchAll(/^#print axioms\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({name:m[1],qualified_name:m[1],command:m[0],start_utf16:m.index,end_utf16:m.index+m[0].length}));
 const types=pubs.map((d,index)=>({index,name:d.name,qualified_name:d.qualified_name,kind:d.kind,source:I.source.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_start_utf16+d.full_header.length,source_start_byte:d.source_start_byte,source_end_byte:d.source_start_byte+H.utf8(d.full_header).length,full_header:d.full_header,full_quantified_type:H.typeFromHeader(d.full_header),header_identity:d.header_identity,complete_type_identity:H.textPin(H.typeFromHeader(d.full_header)),driver_example:examples[index],source_axiom_command:srcAud[index],driver_axiom_command:drvAud[index]}));
 const imported=I.parent?H.contractDeclarations(I.parent.source.raw).filter(d=>!d.private).map((d,index)=>({...d,index,module:I.parent.module,namespace:I.parent.module,qualified_name:I.parent.module+"."+d.name,kind:/\b(theorem|def|abbrev|structure)\s/.exec(d.full_header)[1],visibility:"PUBLIC_IMPORTED_PENDING_NATIVE",source:I.parent.source.pin,owner_API:I.parent.API.pin,owner_driver:I.parent.driver.pin,source_start_byte:H.utf8(I.parent.source.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(I.parent.source.raw.slice(0,d.source_end_utf16)).length,header_identity:H.textPin(d.full_header),declaration_identity:H.textPin(d.full_declaration),owner_full_source_utf8:I.parent.source.raw})): [];
 const body=JSON.parse(I.body_peer.raw);
 const own={module,source:I.source.pin,driver:I.driver.pin,status:"OWN_SOURCE_PENDING_NATIVE",full_source_utf8:S,full_driver_utf8:D,imports:[...S.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1])};
 const parentNode=I.parent?{module:I.parent.module,source:I.parent.source.pin,driver:I.parent.driver.pin,API:I.parent.API.pin,closure:I.parent.closure.pin,body_peer:I.parent.body_peer.pin,status:"REVIEWED_SOURCE_BODY_PENDING_COMPLETE_API_REVIEW_AND_NATIVE",full_source_utf8:I.parent.source.raw}:null;
 const closure={schema:"P196_COMPLETE_PROJECT_IMPORT_CLOSURE_V1",subject:{module,source:I.source.pin,driver:I.driver.pin},current_authority:I.authority,nodes:[...(parentNode?[parentNode]:[]),own],edges:I.parent?[{from:module,to:I.parent.module,source:I.parent.source.pin}]:[],standard_edges:[{from:I.parent?I.parent.module:module,to:"Std",status:"STANDARD_LIBRARY_IMPORT"}],topological_order:[...(I.parent?[I.parent.module]:[]),module],reviewed_pending_parents:I.parent?[parentNode]:[],counts:{actual_qualified_project_imports:0,reviewed_pending_project_imports:I.parent?1:0,own:1},native_invocations:0};
 return {
 declarations:{schema:"P196_COMPLETE_OWN_DECLARATIONS_V1",subject:{module,source:I.source.pin},declarations:fullDs,counts:{total:fullDs.length,private:fullDs.filter(d=>d.private).length,public:pubs.length}},
 types:{schema:"P196_COMPLETE_PUBLIC_TYPES_AND_DRIVER_V1",subject:{module,source:I.source.pin,driver:I.driver.pin},types,complete_driver_utf8:D,source_axiom_commands:srcAud,driver_axiom_commands:drvAud,ordered_axiom_audits:drvAud.map(a=>a.qualified_name),counts:{public_types:types.length,audits:drvAud.length}},
 contracts:{schema:"P196_COMPLETE_DIRECT_DEFINING_CONTRACTS_V1",subject:{module,source:I.source.pin},contracts:imported,private_imports:[],counts:{public:imported.length,private:0}},
 closure,
 qualification:{schema:"P196_STATIC_SOURCE_ONLY_QUALIFICATION_V1",subject:{module,source:I.source.pin,driver:I.driver.pin},authority:I.authority,qualified:[],pending:I.parent?[parentNode]:[],own,body_peer:I.body_peer.pin,body_review_status:body.status,source_status:"SOURCE_ONLY_UNCOMPILED",scope:I.scope,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0},
 reuse:{schema:"P196_SOURCE_AUTHORSHIP_AND_REUSE_V1",subject:{module,source:I.source.pin,driver:I.driver.pin},source_author:"/root",API_packager:"/root/semantic_review",distinct_body_reviewer:"/root/frontier_audit",body_peer:I.body_peer.pin,body_review:body,source_and_driver_unchanged:true,public_imports:imported.map(c=>({name:c.qualified_name,source:c.source,owner_API:c.owner_API})),local_donor_copies:[],scope:I.scope},
 counts:{declarations:fullDs.length,public_types:types.length,axiom_audits:drvAud.length,project_contracts:imported.length,SDK_contracts:JSON.parse(I.SDK.raw).counts.contracts}
 };
}
function checkCellPacket(I,H) {
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);},yes=(n,v)=>eq(n,!!v,true);
 for(const [k,w] of Object.entries(I))if(w&&w.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 if(I.parent)for(const [k,w]of Object.entries(I.parent))if(w&&w.pin&&typeof w.raw==="string")eq("parent.whole."+k,H.textPin(w.raw),w.pin);
 const out=buildCellPacket(I,H);
 for(const k of ["declarations","types","contracts","closure","qualification","reuse"])eq("rebuild."+k,JSON.parse(I[k].raw),out[k]);
 const S=I.source.raw,D=I.driver.raw,A=out.declarations,T=out.types,C=out.contracts,K=JSON.parse(I.SDK.raw),B=JSON.parse(I.body_peer.raw);
 const norm=s=>s.replace(/\s/g,"");
 eq("body.source",B.subject.source,I.source.pin);eq("body.driver",B.subject.driver,I.driver.pin);eq("body.findings",B.findings,[]);
 eq("source.module",S.match(/^namespace\s+([A-Za-z0-9_.]+)/m)[1],I.module);
 eq("driver.import",D.match(/^import\s+([A-Za-z0-9_.]+)/m)[1],I.module);
 eq("counts.public",T.types.length,I.expected_public_types);eq("counts.declarations",A.declarations.length,I.expected_declarations);
 eq("counts.source_audits",T.source_axiom_commands.length,T.types.length);eq("counts.driver_audits",T.driver_axiom_commands.length,T.types.length);
 yes("source.no_admission_or_native_tactic",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(H.maskLean(S)));
 yes("source.no_eval",!/^#eval\b/m.test(H.maskLean(S)));yes("driver.no_eval",!/^#eval\b/m.test(H.maskLean(D)));
 for(const r of A.declarations){const p="own."+r.index+"."+r.name;eq(p+".source_slice",S.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq(p+".header_identity",H.textPin(r.full_header),r.header_identity);eq(p+".body_identity",H.textPin(r.full_declaration),r.declaration_identity);eq(p+".start_byte",H.utf8(S.slice(0,r.source_start_utf16)).length,r.source_start_byte);eq(p+".end_byte",H.utf8(S.slice(0,r.source_end_utf16)).length,r.source_end_byte);}
 for(const r of T.types){const p="type."+r.index+"."+r.name;eq(p+".source",r.source,I.source.pin);eq(p+".complete_type",H.typeFromHeader(r.full_header),r.full_quantified_type);eq(p+".driver_type",norm(r.driver_example.full_type_utf8),norm(r.full_quantified_type));eq(p+".constant",r.driver_example.constant,r.qualified_name);eq(p+".source_audit",r.source_axiom_command.qualified_name,r.qualified_name);eq(p+".driver_audit",r.driver_axiom_command.qualified_name,r.qualified_name);eq(p+".driver_extent",D.slice(r.driver_example.start_utf16,r.driver_example.end_utf16),r.driver_example.full_example_utf8);eq(p+".source_header_extent",S.slice(r.source_start_utf16,r.source_end_utf16),r.full_header);eq(p+".complete_type_identity",H.textPin(r.full_quantified_type),r.complete_type_identity);}
 for(const o of K.whole_sources)eq("SDK.owner."+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const r of K.contracts){const o=K.whole_sources.find(w=>w.module===r.module),p="SDK."+r.index+"."+r.qualified_name;yes(p+".owner",!!o);eq(p+".source",r.source,o.source);eq(p+".whole_declaration",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq(p+".declaration_identity",H.textPin(r.full_declaration),r.declaration_identity);eq(p+".header_identity",H.textPin(r.full_header),r.header_identity);eq(p+".start_byte",H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length,r.source_start_byte);eq(p+".end_byte",H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length,r.source_end_byte);}
 for(const g of K.generated_declaration_bindings){const c=K.contracts[g.contract_index];eq("generated."+g.name+".parent",c.qualified_name,g.parent);eq("generated."+g.name+".source",c.source,g.source);}
 const explicit=[...new Set([...H.maskLean(S).matchAll(/\b(Nat\.[A-Za-z_][A-Za-z0-9_]*)/g)].map(m=>m[1]))];
 for(const n of explicit)yes("SDK.explicit."+n,K.contracts.some(c=>c.qualified_name===n)||K.generated_declaration_bindings.some(g=>g.name===n));
 yes("SDK.congrArg",K.contracts.some(c=>c.qualified_name==="congrArg"));
 yes("SDK.omega",K.contracts.some(c=>c.qualified_name==="Lean.Elab.Tactic.Omega.evalOmega"));
 if(I.parent){for(const r of C.contracts){const d=H.contractDeclarations(I.parent.source.raw).find(x=>x.name===r.name);eq("import."+r.name+".header",r.full_header,d.full_header);eq("import."+r.name+".body",r.full_declaration,d.full_declaration);eq("import."+r.name+".source",r.source,I.parent.source.pin);eq("import."+r.name+".API",r.owner_API,I.parent.API.pin);eq("import."+r.name+".private",r.private,false);}
 eq("import.exact_names",C.contracts.map(c=>c.name),["InverseFamily","inverse_family_tail","inverse_family_outer_contradiction"]);}
 eq("closure.qualified_project_imports",out.closure.counts.actual_qualified_project_imports,0);
 eq("closure.pending_project_imports",out.closure.counts.reviewed_pending_project_imports,I.parent?1:0);
 eq("authority.literal",out.qualification.authority,I.authority);
 eq("native.none",out.qualification.native_invocations,0);
 return {schema:"P196_ROOT_SATURATED_CELL_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin},counts:out.counts,comparisons:checks.length,checks,findings,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,scope:"Exact source/type/SDK/API/import metadata consistency only; existing distinct whole-body peer is retained, and native Lean verification remains pending."};
}

