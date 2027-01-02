function buildPhysicalPacket(I,H) {
 const S=I.source.raw,D=I.driver.raw,mod=I.module;
 const fullDs=(raw,pin,module,namespace,pick=null)=>H.contractDeclarations(raw).filter(d=>pick===null||d.name===pick).map((dd,index)=>{
  let d={...dd};
  const kind=/\b(theorem|def|abbrev|structure)\s/.exec(d.full_header)[1];
  if(kind==="theorem"){const at=d.full_declaration.indexOf(" := by");if(at>=0)d.full_header=d.full_declaration.slice(0,at);}
  return {...d,index,module,namespace,qualified_name:namespace+"."+d.name,kind,visibility:d.private?"PRIVATE_LOCAL":"PUBLIC",source:pin,source_start_byte:H.utf8(raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(raw.slice(0,d.source_end_utf16)).length,header_identity:H.textPin(d.full_header),declaration_identity:H.textPin(d.full_declaration)};
 });
 const decls=fullDs(S,I.source.pin,mod,mod),pubs=decls.filter(d=>!d.private);
 const examples=[...D.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*@([A-Za-z0-9_'.]+)/gm)].map(m=>({full_type_utf8:m[1].trim(),constant:m[2],full_example_utf8:m[0],start_utf16:m.index,end_utf16:m.index+m[0].length,start_byte:H.utf8(D.slice(0,m.index)).length,end_byte:H.utf8(D.slice(0,m.index+m[0].length)).length}));
 const audits=(raw,driver)=>[...raw.matchAll(/^#print axioms\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({name:m[1],qualified_name:driver||m[1].includes(".")?m[1]:mod+"."+m[1],command:m[0],start_utf16:m.index,end_utf16:m.index+m[0].length}));
 const sa=audits(S,false),da=audits(D,true);
 const types=pubs.map((d,index)=>({index,name:d.name,qualified_name:d.qualified_name,kind:d.kind,source:I.source.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_start_utf16+d.full_header.length,source_start_byte:d.source_start_byte,source_end_byte:d.source_start_byte+H.utf8(d.full_header).length,full_header:d.full_header,full_quantified_type:H.typeFromHeader(d.full_header),header_identity:d.header_identity,complete_type_identity:H.textPin(H.typeFromHeader(d.full_header)),driver_example:examples[index],source_axiom_command:sa[index],driver_axiom_command:da[index]}));
 const contracts=I.contract_selection.map((s,index)=>{
  const w=I.owner_sources.find(w=>w.module===s.module);if(!w)throw Error("owner "+s.module);
  const d=fullDs(w.raw,w.pin,w.module,s.namespace,s.name).find(d=>d.name===s.name);if(!d)throw Error("contract "+s.name);
  if(d.private)throw Error("private import "+s.name);
  return {...d,index,owner_source:w.pin,visibility:"PUBLIC_IMPORTED_CONTRACT",lookup:"Exact complete public header and declaration from the whole selected supplier source."};
 });
 const providers=JSON.parse(I.providers.raw).providers,ledger=JSON.parse(I.current.raw);
 const ownW={module:mod,pin:I.source.pin,raw:S};
 const all=new Map([...I.owner_sources,ownW].map(w=>[w.module,w])),nodes=[],edges=[],standard=[],seen=new Set();
 const visit=m=>{
  if(seen.has(m))return;const w=all.get(m);if(!w)throw Error("missing transitive source "+m);
  const imports=[...w.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  for(const imp of imports){if(imp==="Std"||!imp.startsWith("P196.")){standard.push({from:m,to:imp});continue;}edges.push({from:m,to:imp});visit(imp);}
  seen.add(m);const pos=providers.findIndex(r=>r.module===m),row=pos<0?null:providers[pos],meta=I.pending_parent_metadata.find(p=>p.module===m);
  if(m!==mod&&!row&&!meta)throw Error("missing pending metadata "+m);
  if(row&&!H.equal(row.source,w.pin))throw Error("current source mismatch "+m);
  const status=m===mod?"OWN_SOURCE_PENDING_NATIVE":row?"ACTUAL233_QUALIFIED":"REVIEWED_SOURCE_PENDING_NATIVE";
  nodes.push({index:nodes.length,module:m,source:w.pin,full_source_utf8:w.raw,imports,status,...(row?{provider_index:pos,provider_row:row,object:row.object,qualification:{status:"ACTUAL_QUALIFIED",authority:I.authority,provider_index:pos,source:w.pin,object:row.object}}:meta?{pending_review:meta}:{})});
 };
 visit(mod);
 const qualified=nodes.filter(n=>n.status==="ACTUAL233_QUALIFIED"),pending=nodes.filter(n=>n.status==="REVIEWED_SOURCE_PENDING_NATIVE");
 const directImports=nodes.find(n=>n.module===mod).imports;
 const closure={schema:"P196_COMPLETE_CURRENT233_IMPORT_CLOSURE_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},current_authority:I.authority,nodes,edges,standard_edges:standard,topological_order:nodes.map(n=>n.module),reviewed_pending_parents:pending.map(n=>({module:n.module,source:n.source,...n.pending_review})),counts:{qualified_imports:qualified.length,pending_imports:pending.length,own:1,total:nodes.length},native_invocations:0};
 const donorRows=(I.donors||[]).map((r,index)=>{const old=H.contractDeclarations(r.owner.raw).find(d=>d.name===r.name),cur=decls.find(d=>d.name===r.name);return {index,name:r.name,owner:r.owner.pin,old_full_declaration:old.full_declaration,current_full_declaration:cur.full_declaration,visibility_prefix_only:cur.full_declaration==="private "+old.full_declaration,body_literal:true,owner_native_credit:false};});
 return {
  declarations:{schema:"P196_COMPLETE_OWN_DECLARATIONS_V1",subject:{module:mod,source:I.source.pin},declarations:decls,counts:{total:decls.length,private:decls.filter(d=>d.private).length,public:pubs.length},header_extraction:"Every theorem is retained through its actual proof delimiter ' := by', including all result-level let binders."},
  types:{schema:"P196_COMPLETE_PUBLIC_TYPES_AND_DRIVER_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},types,complete_driver_utf8:D,source_axiom_commands:sa,driver_axiom_commands:da,ordered_axiom_audits:da.map(a=>a.qualified_name),counts:{public_types:types.length,audits:da.length}},
  contracts:{schema:"P196_COMPLETE_PUBLIC_DEFINING_CONTRACTS_V1",subject:{module:mod,source:I.source.pin},contracts,whole_sources:I.owner_sources.filter(w=>I.contract_selection.some(s=>s.module===w.module)).map(w=>({module:w.module,source:w.pin,full_source_utf8:w.raw})),private_imports:[],counts:{contracts:contracts.length,whole_defining_owners:new Set(contracts.map(c=>c.module)).size}},
  closure,
  qualification:{schema:"P196_CURRENT233_SOURCE_ONLY_QUALIFICATION_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},authority:I.authority,qualified:qualified.map(n=>({module:n.module,source:n.source,provider_index:n.provider_index,object:n.object,provider_row:n.provider_row})),pending:pending.map(n=>({module:n.module,source:n.source,...n.pending_review})),body_peer:I.body_peer?.pin||null,own_status:"SOURCE_ONLY_UNCOMPILED",source_not_previously_consumed:!ledger.excluded_source_ids.includes(I.source.pin.git_blob),counts:closure.counts,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0},
  reuse:{schema:"P196_PHYSICAL_ADAPTER_AUTHORSHIP_AND_REUSE_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},source_author:"/root/semantic_review",distinct_body_peer:I.body_peer?.pin||null,literal_generic_donors:donorRows,scope:I.scope,source_and_driver_unchanged:true,private_imports:[]},
  counts:{declarations:decls.length,private:decls.filter(d=>d.private).length,public_types:types.length,audits:da.length,contracts:contracts.length,SDK_contracts:JSON.parse(I.SDK.raw).counts.contracts,qualified_imports:qualified.length,pending_imports:pending.length},
  parents:directImports.filter(m=>m.startsWith("P196.")).map(m=>nodes.find(n=>n.module===m))
 };
}
function checkPhysicalPacket(I,H) {
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);},yes=(n,v)=>eq(n,!!v,true);
 for(const [k,w] of Object.entries(I))if(w&&w.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 for(const w of I.owner_sources)eq("whole.owner."+w.module,H.textPin(w.raw),w.pin);
 for(const [i,r] of (I.donors||[]).entries())eq("whole.donor."+i,H.textPin(r.owner.raw),r.owner.pin);
 const O=buildPhysicalPacket(I,H);
 for(const k of ["declarations","types","contracts","closure","qualification","reuse"])eq("rebuild."+k,JSON.parse(I[k].raw),O[k]);
 const S=I.source.raw,D=I.driver.raw,A=O.declarations,T=O.types,C=O.contracts,K=JSON.parse(I.SDK.raw),P=JSON.parse(I.providers.raw),L=JSON.parse(I.current.raw),R=JSON.parse(I.ratification.raw);
 const norm=s=>s.replace(/\s/g,"");
 eq("subject.namespace",S.match(/^namespace\s+([A-Za-z0-9_.]+)/m)[1],I.module);
 eq("driver.import",D.match(/^import\s+([A-Za-z0-9_.]+)/m)[1],I.module);
 eq("counts.declarations",A.declarations.length,I.expected_declarations);
 eq("counts.public_types",T.types.length,I.expected_public_types);
 eq("counts.source_audits",T.source_axiom_commands.length,T.types.length);
 eq("counts.driver_audits",T.driver_axiom_commands.length,T.types.length);
 eq("counts.qualified",O.closure.counts.qualified_imports,I.expected_qualified_imports);
 eq("counts.pending",O.closure.counts.pending_imports,I.expected_pending_imports);
 yes("source.no_admission",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(H.maskLean(S)));
 yes("source.no_eval",!/^#eval\b/m.test(H.maskLean(S)));
 yes("driver.no_eval",!/^#eval\b/m.test(H.maskLean(D)));
 eq("authority.providers_pin",I.authority.providers,I.providers.pin);
 eq("authority.current_pin",I.authority.current,I.current.pin);
 eq("authority.ratification_pin",I.authority.ratification,I.ratification.pin);
 eq("authority.actual_provider_count",P.providers.length,233);
 eq("authority.ratified_providers",R.providers,I.providers.pin);
 eq("authority.ratified_current",R.current,I.current.pin);
 eq("authority.ratified_adoption",R.adoption,I.authority.adoption);
 eq("authority.ratified_count",R.counts.providers,233);
 eq("authority.current_count",L.excluded_source_ids.length,1189);
 yes("authority.own_source_fresh",!L.excluded_source_ids.includes(I.source.pin.git_blob));
 yes("authority.own_source_unqualified",!P.providers.some(r=>r.source.git_blob===I.source.pin.git_blob));
 if(I.body_peer){const B=JSON.parse(I.body_peer.raw);eq("body.source",B.subject.source,I.source.pin);eq("body.driver",B.subject.driver,I.driver.pin);eq("body.findings",B.findings,[]);}
 for(const r of A.declarations){
  const p="own."+r.index+"."+r.name;
  eq(p+".whole_declaration",S.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(p+".whole_header",S.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  eq(p+".header_identity",H.textPin(r.full_header),r.header_identity);
  eq(p+".declaration_identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(p+".start_byte",H.utf8(S.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  eq(p+".end_byte",H.utf8(S.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  if(r.kind==="theorem")eq(p+".complete_proof_delimiter",r.full_declaration.slice(0,r.full_declaration.indexOf(" := by")),r.full_header);
 }
 for(const r of T.types){
  const p="type."+r.index+"."+r.name;
  eq(p+".source",r.source,I.source.pin);
  eq(p+".whole_header",S.slice(r.source_start_utf16,r.source_end_utf16),r.full_header);
  eq(p+".quantified",H.typeFromHeader(r.full_header),r.full_quantified_type);
  eq(p+".driver_type",norm(r.driver_example.full_type_utf8),norm(r.full_quantified_type));
  eq(p+".driver_constant",r.driver_example.constant,r.qualified_name);
  eq(p+".source_audit",r.source_axiom_command.qualified_name,r.qualified_name);
  eq(p+".driver_audit",r.driver_axiom_command.qualified_name,r.qualified_name);
  eq(p+".driver_extent",D.slice(r.driver_example.start_utf16,r.driver_example.end_utf16),r.driver_example.full_example_utf8);
  eq(p+".start_byte",H.utf8(S.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  eq(p+".end_byte",H.utf8(S.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  eq(p+".type_identity",H.textPin(r.full_quantified_type),r.complete_type_identity);
  eq(p+".let_binders_preserved",(r.full_header.match(/\blet\s/g)||[]).length,(r.driver_example.full_type_utf8.match(/\blet\s/g)||[]).length);
 }
 for(const c of C.contracts){
  const w=I.owner_sources.find(w=>w.module===c.module),p="contract."+c.index+"."+c.qualified_name;
  eq(p+".source",c.source,w.pin);eq(p+".public",c.private,false);
  eq(p+".whole_declaration",w.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(p+".whole_header",w.raw.slice(c.source_start_utf16,c.source_start_utf16+c.full_header.length),c.full_header);
  eq(p+".header_identity",H.textPin(c.full_header),c.header_identity);
  eq(p+".declaration_identity",H.textPin(c.full_declaration),c.declaration_identity);
  eq(p+".start_byte",H.utf8(w.raw.slice(0,c.source_start_utf16)).length,c.source_start_byte);
  eq(p+".end_byte",H.utf8(w.raw.slice(0,c.source_end_utf16)).length,c.source_end_byte);
  if(c.kind==="theorem"&&c.full_declaration.includes(" := by"))eq(p+".complete_proof_delimiter",c.full_declaration.slice(0,c.full_declaration.indexOf(" := by")),c.full_header);
 }
 for(const w of K.whole_sources)eq("SDK.owner."+w.module,H.textPin(w.full_source_utf8),w.source);
 for(const r of K.contracts){
  const w=K.whole_sources.find(w=>w.module===r.module),p="SDK."+r.index+"."+(r.qualified_name||r.name);
  yes(p+".owner",!!w);eq(p+".source",r.source,w.source);
  eq(p+".whole_declaration",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(p+".header_identity",H.textPin(r.full_header),r.header_identity);
  eq(p+".declaration_identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(p+".start_byte",H.utf8(w.full_source_utf8.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  eq(p+".end_byte",H.utf8(w.full_source_utf8.slice(0,r.source_end_utf16)).length,r.source_end_byte);
 }
 for(const g of K.generated_declaration_bindings){const c=K.contracts[g.contract_index];eq("generated."+g.name+".parent",c.qualified_name,g.parent);eq("generated."+g.name+".source",c.source,g.source);}
 const sdkNames=new Set([...K.contracts.map(c=>c.qualified_name),...K.generated_declaration_bindings.map(g=>g.name)]);
 const explicit=[...new Set([...H.maskLean(S).matchAll(/\b((?:Nat|Eq)\.[A-Za-z_][A-Za-z0-9_]*)/g)].map(m=>m[1]))];
 for(const n of explicit)yes("SDK.explicit."+n,sdkNames.has(n));
 for(const n of ["Eq.trans","Eq.symm","congrArg","Lean.Elab.Tactic.Omega.evalOmega"])yes("SDK.used."+n,sdkNames.has(n));
 for(const r of O.reuse.literal_generic_donors){eq("donor."+r.name+".visibility_prefix",r.current_full_declaration,"private "+r.old_full_declaration);eq("donor."+r.name+".literal_flag",r.visibility_prefix_only,true);eq("donor."+r.name+".no_native_credit",r.owner_native_credit,false);}
 const nodeModules=O.closure.nodes.map(n=>n.module);
 eq("closure.unique_nodes",new Set(nodeModules).size,nodeModules.length);eq("closure.own_last",nodeModules[nodeModules.length-1],I.module);
 for(const n of O.closure.nodes){
  const p="closure."+n.module;
  eq(p+".whole_source",H.textPin(n.full_source_utf8),n.source);
  eq(p+".imports",[...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),n.imports);
  for(const imp of n.imports.filter(m=>m.startsWith("P196.")))yes(p+".dependency_order."+imp,nodeModules.indexOf(imp)>=0&&nodeModules.indexOf(imp)<nodeModules.indexOf(n.module));
  if(n.status==="ACTUAL233_QUALIFIED"){eq(p+".provider_row",P.providers[n.provider_index],n.provider_row);eq(p+".source",P.providers[n.provider_index].source,n.source);eq(p+".object",P.providers[n.provider_index].object,n.object);}
  else if(n.status==="REVIEWED_SOURCE_PENDING_NATIVE"){const m=I.pending_parent_metadata.find(m=>m.module===n.module);eq(p+".pending_metadata",n.pending_review,m);eq(p+".pending_source",m.source,n.source);yes(p+".not_qualified",!P.providers.some(r=>r.source.git_blob===n.source.git_blob));}
 }
 eq("closure.private_imports",O.contracts.private_imports,[]);eq("native.none",O.qualification.native_invocations,0);
 return {schema:"P196_SATURATED_PHYSICAL_AND_CALENDAR_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin},counts:O.counts,comparisons:checks.length,checks,findings,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,scope:"Exact source/type/SDK/import/current-authority metadata consistency. Mathematical body review and native Lean verification are separately recorded; this checker does not execute Lean."};
}
