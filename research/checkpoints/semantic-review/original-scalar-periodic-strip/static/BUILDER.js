function buildPeriodicStripPacket(I,H) {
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
  const status=m===mod?"OWN_SOURCE_PENDING_NATIVE":row?"ACTUAL233_QUALIFIED":"SOURCE_ONLY_PARENT_PENDING_NATIVE_AND_REVIEW";
  nodes.push({index:nodes.length,module:m,source:w.pin,full_source_utf8:w.raw,imports,status,...(row?{provider_index:pos,provider_row:row,object:row.object,qualification:{status:"ACTUAL_QUALIFIED",authority:I.authority,provider_index:pos,source:w.pin,object:row.object}}:meta?{pending_review:meta}:{})});
 };
 visit(mod);
 const qualified=nodes.filter(n=>n.status==="ACTUAL233_QUALIFIED"),pending=nodes.filter(n=>n.status==="SOURCE_ONLY_PARENT_PENDING_NATIVE_AND_REVIEW");
 const directImports=nodes.find(n=>n.module===mod).imports;
 const closure={schema:"P196_COMPLETE_CURRENT233_IMPORT_CLOSURE_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},current_authority:I.authority,nodes,edges,standard_edges:standard,topological_order:nodes.map(n=>n.module),reviewed_pending_parents:pending.map(n=>({module:n.module,source:n.source,...n.pending_review})),counts:{qualified_imports:qualified.length,pending_imports:pending.length,own:1,total:nodes.length},native_invocations:0};
 const donorRows=(I.donors||[]).map((r,index)=>{const old=H.contractDeclarations(r.owner.raw).find(d=>d.name===r.name),cur=decls.find(d=>d.name===r.name);return {index,name:r.name,owner:r.owner.pin,old_full_declaration:old.full_declaration,current_full_declaration:cur.full_declaration,visibility_prefix_only:cur.full_declaration==="private "+old.full_declaration,body_literal:true,owner_native_credit:false};});
 return {
  declarations:{schema:"P196_COMPLETE_OWN_DECLARATIONS_V1",subject:{module:mod,source:I.source.pin},declarations:decls,counts:{total:decls.length,private:decls.filter(d=>d.private).length,public:pubs.length},header_extraction:"Every theorem is retained through its actual proof delimiter ' := by', including all result-level let binders."},
  types:{schema:"P196_COMPLETE_PUBLIC_TYPES_AND_DRIVER_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},types,complete_driver_utf8:D,source_axiom_commands:sa,driver_axiom_commands:da,ordered_axiom_audits:da.map(a=>a.qualified_name),counts:{public_types:types.length,audits:da.length}},
  contracts:{schema:"P196_COMPLETE_PUBLIC_DEFINING_CONTRACTS_V1",subject:{module:mod,source:I.source.pin},contracts,whole_sources:I.owner_sources.filter(w=>I.contract_selection.some(s=>s.module===w.module)).map(w=>({module:w.module,source:w.pin,full_source_utf8:w.raw})),private_imports:[],counts:{contracts:contracts.length,whole_defining_owners:new Set(contracts.map(c=>c.module)).size}},
  closure,
  qualification:{schema:"P196_CURRENT233_SOURCE_ONLY_QUALIFICATION_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},authority:I.authority,qualified:qualified.map(n=>({module:n.module,source:n.source,provider_index:n.provider_index,object:n.object,provider_row:n.provider_row})),pending:pending.map(n=>({module:n.module,source:n.source,...n.pending_review})),body_peer:I.body_peer?.pin||null,own_status:"SOURCE_ONLY_UNCOMPILED",source_not_previously_consumed:!ledger.excluded_source_ids.includes(I.source.pin.git_blob),counts:closure.counts,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0},
  reuse:{schema:"P196_PERIODIC_STRIP_AUTHORSHIP_AND_REUSE_V1",subject:{module:mod,source:I.source.pin,driver:I.driver.pin},source_author:I.source_author,distinct_body_peer:I.body_peer?.pin||null,literal_generic_donors:donorRows,credited_reuse:I.credited_reuse||[],exact_source_history:I.source_history||[],scope:I.scope,source_and_driver_unchanged:true,private_imports:[]},
  counts:{declarations:decls.length,private:decls.filter(d=>d.private).length,public_types:types.length,audits:da.length,contracts:contracts.length,SDK_contracts:JSON.parse(I.SDK.raw).counts.contracts,qualified_imports:qualified.length,pending_imports:pending.length},
  parents:directImports.filter(m=>m.startsWith("P196.")).map(m=>nodes.find(n=>n.module===m))
 };
}