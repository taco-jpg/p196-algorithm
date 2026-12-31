function normalizeFrozenFifteen(I,U){
 const need=(x,m)=>{if(!x)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
 function header(decl){
  let depth=0,string=false,block=0;
  for(let i=0;i<decl.length;i++){
   if(block){if(decl.slice(i,i+2)==="/-"){block++;i++;}else if(decl.slice(i,i+2)==="-/"){block--;i++;}continue;}
   if(string){if(decl[i]==="\\"){i++;continue;}if(decl[i]==='"')string=false;continue;}
   if(decl.slice(i,i+2)==="/-"){block=1;i++;continue;}
   if(decl.slice(i,i+2)==="--"){i=decl.indexOf("\n",i);if(i<0)break;continue;}
   if(decl[i]==='"'){string=true;continue;}
   if("([{".includes(decl[i]))depth++;
   if(")]}".includes(decl[i]))depth--;
   if(depth===0&&decl.slice(i,i+2)===":=")return decl.slice(0,i).trimEnd();
  }
  throw Error("No declaration assignment");
 }
 const targets=[];
 for(const r of I.modules){
  const api=I.apis[r.group],peer=I.peers[r.group],source=I.raw[r.source.blob],audit=I.raw[r.audit.blob];
  for(const [raw,p]of[[source,r.source],[audit,r.audit]])need(typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256,"exact selected input "+r.module);
  const imports=[...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  if(r.original_module_record.imports)need(U.eq(imports,r.original_module_record.imports),"original imports "+r.module);
  const endpointRows=api.endpoints.filter(e=>e.module===r.module);
  need(endpointRows.length===r.names.length,"endpoint count "+r.module);
  const endpoints=r.names.map((name,i)=>{
   const qualified=r.namespace+"."+name,apiRow=endpointRows.find(e=>e.qualified_name===qualified);
   need(apiRow&&apiRow.source.blob===r.source.blob&&apiRow.audit.blob===r.audit.blob,"API exact endpoint "+qualified);
   const complete=header(apiRow.complete_declaration),start=source.indexOf(complete);
   need(start>=0&&source.indexOf(complete,start+1)<0,"unique literal header "+qualified);
   need(apiRow.full_explicit===r.full[i]&&apiRow.argument_names.length===r.full[i],"full explicit contract "+qualified);
   return {qualified_name:qualified,name,full_explicit_inputs:r.full[i],ordered_explicit_names:clone(apiRow.argument_names),complete_header:complete,source_span:{start,end:start+complete.length},complete_original_api_endpoint:clone(apiRow),source_api:r.complete_source_api};
  });
  const queries=[...audit.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  need(queries.length===endpoints.length&&queries.every((q,i)=>q===endpoints[i].qualified_name||q===endpoints[i].name),"literal audit query order "+r.module);
  const examples=[...audit.matchAll(/^example\b/gm)].length,checks=[...audit.matchAll(/^#check\b/gm)].length;
  const sourceBindings=[],auditBindings=[];
  for(const [key,box]of Object.entries(api.inputs)){if(!box.pin||typeof box.raw!=="string")continue;if(box.pin.blob===r.source.blob){need(box.raw===source,"whole source API input "+r.module);sourceBindings.push({api:r.complete_source_api,selector:"/inputs/"+key,pin:box.pin});}if(box.pin.blob===r.audit.blob){need(box.raw===audit,"whole audit API input "+r.module);auditBindings.push({api:r.complete_source_api,selector:"/inputs/"+key,pin:box.pin});}}
  need(sourceBindings.length>0&&auditBindings.length>0,"complete direct source/audit bindings "+r.module);
  const predicates=api.predicates.filter(e=>e.module===r.module);
  need(predicates.length===r.predicates.length,"predicate count "+r.module);
  targets.push({module:r.module,source:r.source,audit:r.audit,imports,complete_source_raw:source,complete_audit_raw:audit,endpoints,axiom_query_names:queries,full_explicit_inputs:endpoints.reduce((n,e)=>n+e.full_explicit_inputs,0),audit_examples:examples,audit_checks:checks,theorem_examples:endpoints.length,audit_queries:examples+checks,predicates,source_input_bindings:sourceBindings,audit_input_bindings:auditBindings,direct_audit_input:auditBindings[0],source_peer:{pin:peer.pin,scope:"Closed whole selected source/API peer, retained without replay; source-only and not native acceptance.",source_api:r.complete_source_api,reexecution:false},selection_authority:r.author_handoff,original_frozen_handoff_module:clone(r.original_module_record),status:"FROZEN_SOURCE_REVIEWED_NATIVE_UNINVOKED",cohort_partition:"FROZEN_LATER15_BASELINE",group:r.group});
 }
 const counts={targets:targets.length,endpoints:targets.reduce((n,r)=>n+r.endpoints.length,0),full_explicit_inputs:targets.reduce((n,r)=>n+r.full_explicit_inputs,0),predicates:targets.reduce((n,r)=>n+r.predicates.length,0),audit_examples:targets.reduce((n,r)=>n+r.audit_examples,0),audit_checks:targets.reduce((n,r)=>n+r.audit_checks,0)};
 need(counts.targets===15&&counts.endpoints===52&&counts.full_explicit_inputs===351&&counts.predicates===19,"frozen15 exact scope");
 return{schema:"C442_FROZEN15_LITERAL_SOURCE_AUDIT_BASELINE_V1",status:"SOURCE_BASELINE_ONLY_PREVENTIVE_SUCCESSORS_SEPARATE",source_handoffs:I.handoffs,whole_source_peers:Object.values(I.peers).map(p=>p.pin),target_order:targets.map(r=>r.module),targets,counts,boundary:"Exact frozen15 source/API/header/audit bindings only. No source proof, provider, codec or prior authority checker executed. Selected preventive successors remain separately attributed."};
}