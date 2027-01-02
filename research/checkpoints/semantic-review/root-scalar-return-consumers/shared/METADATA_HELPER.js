
function Bclone(x){return JSON.parse(JSON.stringify(x));}
function Bimports(raw){return [...raw.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);}
function Bnamespace(raw){const m=raw.match(/^namespace ([A-Za-z0-9_.]+)$/m);if(!m)throw Error("namespace");return m[1];}
function BnamespaceAt(raw,pos,H){const stack=[];for(const z of H.maskLean(raw.slice(0,pos)).matchAll(/^\s*(namespace|section|end)(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?[ \t]*$/gm)){if(z[1]==="namespace")stack.push({kind:"namespace",name:z[2]||""});else if(z[1]==="section")stack.push({kind:"section",name:""});else stack.pop();}return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
function Bdeclarations(w,module,H,qualification){
 return H.contractDeclarations(w.raw).map((d,index)=>{
  const namespace=BnamespaceAt(w.raw,d.source_start_utf16,H),kind=(H.maskLean(d.full_declaration).match(/\b(theorem|def|abbrev|structure|inductive|instance|axiom)\b/)||[])[1]||"unknown";
  let full_header=d.full_header;
  if(kind==="theorem"){const end=d.full_declaration.indexOf(" := by");if(end>=0)full_header=d.full_declaration.slice(0,end);}
  const qualified_name=d.name.includes(".")?d.name:(namespace?namespace+".":"")+d.name;
  return {index,module,namespace,name:d.name,qualified_name,kind,private:d.private,visibility:d.private?"private":"public",source:w.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(w.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(w.raw.slice(0,d.source_end_utf16)).length,full_header,full_declaration:d.full_declaration,header_identity:H.textPin(full_header),declaration_identity:H.textPin(d.full_declaration),current_qualification:qualification||null};
 });
}
function Bchecks(raw){
 const rows=[];for(const m of raw.matchAll(/^#check \(([A-Za-z_][A-Za-z0-9_.']*)[ \t]*:[ \t]*/gm)){
  let depth=1,end=m.index+m[0].length;
  for(;end<raw.length;end++){if(raw[end]==="(")depth++;else if(raw[end]===")"&&--depth===0)break;}
  if(depth!==0)throw Error("unclosed #check "+m[1]);
  rows.push({name:m[1],start:m.index,end:end+1,full:raw.slice(m.index,end+1),type:raw.slice(m.index+m[0].length,end)});
 }return rows;
}
function Baudits(raw){return [...raw.matchAll(/^#print axioms ([A-Za-z_][A-Za-z0-9_.']*)[ \t]*$/gm)].map(m=>m[1]);}
function Btypes(source,driver,decls,H){
 const cs=Bchecks(driver.raw),ds=decls.filter(d=>!d.private);
 if(cs.length!==ds.length)throw Error("public count");
 return ds.map((d,index)=>{const c=cs[index];if(c.name!==d.name&&c.name!==d.qualified_name)throw Error("type order");
 const end=d.source_start_utf16+d.full_header.length;
 return {index,name:d.name,qualified_name:d.qualified_name,source:source.pin,complete_source_type:d.full_header,declaration_quantified_type:H.typeFromHeader(d.full_header),complete_imported_type:c.type,complete_imported_example:c.full,driver_presentation:"The complete original imported #check type is literal; only its separate audit argument is namespace-qualified.",source_start_utf16:d.source_start_utf16,source_end_utf16:end,source_start_byte:H.utf8(source.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(source.raw.slice(0,end)).length,driver_start_utf16:c.start,driver_end_utf16:c.end,driver_start_byte:H.utf8(driver.raw.slice(0,c.start)).length,driver_end_byte:H.utf8(driver.raw.slice(0,c.end)).length,source_type_identity:H.textPin(d.full_header),type_identity:H.textPin(c.type),example_identity:H.textPin(c.full),axiom_audit:"#print axioms "+d.name,fully_qualified_axiom_audit:"#print axioms "+d.qualified_name};
 });
}

function Bclosure(module,bank,authority){
 const seen=new Set(),visiting=new Set(),nodes=[],edges=[],standard_edges=[];
 function visit(m){if(seen.has(m))return;if(visiting.has(m))throw Error("cycle "+m);const node=bank[m];if(!node)throw Error("missing import "+m);visiting.add(m);for(const im of node.imports){if(im.startsWith("P196.")){visit(im);edges.push({from:m,to:im,kind:"PROJECT_IMPORT",source:bank[im].source});}else standard_edges.push({from:m,to:im,kind:"STANDARD_LIBRARY_IMPORT",release:"Lean v4.19.0"});}visiting.delete(m);seen.add(m);const row=Bclone(node);row.index=nodes.length;if(m===module){row.status="SUBJECT_SOURCE_ONLY_UNCOMPILED";row.qualification={status:"PENDING_DISTINCT_SOURCE_TYPE_REVIEW_AND_NATIVE",source:row.source,driver:node.qualification.driver};}nodes.push(row);}
 visit(module);return {schema:"SCALAR_BOUNDARY_BUDGET_CLOSED_SOURCE_DEPENDENCY_V1",subject:module,root:module,current_authority:authority,nodes,edges,standard_edges,topological_order:nodes.map(n=>n.module),reviewed_pending_parents:nodes.filter(n=>n.module!==module&&n.status!=="QUALIFIED_ACTUAL225").map(n=>({module:n.module,...n.qualification})),counts:{nodes:nodes.length,qualified:nodes.filter(n=>n.status==="QUALIFIED_ACTUAL225").length,pending:nodes.filter(n=>n.module!==module&&n.status!=="QUALIFIED_ACTUAL225").length,own:1,project_edges:edges.length,standard_edges:standard_edges.length},scope:"Whole source dependency cone. Native45-rejected Lift history is not admitted; current reviewed Lift repair remains pending Native46. Selected local budget suppliers remain source-only. No numeric search, compiler or native action.",execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,ref_mutations:0}};
}

function Rtypes(source,driver,decls,H){const audits=Baudits(source.raw);return Btypes(source,driver,decls,H).map((t,i)=>({...t,axiom_audit:"#print axioms "+audits[i],driver_presentation:"The complete Root-authored source and imported driver are retained literally; no source, type or audit change."}));}
function Rclosure(module,bank,authority){const C=Bclosure(module,bank,authority);C.schema="ROOT_SCALAR_FINITE_RETURN_CONSUMER_DEPENDENCY_CLOSURE_V1";C.scope="Whole effective source dependency cone under actual225. The exact Native46 selected repairs and consumers remain reviewed pending native; new budget suppliers and FiniteReturn remain pending complete qualification. Historical frozen APIs are not rewritten.";return C;}
