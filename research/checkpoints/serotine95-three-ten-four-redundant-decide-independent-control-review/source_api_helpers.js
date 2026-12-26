function stable(value) {
 if (Array.isArray(value)) return "["+value.map(stable).join(",")+"]";
 if (value && typeof value==="object") return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+stable(value[k])).join(",")+"}";
 return JSON.stringify(value);
}
function same(a,b){return stable(a)===stable(b);}
function assignment(source,name){
 const matches=[...source.matchAll(new RegExp("^"+name+"\\s*=\\s*","gm"))];
 if(matches.length!==1)throw Error("assignment occurrence "+name);
 const pos=matches[0].index+matches[0][0].length;
 let end=pos,depth=0,quote=false,escape=false;
 for(;end<source.length;end++){
  const c=source[end];
  if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
  if(c==='"'){quote=true;continue;}
  if(c==="["||c==="{")depth++;
  if(c==="]"||c==="}"){depth--;if(depth===0){end++;break;}}
  if(depth===0&&c==="\n")break;
 }
 return JSON.parse(source.slice(pos,end).trim());
}
function forward(source,patches,reverse=false){
 const steps=reverse?[...patches].reverse():patches;
 for(const p of steps){
  const a=reverse?p.after:p.before,b=reverse?p.before:p.after;
  if(typeof a!=="string"||!a||source.split(a).length!==2)throw Error("non-unique full substitution: "+p.reason);
  source=source.replace(a,b);
 }
 return source;
}
function explicitArguments(rawType){
 let pos=0;const names=[];
 while(pos<rawType.length){
  while(/\s/.test(rawType[pos]||"")&&pos<rawType.length)pos++;
  if(rawType[pos]===":")return names;
  if(rawType[pos]!=="(")throw Error("unsupported explicit binder at "+pos);
  const start=++pos;let depth=1,colon=-1;
  for(;pos<rawType.length&&depth;pos++){
   if(rawType[pos]==="(")depth++;
   else if(rawType[pos]===")")depth--;
   else if(rawType[pos]===":"&&depth===1&&colon<0)colon=pos;
  }
  if(depth||colon<0)throw Error("unbalanced or untyped binder");
  const ns=rawType.slice(start,colon).trim().split(/\s+/);
  if(ns.some(x=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("nonliteral binder");
  names.push(...ns);
 }
 throw Error("missing result separator");
}
function fullAudit(source,audit,module,parse){
 const pub=parse(source).filter(x=>!x.private);
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(pub.length!==examples.length)throw Error("public/audit cardinality");
 return pub.map((p,n)=>{
  const start=examples[n].index+7,sep=audit.indexOf(":=",start);
  if(sep<0)throw Error("missing example body");
  let end=examples[n+1]?.index??audit.length;
  const nextCommand=audit.slice(sep+2,end).search(/^(?:#print|end\b)/m);
  if(nextCommand>=0)end=sep+2+nextCommand;
  const rawAudit=audit.slice(start,sep);
  const body=audit.slice(sep+2,end).trim().replace(/^by\s+exact\s+/,"");
  return {endpoint:module+"."+p.name,raw_public_type:p.raw_type,raw_audit_type:rawAudit,arguments:explicitArguments(p.raw_type),application:body,source_declaration:p.text};
 });
}
function semanticChanges(before,after,path=[]){
 if(same(before,after))return [];
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  return [...new Set([...Object.keys(before),...Object.keys(after)])].flatMap(k=>semanticChanges(before[k],after[k],path.concat(k)));
 }
 return [{path,before,after}];
}
function trimmedMap(x){return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));}


function constructExpectedThree(sources,baselineProject,prefix,H,P,stable,fullAudit){
 const targets=sources.map((r,n)=>{
  const peer=JSON.parse(r.peer_origin.content),module=peer.module,name=module.split(".").pop(),full=fullAudit(r.source.content,r.audit.content,module,P);
  const prints=text=>(text.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice("#print axioms ".length));
  const sourcePrints=prints(r.source.content),auditPrints=prints(r.audit.content),imports=(r.source.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),s=H(r.source.content),a=H(r.audit.content),rp=H(r.peer_origin.content);
  return {module,endpoints:full.map(x=>x.endpoint),source_origin_commit:r.source.commit,source_origin_path:r.source.path,source_path:prefix+"/sources/"+name+".lean.txt",source_bytes:s.bytes,source_sha256:s.sha256,source_git_blob:s.git_blob,audit_origin_commit:r.audit.commit,audit_origin_path:r.audit.path,audit_path:prefix+"/sources/ImportedAudit"+(n+1)+".lean.txt",audit_bytes:a.bytes,audit_sha256:a.sha256,audit_git_blob:a.git_blob,imports,source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,source_axiom_namespace:module,source_axiom_resolved_endpoints:sourcePrints.map(x=>x.includes(".")?x:module+"."+x),explicit_imported_types:full.length,original_source_review:{commit:r.peer_origin.commit,path:r.peer_origin.path,bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob,local_file:"reviews/"+name+".COMBINED_REVIEW.json"},source_or_audit_edited:false};
 });
 const inventory={schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:3,new_endpoint_count:3,modules:targets.map((t,n)=>{
  const full=fullAudit(sources[n].source.content,sources[n].audit.content,t.module,P),v={module:t.module,endpoints:t.endpoints,full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
  for(const x of full){v.full_public_types[x.endpoint]=x.raw_public_type.trim();v.full_expanded_types[x.endpoint]=x.raw_audit_type.trim();v.raw_public_types[x.endpoint]=x.raw_public_type;v.raw_expanded_types[x.endpoint]=x.raw_audit_type;}return v;
 })};
 const project=JSON.parse(baselineProject),prior=project.new_modules.map(x=>x.module);
 project.new_module_count=3;project.new_endpoint_count=3;project.new_native_stages=9;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));
 const edges={};for(const[name,imports]of Object.entries(project.project_edges))if(!prior.includes(name))edges[name]=imports;for(const t of targets)edges[t.module]=t.imports;project.project_edges=edges;
 const inventoryText=JSON.stringify(inventory,null,2)+"\n",projectText=JSON.stringify(project,null,2)+"\n";
 const order=project.project_order,topological=Object.entries(project.project_edges).every(([module,deps])=>deps.every(dep=>order.indexOf(dep)>=0&&order.indexOf(dep)<order.indexOf(module)));
 return {targets,descriptor:H(stable(targets)).sha256,inventory:{content:inventoryText,pin:H(inventoryText)},project:{content:projectText,pin:H(projectText)},topological,counts:{new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_module_count:6}};
}

