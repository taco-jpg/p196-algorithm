function buildNineTailMetadata(cfg,r,localReview,U,G){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const order=x=>Array.isArray(x)?x.map(order):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])])):x;
 const canonical=x=>JSON.stringify(order(x)).replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 function target(source,audit,review,sourceLocal,auditLocal,reviewLocal){
   const d=review.data,publicTypes={},expanded={};
   for(const m of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){
     const start=m.index+m[0].length,end=source.content.indexOf(":=",start);if(end<0)throw Error("source assignment");
     publicTypes[d.module+"."+m[1]]=source.content.slice(start,end).trim();
   }
   const examples=[...audit.content.matchAll(/^example\b/gm)];
   if(examples.length!==d.endpoints.length)throw Error("audit endpoint count");
   examples.forEach((m,i)=>{const start=m.index+m[0].length,end=audit.content.indexOf(":=",start);if(end<0)throw Error("audit assignment");expanded[d.endpoints[i]]=audit.content.slice(start,end).trim();});
   if(canonical(publicTypes)!==canonical(expanded)||canonical(d.full_public_types)!==canonical(publicTypes)||canonical(d.full_expanded_types)!==canonical(expanded)||d.full_expanded_audit_matches_public_type_byte_for_byte!==true)throw Error("exact review source audit types");
   if(d.schema!=="p196-independent-source-api-review-v1"||d.status!=="SOURCE_API_PASS_NATIVE_PENDING"||d.native_acceptance!==false||d.checks_failed!==0||d.blockers.length!==0||d.reviewed_commit!==source.commit)throw Error("source review status");
   for(const[role,actual]of[["source",source],["audit",audit]]){const e=d[role];if(e.commit!==actual.commit||e.path!==actual.path||e.bytes!==actual.pin.bytes||e.sha256!==actual.pin.sha256||e.git_blob_sha1!==actual.pin.git_blob)throw Error(role+" review pin");}
   return {types:publicTypes,entry:{
     module:d.module,endpoints:d.endpoints,
     source_origin_commit:source.commit,source_origin_path:source.path,source_path:cfg.prefix+"/"+sourceLocal,source_bytes:source.pin.bytes,source_sha256:source.pin.sha256,source_git_blob:source.pin.git_blob,
     audit_origin_commit:audit.commit,audit_origin_path:audit.path,audit_path:cfg.prefix+"/"+auditLocal,audit_bytes:audit.pin.bytes,audit_sha256:audit.pin.sha256,audit_git_blob:audit.pin.git_blob,
     imports:[...source.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),
     source_axiom_commands:[...source.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),
     normalized_source_axiom_commands:d.endpoints,audit_axiom_commands:[...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),
     explicit_imported_types:d.endpoints.length,original_source_review:{commit:review.commit,path:review.path,local_file:reviewLocal,...review.pin},source_or_audit_edited:false
   }};
 }
 const a=target(r.obstruction_source,r.obstruction_audit,r.obstruction_review,"sources/NineTailFirstHighExtensionObstruction.lean.txt","sources/OneColumnImportedAudit.lean.txt","reviews/NineTailObstruction.NATIVE_REVIEW.json");
 const b=target(r.local_source,r.local_audit,localReview,"sources/NineTailLocalClosureObstruction.lean.txt","sources/LocalClosureImportedAudit.lean.txt","reviews/NineTailLocal.NATIVE_REVIEW.json");
 const targets=[a.entry,b.entry],modules=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
 if(modules.length!==2||endpoints.length!==5)throw Error("fixed scope");
 const descriptor=U.sha256(U.utf8encode(canonical(targets)));
 const scope=clone(r.baseline_scope.data);
 Object.assign(scope,{schema:cfg.scope_schema,status:"UNFROZEN",source_commit:null,activation_base:null,activation_branch:cfg.activation_branch,source_api_review:"SOURCE_API_PASS_NATIVE_PENDING",root_control_review:null,independent_control_review:null,targets,new_module_count:2,new_endpoint_count:5,new_native_stages:6,old_module_count:7});
 const project=clone(r.baseline_closure.data),old=project.old_modules.map(n=>n.module),newNodes=targets.map(({module,imports,endpoints})=>({module,imports,endpoints}));
 Object.assign(project,{schema:cfg.project_schema,new_module_count:2,new_endpoint_count:5,new_native_stages:6,new_modules:newNodes,project_order:[...old,...modules],project_edges:Object.fromEntries([...project.old_modules,...newNodes].map(n=>[n.module,n.imports.filter(x=>x.startsWith("P196."))]))});
 project.retained_unused_context_modules=old.filter(x=>x!=="P196.Foundations.LychrelDigitSums");
 project.retained_context_reason="The unchanged seven-input accepted context and restoration engine are retained. Only Foundation is imported by the obstruction; the independent local certificate imports the pinned standard runtime object Std. Six other context modules remain unused, with zero native reexecution.";
 project.qualification="Two new modules and five endpoints: the latest three-endpoint one-column obstruction and the two-endpoint Std-only local nonclosure certificate. Previously accepted targets and superseded unaccepted variants are excluded from native selection.";
 const typeInventory={schema:"p196-nine-tail-obstruction-local-full-types-v1",status:"EXACT_AUTHENTIC_SOURCE_AUDIT_REVIEW_TYPES",types:{...a.types,...b.types},endpoint_count:5,source_edits:0,audit_edits:0};
 const texts={scope:JSON.stringify(scope,null,2)+"\n",project:JSON.stringify(project,null,2)+"\n",types:JSON.stringify(typeInventory,null,2)+"\n"};
 return {scope,project,typeInventory,targets,modules,endpoints,descriptor,texts,pins:Object.fromEntries(Object.entries(texts).map(([k,t])=>[k,pin(t)]))};
}
