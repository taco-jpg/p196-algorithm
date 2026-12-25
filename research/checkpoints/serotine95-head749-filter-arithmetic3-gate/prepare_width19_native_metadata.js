function buildWidth19Metadata(cfg,base,source,audit,review,U,G){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const canon=x=>JSON.stringify(sorted(x)).replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const d=review.data,pub={},expanded={};
 for(const m of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length,end=source.content.indexOf(":=",start);if(end<0)throw Error("source type terminator");pub[d.module+"."+m[1]]=source.content.slice(start,end).trim();}
 const ex=[...audit.content.matchAll(/^example\b/gm)];
 if(ex.length!==d.endpoints.length)throw Error("audit inventory");
 ex.forEach((m,i)=>{const start=m.index+m[0].length,end=audit.content.indexOf(":=",start);if(end<0)throw Error("audit type terminator");expanded[d.endpoints[i]]=audit.content.slice(start,end).trim();});
 if(canon(pub)!==canon(expanded)||canon(pub)!==canon(d.full_public_types)||canon(expanded)!==canon(d.full_expanded_types))throw Error("full genuine types mismatch");
 if(d.schema!=="p196-independent-source-api-review-v1"||d.status!=="SOURCE_API_PASS_NATIVE_PENDING"||d.reviewed_commit!==source.commit||d.native_acceptance!==false||d.checks_failed!==0||d.blockers.length!==0||d.full_expanded_audit_matches_public_type_byte_for_byte!==true)throw Error("genuine review status");
 for(const[role,actual]of[["source",source],["audit",audit]]){const p=d[role];if(p.commit!==actual.commit||p.path!==actual.path||p.bytes!==actual.pin.bytes||p.sha256!==actual.pin.sha256||p.git_blob_sha1!==actual.pin.git_blob)throw Error("genuine review pin "+role);}
 const prints=t=>Array.from(t.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
 if(canon(prints(source.content))!==canon(d.endpoints)||canon(prints(audit.content))!==canon(d.endpoints))throw Error("exact FQN axiom commands");
 const target={module:d.module,endpoints:d.endpoints,source_origin_commit:source.commit,source_origin_path:source.path,source_path:cfg.prefix+"/sources/OuterElevenNineSixteenWidthNineteenExclusion.lean.txt",source_bytes:source.pin.bytes,source_sha256:source.pin.sha256,source_git_blob:source.pin.git_blob,audit_origin_commit:audit.commit,audit_origin_path:audit.path,audit_path:cfg.prefix+"/sources/Width19ImportedAudit.lean.txt",audit_bytes:audit.pin.bytes,audit_sha256:audit.pin.sha256,audit_git_blob:audit.pin.git_blob,imports:Array.from(source.content.matchAll(/^import (.+)$/gm),m=>m[1]),source_axiom_commands:prints(source.content),audit_axiom_commands:prints(audit.content),explicit_imported_types:d.endpoints.length,original_source_review:{commit:review.commit,path:review.path,local_file:"reviews/Width19.COMBINED_REVIEW.json",...review.pin},source_or_audit_edited:false};
 const targets=[target],modules=[target.module],endpoints=target.endpoints;
 if(endpoints.length!==2||target.imports.length!==1||target.imports[0]!=="P196.Foundations.LychrelDigitSums")throw Error("fixed single Foundation scope");
 const descriptor=U.sha256(U.utf8encode(canon(targets))),scope=clone(base.baseline_scope.data);
 Object.assign(scope,{schema:cfg.scope_schema,status:"UNFROZEN",source_commit:null,activation_base:null,activation_branch:cfg.activation_branch,source_api_review:"SOURCE_API_PASS_NATIVE_PENDING",root_control_review:null,independent_control_review:null,targets,new_module_count:1,new_endpoint_count:2,new_native_stages:3,old_module_count:7});
 const project=clone(base.baseline_closure.data),old=project.old_modules.map(n=>n.module),newNodes=[{module:target.module,imports:target.imports,endpoints:target.endpoints}];
 Object.assign(project,{schema:cfg.project_schema,new_module_count:1,new_endpoint_count:2,new_native_stages:3,new_modules:newNodes,project_order:[...old,...modules],project_edges:Object.fromEntries([...project.old_modules,...newNodes].map(n=>[n.module,n.imports.filter(x=>x.startsWith("P196."))]))});
 project.retained_unused_context_modules=old.filter(n=>n!=="P196.Foundations.LychrelDigitSums");
 project.retained_context_reason="The exact seven-module original context and restoration engine remain unchanged. Only Foundation is a direct import of the single new module; six retained context modules receive zero native actions.";
 project.qualification="One new width19 terminal-exclusion module, two public endpoints, and exactly three strict native stages. All accepted and superseded targets are absent from native selection.";
 const typeInventory={schema:"p196-width19-terminal-full-types-v1",status:"EXACT_AUTHENTIC_SOURCE_AUDIT_REVIEW_TYPES",types:pub,endpoint_count:2,source_edits:0,audit_edits:0};
 const texts={scope:JSON.stringify(scope,null,2)+"\n",project:JSON.stringify(project,null,2)+"\n",types:JSON.stringify(typeInventory,null,2)+"\n"};
 return{scope,project,typeInventory,targets,modules,endpoints,descriptor,texts,pins:Object.fromEntries(Object.entries(texts).map(([k,t])=>[k,pin(t)]))};
}
