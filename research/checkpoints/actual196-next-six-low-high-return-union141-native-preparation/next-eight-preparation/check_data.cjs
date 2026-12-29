"use strict";
const {H}=require("./hash_runtime.cjs");
function check(input){
 const rows=[],ok=(name,test,detail=null)=>rows.push({name,passed:!!test,...(detail===null?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const m=input.metadata,s=m.scope,u=JSON.parse(input.baseline.union141),oldProject=JSON.parse(input.baseline.project),oldManifest=JSON.parse(input.baseline.cache_manifest),manifest=JSON.parse(input.cache.manifest);
 ok("fixed selected counts",s.targets.length===8&&s.new_module_count===8&&s.new_endpoint_count===19&&s.new_native_stages===24&&s.old_module_count===141);
 ok("inactive prepared scope",s.status==="PREPARED"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 ok("exact source/audit byte totals",m.target_source_bytes===189217&&m.target_audit_bytes===41277);
 ok("normalized saved constructor rows",eq(input.saved_targets,input.targets));
 const order=s.targets.map(x=>x.module),seen=new Set(u.order),external=new Set();let endpoints=0;
 ok("literal141 project prefix",eq(m.project.project_order.slice(0,141),u.order)&&eq(m.project.old_modules,oldProject.old_modules)&&u.order.length===141&&seen.size===141);
 ok("literal141 dependency edges",u.order.every(n=>eq(m.project.project_edges[n],oldProject.project_edges[n])));
 ok("selected149 unique project",m.project.project_order.length===149&&new Set(m.project.project_order).size===149&&eq(m.project.project_order.slice(141),order));
 ok("literal review structural schema",m.allow.schema==="p196-next-six-source-review-schema-allowlist-v1"&&eq(m.allow.allowed,["p196-independent-source-api-review-v1"]));
 for(let i=0;i<s.targets.length;i++){
   const t=s.targets[i],x=input.targets[i],r=JSON.parse(x.review_text),name=t.module.split(".").at(-1),p=t.endpoints;
   const source=m.files[t.source_path.slice(input.prefix.length+1)],audit=m.files[t.audit_path.slice(input.prefix.length+1)],review=m.files[t.original_source_review.local_file];
   endpoints+=p.length;
   ok(name+"/literal complete supplier files",source===x.source_text&&audit===x.audit_text&&review===x.review_text);
   for(const [role,body] of [["source",source],["audit",audit]]){
     const h=H(body);ok(name+"/"+role+" exact pins",h.bytes===t[role+"_bytes"]&&h.sha256===t[role+"_sha256"]&&h.git_blob===t[role+"_git_blob"]);
     const aliases=(role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"]).filter(k=>k in r).map(k=>r[k]);if(r[role].commit)aliases.push(r[role].commit);
     ok(name+"/"+role+" genuine aliases",aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"])&&r[role].path===t[role+"_origin_path"]&&r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]&&["git_blob","git_blob_sha1"].filter(k=>k in r[role]).every(k=>r[role][k]===t[role+"_git_blob"]));
   }
   const rh=H(review);ok(name+"/actual genuine address",t.original_source_review.commit===x.review_commit&&t.original_source_review.path===x.review_path&&rh.bytes===t.original_source_review.bytes&&rh.sha256===t.original_source_review.sha256&&rh.git_blob===t.original_source_review.git_blob);
   ok(name+"/source-only genuine status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&eq(r.blockers,[])&&r.schema===t.source_review_schema&&r.module===t.module&&eq(r.endpoints,p));
   ok(name+"/reviewed source identity",r.reviewed_commit===t.source_origin_commit&&r.reviewed_commit===t.review_snapshot_commit&&eq(t.review_snapshot_files,{}));
   const publics=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.matchAll(/^example\b/gm)];
   ok(name+"/exact public and audit counts",eq(publics.map(a=>t.module+"."+a[1]),p)&&examples.length===p.length);
   let types=true,raw=true,arity=true;
   for(let j=0;j<p.length;j++){
     const a=publics[j],b=examples[j],rawP=source.slice(a.index+a[0].length,source.indexOf(":=",a.index+a[0].length)),rawA=audit.slice(b.index+b[0].length,audit.indexOf(":=",b.index+b[0].length)),e=p[j];
     types=types&&rawP.trim()===rawA.trim()&&r.full_public_types[e]===rawP.trim()&&r.full_expanded_types[e]===rawA.trim()&&m.inventory.modules[i].full_public_types[e]===rawP.trim()&&m.inventory.modules[i].full_expanded_types[e]===rawA.trim();
     for(const [key,value]of [["raw_public_types",rawP],["raw_expanded_types",rawA]])if(key in r)raw=raw&&r[key][e]===value&&m.inventory.modules[i][key][e]===value;
     const vec=typeof r.argument_order[e]==="string"?r.argument_order[e].trim().split(/\s+/):r.argument_order[e];arity=arity&&eq(vec,t.argument_order[e])&&vec.length===t.explicit_argument_counts[e]&&r.explicit_argument_counts[e]===vec.length;
   }
   ok(name+"/complete public expanded and inventory types",types);ok(name+"/all declared raw type aliases",raw);ok(name+"/exact caller vectors and counts",arity);
   const importedForm=m.allow.explicit_imported_types_representation_per_module[t.module];ok(name+"/imported type representation",importedForm==="exact-count"?r.explicit_imported_types===p.length:r.explicit_imported_types===true&&r.full_type_count===p.length);
   ok(name+"/all axiom declarations",eq(t.source_axiom_resolved_endpoints,p)&&eq(t.audit_axiom_commands,p));
   const imports=(source.match(/^import .+$/gm)||[]).map(x=>x.slice(7));ok(name+"/literal direct imports",eq(imports,t.imports));ok(name+"/strict topological direct imports",imports.filter(n=>n.startsWith("P196.")).every(n=>seen.has(n)));
   for(const n of imports)if(!order.includes(n))external.add(n);seen.add(t.module);
   ok(name+"/current allowlist maps",m.allow.per_module[t.module]===r.schema&&m.allow.reviewed_snapshot_commit_per_module[t.module]===r.reviewed_commit&&m.allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed");
 }
 ok("nineteen endpoint sum",endpoints===19);
 ok("separate accepted3 not imported",s.current_fixed_eight_basis.separately_accepted_unimported_modules.every(n=>!seen.has(n)&&!external.has(n)));
 ok("all740 inherited cache entries literal",eq(manifest.entries.slice(0,740),oldManifest.entries));
 ok("all191 inherited origin metadata literal",Object.keys(oldManifest.original_api_commits).length===191&&Object.entries(oldManifest.original_api_commits).every(([k,v])=>eq(v,manifest.original_api_commits[k])));
 ok("exact757 current ordinary origin inventory",manifest.entries.length===757&&Object.keys(manifest.original_api_commits).length===203&&manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===63&&input.cache.new_entries.length===17);
 const addresses=new Map(manifest.entries.map(e=>[e.original_commit+":"+e.original_path,e]));ok("all24 target source audit genuine bindings",m.origins.length===24&&m.origins.every(o=>{const e=addresses.get(o.commit+":"+o.path);return e&&e.content_kind!=="opaque_binary"&&e.expected.bytes===o.bytes&&e.expected.sha256===o.sha256&&e.expected.git_blob_sha1===o.git_blob;}));
 ok("single reversible cache count line",input.cache.program.replace(input.cache.program_frame.new,input.cache.program_frame.old)===input.baseline.cache_program);
 return {schema:"p196-next-eight-current-data-author-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,selected_modules:order,selected_endpoints:endpoints,external_imports:[...external],new_native_stages:24,old_provider_count:141,qualification:"Current source-data preparation checks only. No Lean, native, accepted proof replay, original, parser, archive, opaque body or ref action.",native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={check};
