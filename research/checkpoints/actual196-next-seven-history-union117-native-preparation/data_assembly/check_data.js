function checkData(F,H,P){
 const checks=[],sort=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(sort):Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]))):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name)},J=n=>JSON.parse(F[n]),t=J("RUNTIME_TARGETS.json").targets,s=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),types=J("FULL_TYPE_INVENTORY.json"),cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=J("@baseline_cache"),u=J("PROVIDER_UNION117.json"),base=J("PROVIDER_UNION114.json"),project=J("PROJECT_CLOSURE.json");
 const arr=(x,ends)=>Array.isArray(x)?x:ends.map(n=>x[n]);
 ck("fixed seven eleven",t.length===7&&t.reduce((n,x)=>n+x.endpoints.length,0)===11&&types.new_module_count===7&&types.new_endpoint_count===11);
 ck("literal114 prefix",eq(u.providers.slice(0,114),base.providers)&&u.providers.length===117&&u.source_object_files===234);
 ck("exact project124",project.old_module_count===117&&project.new_module_count===7&&project.new_endpoint_count===11&&project.new_native_stages===21&&project.project_order.length===124);
 const seen=new Set();for(const row of [...u.providers,...t]){ck("dependency order "+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x))&&!seen.has(row.module));seen.add(row.module)}
 ck("fixed module list",eq(project.project_order,u.order.concat(t.map(x=>x.module))));
 ck("exact schema selection",eq(s.allowed,["p196-independent-source-api-review-v1","p196-root95-oldest-forward-r1-genuine-review-v1"])&&Object.keys(s.per_module).length===7);
 const entries=new Map(cache.entries.map(e=>[e.original_commit+"\n"+e.original_path,e]));
 for(let i=0;i<t.length;i++){
  const x=t[i],body=F[x.source_path.slice(P.length+1)],audit=F[x.audit_path.slice(P.length+1)],r=J(x.original_source_review.local_file),ends=x.endpoints;
  for(const [role,text]of[["source",body],["audit",audit]]){
   ck(role+" complete bytes "+x.module,eq(H(text),{bytes:x[role+"_bytes"],sha256:x[role+"_sha256"],git_blob:x[role+"_git_blob"]}));
   const aliases=(role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"]).filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);if(r[role].commit)aliases.push(r[role].commit);
   ck(role+" all origin aliases "+x.module,aliases.length>0&&aliases.every(v=>v===x[role+"_origin_commit"]));
   ck(role+" exact report file "+x.module,r[role].path===x[role+"_origin_path"]&&r[role].bytes===x[role+"_bytes"]&&r[role].sha256===x[role+"_sha256"]);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(r[role],k)).map(k=>r[role][k]);ck(role+" all Git aliases "+x.module,blobs.length>0&&blobs.every(v=>v===x[role+"_git_blob"]));
   const e=entries.get(x[role+"_origin_commit"]+"\n"+x[role+"_origin_path"]);ck(role+" exact cache address "+x.module,!!e&&e.expected.bytes===x[role+"_bytes"]&&e.expected.sha256===x[role+"_sha256"]&&e.expected.git_blob_sha1===x[role+"_git_blob"]);
  }
  ck("selected genuine "+x.module,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&r.module===x.module&&eq(r.endpoints,ends)&&r.schema===x.source_review_schema&&r.schema===s.per_module[x.module]);
  ck("reviewed snapshot "+x.module,s.reviewed_snapshot_commit_per_module[x.module]===x.review_snapshot_commit&&(x.review_snapshot_commit===null?!Object.hasOwn(r,"reviewed_commit"):r.reviewed_commit===x.review_snapshot_commit));
  if(x.review_snapshot_commit!==null&&x.review_snapshot_commit!==x.source_origin_commit)ck("both snapshot files "+x.module,eq(Object.keys(x.review_snapshot_files),["source","audit"]));
  for(const[role,origin]of Object.entries(x.review_snapshot_files)){
   const e=entries.get(origin.commit+"\n"+origin.path);ck("whole identity at reviewed snapshot "+x.module+" "+role,origin.commit===x.review_snapshot_commit&&origin.path===x[role+"_origin_path"]&&eq({bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob},{bytes:x[role+"_bytes"],sha256:x[role+"_sha256"],git_blob:x[role+"_git_blob"]})&&!!e&&e.expected.git_blob_sha1===origin.git_blob&&e.expected.bytes===origin.bytes&&e.expected.sha256===origin.sha256);
  }
  const pubs={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pubs[x.module+"."+m[1]]=body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length));
  const examples=[...audit.matchAll(/^example\b/gm)],exp=Object.fromEntries(ends.map((n,i)=>[n,audit.slice(examples[i].index+examples[i][0].length,audit.indexOf(":=",examples[i].index+examples[i][0].length))]));
  ck("full imported type inventory "+x.module,eq(Object.keys(pubs),ends)&&examples.length===ends.length&&ends.every(n=>pubs[n].trim()===exp[n].trim()));
  ck("complete current inventory "+x.module,eq(types.modules[i].endpoints,ends)&&eq(types.modules[i].full_public_types,Object.fromEntries(ends.map(n=>[n,pubs[n].trim()])))&&eq(types.modules[i].full_expanded_types,Object.fromEntries(ends.map(n=>[n,exp[n].trim()]))));
  if(r.schema==="p196-independent-source-api-review-v1"){
   ck("standard full review "+x.module,eq(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
   const raw=x.source_review_representation==="standard-ordered-arrays-raw";ck("selected public representation "+x.module,eq(arr(r.full_public_types,ends),ends.map(n=>raw?pubs[n]:pubs[n].trim()))&&eq(arr(r.full_expanded_types,ends),ends.map(n=>raw?exp[n]:exp[n].trim())));
  }else ck("custom full review "+x.module,x.source_review_representation==="root95-ordered-raw-arrays"&&r.full_type_count===1&&r.checks_passed===100&&eq(r.raw_public_types,ends.map(n=>pubs[n]))&&eq(r.raw_expanded_types,ends.map(n=>exp[n])));
  for(const[k,expected]of[["raw_public_types",ends.map(n=>pubs[n])],["raw_expanded_types",ends.map(n=>exp[n])]])if(Object.hasOwn(r,k))ck("all raw aliases "+x.module+" "+k,eq(arr(r[k],ends),expected));
  const form=s.explicit_imported_types_representation_per_module[x.module];ck("imported type representation "+x.module,form==="exact-count"?Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===ends.length:form==="true-flag-with-explicit-full-count"?r.explicit_imported_types===true&&r.full_type_count===ends.length:form==="absent-with-full-type-count"&&!Object.hasOwn(r,"explicit_imported_types")&&r.full_type_count===ends.length);
  const sourceCmd=[...body.matchAll(/^#print axioms (.+)$/gm)],auditCmd=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),start=body.indexOf("namespace "+x.module+"\n"),end=body.lastIndexOf("end "+x.module);
  ck("exact axiom commands "+x.module,sourceCmd.length===ends.length&&eq(sourceCmd.map(m=>m[1]),x.source_axiom_commands)&&eq(auditCmd,ends)&&sourceCmd.every((m,j)=>m[1]===ends[j]||(/^[A-Za-z_][A-Za-z0-9_]*$/.test(m[1])&&start<m.index&&m.index<end&&x.module+"."+m[1]===ends[j])));
 }
 const oldProjection=cache.entries.filter(e=>oldCache.entries.some(x=>x.original_commit===e.original_commit&&x.original_path===e.original_path)).map(e=>({...e,cache_path:oldCache.cache_prefix+"/"+e.original_commit+"/"+e.original_path}));
 const key=e=>e.original_commit+"\n"+e.original_path,ordered=a=>[...a].sort((a,b)=>key(a).localeCompare(key(b)));
 ck("346 old mappings literal except prefix",eq(ordered(oldProjection),ordered(oldCache.entries)));
 ck("384/67/39 exact manifest",cache.entries.length===384&&Object.keys(cache.original_api_commits).length===67&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===39&&entries.size===384);
 const oldKeys=new Set(oldCache.entries.map(key));for(const e of cache.entries.filter(e=>!oldKeys.has(key(e)))){
  let tree=cache.original_api_commits[e.original_commit].tree.sha,ok=e.original_root_tree===tree;const seg=e.original_path.split("/");
  ok=ok&&seg.length===e.original_path_chain.length;for(let i=0;i<seg.length;i++){const a=e.original_path_chain[i];ok=ok&&a.parent_tree_sha===tree&&a.path===seg[i];if(i+1<seg.length){ok=ok&&a.mode==="040000"&&a.type==="tree";tree=a.sha}else ok=ok&&a.mode==="100644"&&a.type==="blob"&&a.sha===e.expected.git_blob_sha1&&a.size===e.expected.bytes}
  ck("new exact original path "+key(e),ok&&e.cache_path===P+"/origin-cache/"+e.original_commit+"/"+e.original_path);
 }
 ck("all existing origins literal",Object.entries(oldCache.original_api_commits).every(([k,v])=>eq(cache.original_api_commits[k],v)));
 return{schema:"p196-next7-source-data-checks-v1",checks_passed:checks.length,checks_failed:0,checks,original_requests:0,native_processes:0,opaque_body_reads:0,ref_mutations:0};
}
