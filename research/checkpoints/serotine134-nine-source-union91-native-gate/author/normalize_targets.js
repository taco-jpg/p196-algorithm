function normalizeTargets(input, hash) {
  const checks=[], targets=[], inventory=[], files={};
  function check(name,pass){checks.push({name,pass});if(!pass)throw Error(name);}
  for(let i=0;i<input.items.length;i++){
    const item=input.items[i], id=item.id, r=JSON.parse(item.review), source=item.source, audit=item.audit;
    const module=r.module, name=module.split(".").at(-1), sp=hash(source), ap=hash(audit);
    check(id+":source full pin",["bytes","sha256"].every(k=>sp[k]===r.source[k])&&sp.git_blob===r.source.git_blob_sha1);
    check(id+":audit full pin",["bytes","sha256"].every(k=>ap[k]===r.audit[k])&&ap.git_blob===r.audit.git_blob_sha1);
    const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    const ax=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    const aax=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    const rawPublic={};
    for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))
      rawPublic[module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length));
    const examples=[...audit.matchAll(/^example\b/gm)], rawExpanded={};
    for(let j=0;j<examples.length;j++){const m=examples[j];rawExpanded[r.endpoints[j]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length));}
    const fullPublic=Object.fromEntries(Object.entries(rawPublic).map(([k,v])=>[k,v.trim()]));
    const fullExpanded=Object.fromEntries(Object.entries(rawExpanded).map(([k,v])=>[k,v.trim()]));
    const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
    check(id+":review schema",r.schema==="p196-independent-source-api-review-v1");
    check(id+":review status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
    check(id+":review identity",r.reviewed_commit===r.source.commit&&r.source.commit===r.audit.commit);
    check(id+":no blockers",r.blockers.length===0&&r.checks_failed===0);
    check(id+":module order",module===input.modules[i]);
    check(id+":full endpoint set",equal(Object.keys(fullPublic),r.endpoints)&&r.endpoints.length===1);
    check(id+":literal raw audit",equal(rawPublic,rawExpanded));
    check(id+":complete trimmed type",equal(fullPublic,fullExpanded));
    check(id+":genuine public map",equal(fullPublic,r.full_public_types));
    check(id+":genuine expanded map",equal(fullExpanded,r.full_expanded_types));
    check(id+":one standalone example",examples.length===1);
    check(id+":audit import",equal([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
    check(id+":source namespace",equal([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[module])&&equal([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[module]));
    check(id+":source axioms",equal(ax.map(x=>x.includes(".")?x:module+"."+x),r.endpoints));
    check(id+":audit axioms",equal(aax,r.endpoints));
    check(id+":strict source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
    check(id+":strict audit execution",!/^set_option (autoImplicit|Elab\.async) true$/m.test(audit)&&input.strict_flags_unchanged===true);
    check(id+":literal source evidence",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    const localReview="reviews/"+name+".COMBINED_REVIEW.json";
    targets.push({module,endpoints:r.endpoints,
      source_origin_commit:r.source.commit,source_origin_path:r.source.path,source_path:input.prefix+"/sources/"+name+".lean.txt",
      source_bytes:sp.bytes,source_sha256:sp.sha256,source_git_blob:sp.git_blob,
      audit_origin_commit:r.audit.commit,audit_origin_path:r.audit.path,audit_path:input.prefix+"/sources/ImportedAudit"+(i+1)+".lean.txt",
      audit_bytes:ap.bytes,audit_sha256:ap.sha256,audit_git_blob:ap.git_blob,
      imports,source_axiom_commands:ax,audit_axiom_commands:aax,source_axiom_namespace:module,
      source_axiom_resolved_endpoints:r.endpoints,explicit_imported_types:1,
      original_source_review:{commit:item.review_origin.commit,path:item.review_origin.path,
        bytes:item.review_origin.bytes,sha256:item.review_origin.sha256,git_blob:item.review_origin.git_blob,local_file:localReview},
      source_or_audit_edited:false});
    inventory.push({module,endpoints:r.endpoints,full_public_types:fullPublic,full_expanded_types:fullExpanded,
      raw_public_types:rawPublic,raw_expanded_types:rawExpanded});
    files["sources/"+name+".lean.txt"]=source;
    files["sources/ImportedAudit"+(i+1)+".lean.txt"]=audit;
    files[localReview]=item.review;
  }
  check("fixed nine modules",targets.length===9&&new Set(targets.map(t=>t.module)).size===9);
  check("full nine endpoints",targets.flatMap(t=>t.endpoints).length===9);
  const seen=new Set(input.provider_order);let ordered=true;
  for(const target of targets){ordered=ordered&&target.imports.every(m=>m==="Std"||seen.has(m));seen.add(target.module);}
  check("all ordered direct imports",ordered&&seen.size===100);
  return {targets,inventory,files,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
