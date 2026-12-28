
function checkCurrentAPIs(F, origins, H, B) {
 const checks=[]; const ck=(name,ok)=>{checks.push({name,ok:!!ok}); if(!ok)throw Error(name);};
 const scope=JSON.parse(F["scope.json"]), types=JSON.parse(F["FULL_TYPE_INVENTORY.json"]), authorities=JSON.parse(F["TARGET_AUTHORITY_BINDINGS.json"]), schemas=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]), extracted={};
 const ordered=(x,names)=>Array.isArray(x)?x:names.map(n=>x[n]);
 ck("authority complete target descriptors",same(authorities.targets,scope.targets));
 ck("authority complete type inventory",same(authorities.full_type_inventory,types));
 ck("only current standard genuine schema selected",schemas.schema==="p196-next-three-source-review-schema-allowlist-v1"&&same(schemas.allowed,["p196-independent-source-api-review-v1"]));
 ck("three current source reviews remain native-pending",authorities.new_module_count===3&&authorities.new_endpoint_count===14&&authorities.new_native_stages===9&&authorities.new_targets_exclude_task33===true);
 for(const t of scope.targets){
  const label=t.module, source=F[t.source_path.slice(B.prefix.length+1)], audit=F[t.audit_path.slice(B.prefix.length+1)], reviewText=F[t.original_source_review.local_file], r=JSON.parse(reviewText), ex=extractNative119(source,audit,t.module);
  extracted[t.module]=ex;
  for(const role of ["source","audit","genuine"]){const q=origins[t.module+":"+role],body=role==="source"?source:role==="audit"?audit:reviewText;ck(label+" "+role+" original full bytes",q.content===body&&same(H(body),q.hash));}
  ck(label+" exact public endpoint order",same(ex.public_names,t.endpoints));
  ck(label+" exact imported example count",ex.example_count===t.endpoints.length&&t.explicit_imported_types===ex.example_count);
  ck(label+" exact direct source imports",same([...source.matchAll(/^import ([^\s]+)\s*$/gm)].map(m=>m[1]),t.imports));
  ck(label+" exact sole audit import",same([...audit.matchAll(/^import ([^\s]+)\s*$/gm)].map(m=>m[1]),[t.module]));
  ck(label+" complete source/audit equality",same(ex.full_public_types,ex.full_expanded_types));
  ck(label+" complete raw source/audit equality",same(ex.raw_public_types,ex.raw_expanded_types));
  ck(label+" current source schema/status",r.schema==="p196-independent-source-api-review-v1"&&r.schema===t.source_review_schema&&schemas.per_module[t.module]===r.schema&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&same(r.blockers,[]));
  ck(label+" exact reviewed snapshot",r.reviewed_commit===t.review_snapshot_commit&&r.reviewed_commit===schemas.reviewed_snapshot_commit_per_module[t.module]&&t.review_snapshot_commit===t.source_origin_commit&&same(t.review_snapshot_files,{}));
  ck(label+" exact representation",t.source_review_representation==="standard-endpoint-maps-trimmed"&&schemas.representation_per_module[t.module]===t.source_review_representation);
  ck(label+" genuine module/endpoints",r.module===t.module&&same(r.endpoints,t.endpoints));
  ck(label+" imported count is numeric",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===t.endpoints.length&&schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  ck(label+" genuine complete audit assertion",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){
   const entry=r[role],expected=H(role==="source"?source:audit),commit=t[role+"_origin_commit"];
   const aliases=[role+"_origin_commit",role+"_snapshot",role+"_origin"].filter(k=>Object.hasOwn(r,k));
   ck(label+" "+role+" origin aliases supplied",aliases.length>0);
   for(const key of aliases)ck(label+" "+key+" exact string",typeof r[key]==="string"&&r[key]===commit);
   if(Object.hasOwn(entry,"commit"))ck(label+" "+role+" nested commit",entry.commit===commit);
   ck(label+" "+role+" path/bytes/SHA",entry.path===t[role+"_origin_path"]&&entry.bytes===expected.bytes&&entry.sha256===expected.sha256);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(entry,k));
   ck(label+" "+role+" Git aliases supplied",blobs.length>0);
   for(const key of blobs)ck(label+" "+role+" "+key,entry[key]===expected.git_blob&&entry[key]===t[role+"_git_blob"]);
  }
  const inventory=types.modules.find(x=>x.module===t.module);
  ck(label+" inventory endpoint order",same(inventory.endpoints,t.endpoints));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
   ck(label+" inventory "+k,same(inventory[k],ex[k]));
   ck(label+" genuine "+k,same(ordered(r[k],t.endpoints),t.endpoints.map(n=>ex[k][n])));
  }
  for(const k of ["argument_order","explicit_argument_counts"]){
   ck(label+" descriptor "+k,same(t[k],ex[k]));ck(label+" inventory "+k,same(inventory[k],ex[k]));
   const value=ordered(r[k],t.endpoints).map(v=>k==="argument_order"&&typeof v==="string"?v.split(/\s+/):v);
   ck(label+" genuine "+k,same(value,t.endpoints.map(n=>ex[k][n])));
  }
  for(const n of t.endpoints){
   ck(n+" exact full caller",ex.calls[n].endpoint===n&&same(ex.calls[n].args,ex.argument_order[n]));
   ck(n+" numeric full caller count",ex.calls[n].args.length===ex.explicit_argument_counts[n]);
  }
  for(const k of ["full_type_count","full_endpoint_count"])if(Object.hasOwn(r,k))ck(label+" genuine "+k,Number.isInteger(r[k])&&r[k]===t.endpoints.length);
  for(const [role,body]of[["source",source],["audit",audit]]){const commands=[...body.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);ck(label+" "+role+" exact axiom commands",same(commands,t.endpoints)&&same(commands,t[role+"_axiom_commands"]));}
  ck(label+" source/audit not edited",t.source_or_audit_edited===false);
 }
 ck("all14 complete current types",Object.values(extracted).reduce((n,x)=>n+x.public_names.length,0)===14);
 return {schema:"p196-v1-independent-current-api-control-checks-v1",checks_passed:checks.length,checks_failed:0,checks,extracted};
}
