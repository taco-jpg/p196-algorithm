"use strict";
function checkSelectedSources(input,H,U){
 const checks=[],eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b));
 const check=(id,pass)=>checks.push({id,pass:Boolean(pass)});
 const files=input.files,authority=JSON.parse(files["TARGET_AUTHORITY_BINDINGS.json"]),inventory=JSON.parse(files["FULL_TYPE_INVENTORY.json"]),project=JSON.parse(files["PROJECT_CLOSURE.json"]),allow=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),union=JSON.parse(input.baseline_union);
 const targets=authority.targets,modules=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
 check("scope.three-modules-fourteen-endpoints-nine-stages",targets.length===3&&endpoints.length===14&&authority.new_module_count===3&&authority.new_endpoint_count===14&&authority.new_native_stages===9);
 check("scope.current124-retained",authority.current_retained_provider_count===124&&union.provider_count===124&&union.source_object_files===248&&union.providers.length===124);
 check("scope.no-task33-selection",!modules.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 check("source-allowlist.literal-adapter-schema",allow.schema==="p196-next-two-source-review-schema-allowlist-v1"&&input.source_review_contract.includes('schemas["schema"] == "p196-next-two-source-review-schema-allowlist-v1"'));
 check("source-allowlist.exact-standard-schema",eq(allow.allowed,["p196-independent-source-api-review-v1"]));
 check("source-allowlist.exact-module-sets",["per_module","representation_per_module","reviewed_snapshot_commit_per_module","explicit_imported_types_representation_per_module"].every(k=>eq(Object.keys(allow[k]).sort(),[...modules].sort())));
 check("inventory.exact-module-order",eq(inventory.modules.map(x=>x.module),modules)&&inventory.new_module_count===3&&inventory.new_endpoint_count===14);
 const expectedRaw=[[197,147,211,165,1125],[1906],[198,212,181,197,222,223,1073,3981]];
 const expectedCallers=[[7,6,8,7,8],[11],[7,8,7,8,9,9,9,9]];
 for(let i=0;i<targets.length;i++){
  const t=targets[i],id="target"+(i+1),prefix=input.prefix+"/",source=files[t.source_path.slice(prefix.length)],audit=files[t.audit_path.slice(prefix.length)],reviewText=files[t.original_source_review.local_file],r=JSON.parse(reviewText),row=inventory.modules[i],api=U.extractNative119(source,audit,t.module);
  check(id+".ordinary-source-complete",source===input.external["task"+[19,26,42][i]+"_source"]);
  check(id+".ordinary-audit-complete",audit===input.external["task"+[19,26,42][i]+"_audit"]);
  check(id+".ordinary-genuine-complete",reviewText===input.external["task"+[19,26,42][i]+"_review"]);
  for(const role of ["source","audit"]){
   const body=role==="source"?source:audit,p=H(body),entry=r[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);
   if(Object.hasOwn(entry,"commit"))values.push(entry.commit);
   check(id+"."+role+".target-pin",["bytes","sha256","git_blob"].every(k=>t[role+"_"+k]===p[k]));
   check(id+"."+role+".strict-origin-aliases",values.length>0&&values.every(v=>typeof v==="string"&&v===t[role+"_origin_commit"]));
   check(id+"."+role+".strict-path-and-size",entry.path===t[role+"_origin_path"]&&entry.bytes===p.bytes&&entry.sha256===p.sha256);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(entry,k)).map(k=>entry[k]);
   check(id+"."+role+".all-git-aliases",blobs.length>0&&blobs.every(x=>x===p.git_blob));
  }
  check(id+".genuine-pin",["bytes","sha256","git_blob"].every(k=>t.original_source_review[k]===H(reviewText)[k]));
  check(id+".standard-current-status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check(id+".reviewed-current-source",r.reviewed_commit===t.review_snapshot_commit&&t.review_snapshot_commit===t.source_origin_commit&&eq(t.review_snapshot_files,{}));
  check(id+".uncompiled-literal-source",t.source_or_audit_edited===false&&t.native_status==="SOURCE_REVIEWED_UNCOMPILED");
  check(id+".exact-public-set",eq(api.public_names,t.endpoints)&&eq(row.endpoints,t.endpoints));
  check(id+".numeric-imported-types",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===api.example_count&&api.example_count===t.endpoints.length);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
   check(id+"."+key+".genuine",eq(api[key],r[key]));
   check(id+"."+key+".inventory",eq(api[key],row[key]));
  }
  check(id+".full-public-audit-equality",eq(api.full_public_types,api.full_expanded_types));
  check(id+".raw-public-audit-equality",eq(api.raw_public_types,api.raw_expanded_types));
  check(id+".raw-length-vector",eq(t.endpoints.map(e=>H(api.raw_public_types[e]).bytes),expectedRaw[i]));
  check(id+".caller-count-vector",eq(t.endpoints.map(e=>api.explicit_argument_counts[e]),expectedCallers[i]));
  for(const e of t.endpoints){
   check(id+".caller."+e,api.calls[e].endpoint===e&&eq(api.calls[e].args,api.argument_order[e])&&eq(t.argument_order[e],api.argument_order[e])&&t.explicit_argument_counts[e]===api.explicit_argument_counts[e]&&eq(r.argument_order[e],api.argument_order[e])&&r.explicit_argument_counts[e]===api.explicit_argument_counts[e]);
  }
  const imports=body=>body.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  const prints=body=>[...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check(id+".source-import-order",eq(imports(source),t.imports));
  check(id+".audit-sole-module-import",eq(imports(audit),[t.module]));
  check(id+".complete-source-prints",eq(prints(source),t.source_axiom_commands)&&eq(t.source_axiom_resolved_endpoints,t.endpoints));
  check(id+".complete-audit-prints",eq(prints(audit),t.audit_axiom_commands)&&eq(t.audit_axiom_commands,t.endpoints));
  check(id+".single-namespace",eq([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.module])&&eq([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.module]));
  check(id+".adapter-representation",allow.per_module[t.module]===r.schema&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&allow.reviewed_snapshot_commit_per_module[t.module]===t.source_origin_commit);
  check(id+".known-Std-tactic-compatibility",!/(?:^|\s)(?:by_contra|norm_num)(?:\s|$)/m.test(source));
 }
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 check("project.current-counts",project.old_module_count===124&&project.new_module_count===3&&project.new_endpoint_count===14&&project.new_native_stages===9);
 check("project.old-order",eq(project.old_modules.map(x=>x.module),union.order));
 check("project.new-selected-projection",eq(project.new_modules,targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]])))));
 for(let i=0;i<124;i++)check("project.literal-seven-field-row."+i,eq(project.old_modules[i],Object.fromEntries(fields.map(k=>[k,union.providers[i][k]]))));
 check("project.complete-order",eq(project.project_order,[...union.order,...modules])&&new Set(project.project_order).size===127);
 const seen=new Set();let edgeCount=0;
 for(const n of [...project.old_modules,...project.new_modules]){
  const deps=n.imports.filter(x=>x.startsWith("P196."));edgeCount+=deps.length;
  check("project.edges."+n.module,eq(project.project_edges[n.module],deps)&&deps.every(x=>seen.has(x)));
  seen.add(n.module);
 }
 check("project.127-nodes-244-project-edges",seen.size===127&&edgeCount===244);
 check("project.no-unselected-dependencies",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 check("project.no-task33-dependency",targets.every(t=>!t.imports.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction")));
 const state=JSON.parse(files["PREPARATION_STATE.json"]);
 check("boundary.source-only",state.activation_ready===false&&state.current_retained_providers===124&&state.new_modules===3&&state.new_endpoints===14&&state.new_native_stages===9);
 check("boundary.no-actions",["original_requests","original_parser_invocations","artifact_requests","opaque_body_reads","native_processes","accepted_proof_processes","ref_mutations"].every(k=>state[k]===0));
 return {schema:"p196-nongrowing-return-chain-source-author-checks-v1",source_core:input.source_core,scope:"SOURCE_API_AND_SELECTED124_CLOSURE_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,current_runtime_approval:false,original_requests:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkSelectedSources};
