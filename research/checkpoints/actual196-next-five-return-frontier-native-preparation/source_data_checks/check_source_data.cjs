"use strict";
function checkFiveSourceData(F,A,B,union,H,extract,prefix){
 const checks=[],ok=(id,value)=>checks.push({id,pass:!!value}),equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const targets=JSON.parse(F["TARGET_AUTHORITY_BINDINGS.json"]).targets,inv=JSON.parse(F["FULL_TYPE_INVENTORY.json"]),project=JSON.parse(F["PROJECT_CLOSURE.json"]),state=JSON.parse(F["PREPARATION_STATE.json"]),subset=JSON.parse(F["SELECTED_RETAINED_SUBSET.json"]);
 const q=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ok("fixed-five-twelve-fifteen",targets.length===5&&targets.reduce((n,t)=>n+t.endpoints.length,0)===12&&state.new_modules===5&&state.new_endpoints===12&&state.new_native_stages===15);
 ok("explicitly-unarmed",state.activation_ready===false&&state.executable_controller_present===false&&state.workflow_candidate_present===false&&state.cache_binding_pending===true&&state.current_control_reviews===null&&state.scope_freeze===null);
 ok("literal124-subset",state.selected_retained_providers===124&&state.provider_append_required===false&&state.active_current3_acceptance_assumed===false&&subset.provider_union_pin.git_blob===H(union).git_blob);
 const u=JSON.parse(union);ok("union124",u.provider_count===124&&u.providers.length===124&&project.old_modules.length===124);
 for(let i=0;i<124;i++)ok("projection."+i,equal(project.old_modules[i],Object.fromEntries(q.map(k=>[k,u.providers[i][k]]))));
 ok("five-source-order",equal(targets.map(t=>t.module),A.order)&&equal(project.new_modules,targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 let pending=0;
 for(let i=0;i<5;i++){
  const t=targets[i],expected=A.modules[i],bound=B.source_bindings[i],n=t.module.split(".").at(-1),source=F["sources/"+n+".lean.txt"],audit=F["sources/ImportedAudit"+(i+1)+".lean.txt"],a=extract(source,audit,t.module),types=inv.modules[i],sp=H(source),ap=H(audit);
  ok(n+".source-pin",sp.bytes===t.source_bytes&&sp.sha256===t.source_sha256&&sp.git_blob===t.source_git_blob&&sp.git_blob===bound.source.git_blob);
  ok(n+".audit-pin",ap.bytes===t.audit_bytes&&ap.sha256===t.audit_sha256&&ap.git_blob===t.audit_git_blob&&ap.git_blob===bound.audit.git_blob);
  ok(n+".origin-source",t.source_origin_commit===bound.source.commit&&t.source_origin_path===bound.source.path&&t.source_path===prefix+"/sources/"+n+".lean.txt");
  ok(n+".origin-audit",t.audit_origin_commit===bound.audit.commit&&t.audit_origin_path===bound.audit.path&&t.audit_path===prefix+"/sources/ImportedAudit"+(i+1)+".lean.txt");
  ok(n+".imports",equal(t.imports,source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))&&equal(t.imports,expected.imports));
  ok(n+".endpoints",equal(t.endpoints,a.public_names)&&equal(t.source_axiom_resolved_endpoints,a.public_names)&&t.explicit_imported_types===a.public_names.length);
  ok(n+".source-prints",equal(t.source_axiom_commands,source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14))));
  ok(n+".audit-prints",equal(t.audit_axiom_commands,audit.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14))));
  for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok(n+"."+k,equal(types[k],a[k])&&equal(types[k],expected[k]));
  if(expected.changed){pending++;ok(n+".no-invented-genuine",t.original_source_review===null&&t.source_review_schema===null&&t.source_review_final===null&&t.review_snapshot_commit===null&&t.native_status==="CURRENT_SOURCE_GENUINE_PENDING");}
  else {const r=t.original_source_review,body=F[r.local_file],review=JSON.parse(body),rp=H(body);ok(n+".literal-genuine",r.commit===expected.current_genuine.commit&&r.path===expected.current_genuine.path&&rp.git_blob===r.git_blob&&rp.sha256===r.sha256&&rp.bytes===r.bytes);ok(n+".reviewed-source",review.reviewed_commit===t.source_origin_commit&&review.source_origin===t.source_origin_commit&&review.source.path===t.source_origin_path&&review.audit_origin===t.audit_origin_commit&&review.audit.path===t.audit_origin_path);ok(n+".genuine-final",/^[0-9a-f]{40}$/.test(t.source_review_final));for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok(n+".genuine-"+k,equal(review[k],a[k]));}
 }
 ok("three-genuine-holds",pending===3&&state.current_source_genuine_pending.length===3);
 let seen=new Set(),edges=0;for(const row of [...project.old_modules,...project.new_modules]){const deps=row.imports.filter(n=>n.startsWith("P196."));ok("adjacency."+row.module,equal(project.project_edges[row.module],deps)&&deps.every(d=>seen.has(d)));seen.add(row.module);edges+=deps.length;}
 ok("graph129-251",seen.size===129&&edges===251&&subset.project_nodes===129&&subset.project_edges===251&&project.project_order.length===129&&equal(project.project_order,[...project.old_modules,...project.new_modules].map(x=>x.module)));
 ok("no-executable-payload",!Object.keys(F).some(n=>/\.py$|\.ya?ml(?:\.txt)?$|^origin-cache\//.test(n)));
 return {schema:"p196-five-return-frontier-source-data-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Only source/data preservation and exact closure checks; current genuine bindings and executable preparation remain pending."};
}
module.exports={checkFiveSourceData};
