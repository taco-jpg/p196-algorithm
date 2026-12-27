function reviewSourceAndClosure(I,H){
const C=[],a=(name,ok)=>C.push({name,passed:!!ok}),f=I.files,J=p=>JSON.parse(f[p]),pre=I.prefix;
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(x,y)=>stable(x)===stable(y),pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
const S=J("scope.json"),T=J("TARGETS.json"),targets=T.targets,inv=J("FULL_TYPE_INVENTORY.json"),full=J("FULL_PUBLIC_TYPES.json"),K=J("GIT_ORIGIN_CACHE_MANIFEST.json"),map=new Map(K.entries.map(e=>[e.original_commit+"\n"+e.original_path,e]));
const names=["TenEightThirteenIncomingProfile","EighteenEighteenFourWidthFiveObstruction","OneNineTwelveThreePredecessorProfile","FourteenThreeEighteenIncomingObstruction","TenSeventeenFourDiagonalIncomingProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x),accepted="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile";
const resolve=o=>{const e=map.get(o.commit+"\n"+o.path);return !!e&&pin({bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1},o);};
a("fixed_five_selected_order",eq(targets.map(x=>x.module),names)&&eq(S.targets,targets)&&!names.includes(accepted));
a("inactive_scope",S.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
a("fixed_scope_counts",S.new_module_count===5&&S.new_endpoint_count===5&&S.new_native_stages===15&&S.old_module_count===95&&S.provider_union_count===95);
a("zero_original_or_old_proofs",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0));
a("actual_received_ready",S.extra1_restoration_binding_pending===false&&S.extra3_restoration_binding_pending===false&&S.portable_provider_ready_count===95);
a("complete_five_type_inventory",inv.new_module_count===5&&inv.new_endpoint_count===5&&eq(inv.modules.map(x=>x.module),names)&&full.full_type_count===5);
const schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");a("exact_source_schema_allowlist",eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(schemas.per_module).sort(),names.slice().sort()));
for(let i=0;i<targets.length;i++){
const t=targets[i],s=f[t.source_path.slice(pre.length+1)],audit=f[t.audit_path.slice(pre.length+1)],r=JSON.parse(f[t.original_source_review.local_file]);
for(const role of ["source","audit"]){const body=role==="source"?s:audit,o={commit:t[role+"_origin_commit"],path:t[role+"_origin_path"],bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},v=r[role];a(role+"_bytes_and_cache:"+t.module,pin(H(body),o)&&resolve(o));a(role+"_genuine_authority:"+t.module,v.commit===o.commit&&v.path===o.path&&v.bytes===o.bytes&&v.sha256===o.sha256&&v.git_blob_sha1===o.git_blob);}
a("genuine_report_pin:"+t.module,pin(H(f[t.original_source_review.local_file]),t.original_source_review)&&resolve(t.original_source_review));
a("genuine_current_status:"+t.module,r.schema===t.source_review_schema&&schemas.per_module[t.module]===r.schema&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
const pubs={},expanded={};for(const m of s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pubs[t.module+"."+m[1]]=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)).trim();
const ex=[...audit.matchAll(/^example\b/gm)];for(let n=0;n<ex.length;n++)expanded[t.endpoints[n]]=audit.slice(ex[n].index+ex[n][0].length,audit.indexOf(":=",ex[n].index+ex[n][0].length)).trim();
a("complete_public_audit_type:"+t.module,eq(pubs,expanded)&&eq(pubs,r.full_public_types)&&eq(expanded,r.full_expanded_types)&&eq(pubs,inv.modules[i].full_public_types)&&eq(expanded,inv.modules[i].full_expanded_types)&&eq(Object.keys(pubs),t.endpoints));
a("literal_imports:"+t.module,eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
const start=s.indexOf("namespace "+t.module+"\n"),end=s.lastIndexOf("end "+t.module),resolved=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>t.endpoints.includes(m[1])?m[1]:(/^[A-Za-z_]\w*$/.test(m[1])&&m.index>start&&m.index<end?t.module+"."+m[1]:null));
a("exact_axiom_commands:"+t.module,eq(resolved,t.endpoints)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
}
const U=J("PROVIDER_UNION95.json"),V=J("PROVIDER_UNION94.json"),B=J("PROVIDER_UNION.json"),P=J("PROJECT_CLOSURE.json");
a("literal91_then94_then95",B.provider_count===91&&V.provider_count===94&&U.provider_count===95&&U.source_object_files===190&&eq(V.providers.slice(0,91),B.providers)&&eq(U.providers.slice(0,94),V.providers)&&eq(U.order,V.order.concat([accepted])));
a("exact_old94_plus_only174",U.providers[94].module===accepted&&U.providers[94].restoration==="received_git1"&&U.providers[94].accepted_key===null&&U.providers[94].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
a("project_counts_and_order",P.old_module_count===95&&P.new_module_count===5&&P.new_endpoint_count===5&&P.new_native_stages===15&&eq(P.project_order,U.order.concat(names)));
const seen=new Set();let dag=true;for(const n of P.old_modules.concat(P.new_modules)){const deps=n.imports.filter(x=>x.startsWith("P196."));dag=dag&&eq(P.project_edges[n.module],deps)&&deps.every(x=>seen.has(x));seen.add(n.module);}
a("closed100_node_import_DAG",dag&&seen.size===100&&P.unselected_dependencies.length===0&&P.native_reexecution_of_old===0);
return C;
}