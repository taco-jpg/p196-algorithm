
const checks=[], add=(n,p,d)=>checks.push({name:n,pass:!!p,detail:d});
const N=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
const E=(a,b)=>JSON.stringify(a)===JSON.stringify(b), P=(n,x)=>add(n,E(H.pin(x.body),N(x.pin)));
for(const k of ["base_plan","selected_plan","configuration","accepted_object_index"])P(k,I[k]);
const B=JSON.parse(I.base_plan.body), S=JSON.parse(I.selected_plan.body), C=JSON.parse(I.configuration.body), X=JSON.parse(I.accepted_object_index.body);
add("literal148 base records",Object.keys(B.providers).length===148&&Object.entries(B.providers).every(([m,r])=>E(r,S.providers[m])));
add("five additions, no pending",I.records.length===5&&Object.keys(S.providers).length===153&&Object.keys(S.pending_providers).length===0);
let joins=0;const conflicts=[],allowed=["propext","Classical.choice","Quot.sound"];
for(const r of I.records){
 for(const k of ["source","report","plan"])P(r.module+" "+k,r[k]);
 const a=JSON.parse(r.report.body),p=JSON.parse(r.plan.body),v=S.providers[r.module];
 const imps=[...r.source.body.matchAll(/^import ([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 add(r.module+" identities",E(N(a.target.source),r.source.pin)&&E(N(p.source),r.source.pin)&&E(v.source,r.source.pin)&&E(v.object,N(a.object))&&E(v.imports,imps)&&E(a.target.imports,imps));
 add(r.module+" original acceptance",a.status==="PASSED"&&a.same_object_unchanged&&a.input_files_unchanged&&a.terminal_identity_errors.length===0&&a.provider_compilations===0&&a.provider_replays===0);
 add(r.module+" original gates",E(a.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"])&&a.stages.every(s=>s.status==="passed"&&s.exit_code===0&&!s.wall_timeout));
 add(r.module+" original axiom audits",a.target.endpoints.every(n=>[a.build_axioms[n],a.imported_axioms[n]].every(xs=>Array.isArray(xs)&&xs.every(x=>allowed.includes(x)))));
 add(r.module+" Lean4.19",String(p.runtime.compiler_version).includes("4.19.0"));
 for(const s of a.stages){const x=I.logs[s.log_pin.blob];add(r.module+" "+s.name+" raw log",!!x&&E(H.pin(x.body),N(s.log_pin)));}
 if(r.configuration_row){const x=C.parents.find(x=>x.module===r.module);add(r.module+" transport authority",E(x,r.configuration_row)&&E(N(x.native_authority),r.report.pin)&&E(N(x.object),v.object)&&E(v.object_transport,x.locators.object));}
 else {const x=X.find(x=>x.module===r.module);add(r.module+" transport authority",E(x,r.index_row)&&x.accepted_native===true&&x.proof_repeated===false&&E(N(x.result),r.report.pin)&&E(N(x.object),v.object)&&E(v.object_transport.opaque,x.opaque));}
 for(const [path,pin]of Object.entries(p.input_files)){const k=path.includes("/sources/")?"source":path.includes("/lib/")?"object":null;if(!k)continue;const mark=k==="source"?"/sources/":"/lib/",ext=k==="source"?".lean":".olean";if(!path.endsWith(ext))continue;const m=path.slice(path.indexOf(mark)+mark.length,-ext.length).replaceAll("/",".");if(S.providers[m]&&E(N(S.providers[m][k]),N(pin)))joins++;else conflicts.push({module:m,kind:k,pin});}
}
add("all original input pairs",conflicts.length===0,{joins,conflicts});
for(const [k,x]of Object.entries(I.new_target))P("new "+k,x);
const t=S.targets[0],G=Object.fromEntries([...Object.entries(S.providers).map(([m,r])=>[m,r.imports]),[t.module,t.imports]]);
add("new target literal",S.targets.length===1&&E(t.source,I.new_target.source.pin)&&E(t.audit,I.new_target.full.pin)&&E(t.imported_audit,I.new_target.imported.pin)&&t.full_theorem_count===1&&t.predicate_bodies===0);
add("new proof syntax guard",!/\b(sorry|admit|native_decide|axiom)\b/.test(I.new_target.source.body));
add("exact graph",E(G,S.graph));
const pos=Object.fromEntries(S.topological_order.map((m,i)=>[m,i]));
add("topological closure",S.topological_order.length===154&&new Set(S.topological_order).size===154&&Object.entries(G).every(([m,imps])=>imps.every(x=>G[x]?pos[x]<pos[m]:["Lean","Std"].includes(x))));
const reach=new Set();function walk(m){if(reach.has(m)||!G[m])return;reach.add(m);G[m].forEach(walk);}walk(t.module);
const edges=Object.values(G).reduce((n,x)=>n+x.filter(y=>G[y]).length,0);
add("exact minimum closure",reach.size===153&&edges===233&&E(S.minimal_target_closures[t.module],S.topological_order.filter(x=>reach.has(x))));
add("no new execution",S.native_actions===0&&S.accepted_provider_replays===0&&S.object_acquisitions===0);
return{schema:"p196-root-czero-five-original-provider-qualification-actual-v1",status:checks.every(x=>x.pass)?"PASS_METADATA_ORIGINAL_AUTHORITY_JOIN":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,original_pair_joins:joins,checks,native_actions:0,provider_replays:0,object_acquisitions:0};
