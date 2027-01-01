module.exports = function(I,H,R){
const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const M=I.manifest,P=I.plan,nodes=new Map(M.providers.map(p=>[p.module,p]));
check("immutable runner",H(I.runner).git_blob==="ec5b696b9d9e0b2dff76a0baf938012e611d30d9");
check("immutable workflow",H(I.workflow).git_blob==="87274238007fd571d9dca766c43758140eb8279a");
check("immutable exporter",H(I.exporter).git_blob==="082f96084286949d68ec98c85b9a384097f9262c");
check("literal runtime",eq(M.runtime,I.baseline.runtime));
check("literal resource limits",eq(M.limits,I.baseline.limits));
check("original provider no-build/no-replay",M.accepted_provider_builds===0&&M.accepted_provider_replays===0&&P.accepted_provider_builds===0&&P.accepted_provider_replays===0);
check("only new targets",M.targets.length>=1&&M.targets.length<=2&&M.targets.every(t=>!nodes.has(t.module))&&M.prior_accepted_targets_selected_again.length===0);
check("literal provider union",eq(M.providers,I.providers));
const supplierIdentity=p=>({module:p.module,source:pin(p.source),object:pin(p.object),imports:p.imports});
for(const p of M.providers){
 const originals=I.original_provider_sets.flat().filter(q=>q.module===p.module);
 check(p.module+" original supplier identity",originals.some(q=>eq(supplierIdentity(p),supplierIdentity(q))));
 check(p.module+" literal authority row",originals.some(q=>eq(p,q)));
}
for(let i=0;i<M.targets.length;i++){const t=M.targets[i],api=I.apis[i],s=I.sources[i],a=I.audits[i],ds=R.declarations(s);
 check(t.module+" source pin",eq(H(s),pin(t.source))&&eq(H(s),pin(api.source)));
 check(t.module+" full audit pin",eq(H(a),pin(t.audit))&&eq(H(a),pin(api.audit)));
 check(t.module+" literal imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),api.imports));
 check(t.module+" no proof placeholders",!(/\b(sorry|admit|native_decide)\b|^axiom\s/m.test(s+a)));
 check(t.module+" namespace",s.includes("namespace "+t.module+"\n"));
 const names=ds.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>t.module+"."+d.name).sort();
 check(t.module+" complete public declaration set",eq(names,t.endpoints.map(e=>e.name).sort()));
 for(const [label,body]of[["source",s],["audit",a]]){const qs=[...body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]).sort();check(t.module+" exact "+label+" axiom query set",eq(qs,t.endpoints.map(e=>e.name).sort()));}
 for(const e of t.endpoints){const d=ds.find(d=>d.name===e.name.split(".").pop()),original=api.public_theorems.find(x=>x.name===e.name);
 check(e.name+" literal full type",!!d&&d.raw_type===e.raw_type&&original.raw_type===e.raw_type);
 check(e.name+" complete caller sequence",!!d&&eq(R.binders(d.raw_type).arguments,e.arguments));
 check(e.name+" imported exact type audit",a.includes("example"+e.raw_type+" :="));}
 check(t.module+" full predicate audit count",[...a.matchAll(/^example/gm)].length===t.endpoints.length+I.predicate_counts[i]);
 check(t.module+" independent peer closed",t.source_api_review.status.includes("CLOSED")&&!t.source_api_review.status.includes("AWAITING")&&t.source_api_review.failed===0&&t.source_api_review.passed===I.peer_counts[i]);
 check(t.module+" whole peer report",eq(H(I.peer_reports[i]),pin(t.source_api_review.report)));
 check(t.module+" whole peer return",eq(H(I.peer_returns[i]),pin(t.source_api_review.returned)));
 nodes.set(t.module,{module:t.module,imports:api.imports});
}
const state=new Map(),order=[],holes=[],runtime=[];let edges=0;function visit(m){if(state.get(m)===1)throw Error("cycle "+m);if(state.get(m)===2)return;state.set(m,1);for(const d of nodes.get(m).imports){if(d==="Std"||d==="Lean.PrivateName"){runtime.push([m,d]);continue;}edges++;if(!nodes.has(d)){holes.push([m,d]);continue;}visit(d);}state.set(m,2);order.push(m);}for(const t of M.targets)visit(t.module);
check("exact full reachable graph",order.length===nodes.size&&order.length===I.graph.nodes&&eq(order,I.graph.order));
check("no dependency holes",holes.length===0);
check("original graph edge count",edges===I.graph.project_edges&&runtime.length===I.graph.runtime_edges);
check("selected execution order",M.targets.every((t,i)=>M.targets.slice(i+1).every(u=>order.indexOf(t.module)<order.indexOf(u.module))));
const roles=new Map();for(const p of M.providers)for(const r of["source","object"]){const q=pin(p[r]),row=P.raw_files[q.git_blob];check(p.module+" "+r+" exact raw pin",!!row&&eq(q,row.pin));check(p.module+" "+r+" raw role",!!row&&row.roles.some(x=>x.module===p.module&&x.role===r));roles.set(q.git_blob,q);}
check("exact provider count",P.provider_count===M.providers.length);
check("exact raw role inventory",roles.size===Object.keys(P.raw_files).length&&roles.size===M.providers.length*2);
const total=[...roles.values()].reduce((n,p)=>n+p.bytes,0);
check("exact aggregate bytes",total===P.maximum_restored_raw_bytes&&total===I.expected_raw_bytes);
check("unchanged 176MiB aggregate ceiling",total<=176*1024*1024);
check("unchanged 400 role ceiling",roles.size<=400);
check("unchanged 16MiB member ceiling",[...roles.values()].every(p=>p.bytes<=16*1024*1024));
check("literal complete605 inventory",Object.keys(I.inventory).length===605&&H(I.inventory_text).git_blob==="3f02e3eb0118670b5197d325f79217d3fb2d56c2");
for(const [key,row]of Object.entries(P.raw_files)){const donor=I.donor_plans.map(p=>p.raw_files[key]).find(q=>q&&eq(q.pin,row.pin)&&eq(q.recipe,row.recipe));const route=I.new_routes.find(q=>q.pin.git_blob===key&&eq(pin(q.pin),row.pin)&&eq(q.recipe,row.recipe));check("original transport "+key,!!donor||!!route);}
for(const [name,ar]of Object.entries(P.archives)){check(name+" original manifest",I.donor_plans.some(p=>p.archives[name]&&eq(p.archives[name].manifest_pin,ar.manifest_pin)&&eq(p.archives[name].inventory_pin,ar.inventory_pin)));check(name+" original170 member ceiling",Object.keys(ar.members).length<=170);for(const [member,p]of Object.entries(ar.members)){const inv=I.inventory[member],row=P.raw_files[p.git_blob];check("original member "+member,!!inv&&p.bytes===inv.bytes&&p.sha256===inv.sha256&&!!row&&eq(row.recipe,{kind:"archive_member",archive:name,member}));}}
for(const promotion of I.promotions){const q=M.providers.find(p=>p.module===promotion.module),r=promotion.result;check(promotion.module+" exact original accepted promotion",!!q&&r.accepted===true&&r.status==="COMPILE_REPLAY_FULL_AUDIT_PASS"&&eq(pin(q.source),pin(r.source))&&eq(pin(q.object),pin(r.object))&&r.stages.length===3&&r.stages.every(s=>s.returncode===0&&s.status==="PASS"&&s.only_permitted_axioms===true));}
if(I.layout_repair){const x=I.layout_repair;let fixed=x.original;for(const f of x.delta.frames){check("unique whitespace repair "+f.before.split("\n")[1],fixed.split(f.before).length===2);fixed=fixed.replace(f.before,f.after);}
 check("exact four measured parser repairs",fixed===I.sources[x.target_index]&&x.delta.frames.length===4&&H(fixed).git_blob===x.delta.successor.git_blob);
 check("only whitespace changed",fixed.replace(/\s/g,"")===x.original.replace(/\s/g,""));
 check("full audit unchanged",I.audits[x.target_index]===x.original_audit);
 const signature=s=>R.declarations(s).filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>[d.name,d.raw_type]);
 check("literal repaired public types",eq(signature(fixed),signature(x.original)));
 const pred=s=>R.declarations(s).filter(d=>d.kind==="def").map(d=>[d.name,d.raw_type,d.body]);
 check("literal frozen Five predicates",eq(pred(x.frozen_five),pred(x.accepted_five)));
 check("original parser failure remains unaccepted",x.failed.accepted===false&&x.failed.source.git_blob===H(x.original).git_blob&&x.failed.stages.length===1&&x.failed.stages[0].status==="FAILED"&&!x.failed.object);
}

if(I.namespace_repair){const x=I.namespace_repair;let fixed=x.original;
 for(const f of x.delta.frames){check("unique original-name frame "+f.old,fixed.split(f.old).length===2);fixed=fixed.replace(f.old,f.now);}
 check("exact three namespace qualifications",fixed===I.sources[x.target_index]&&x.delta.frames.length===3);
 check("exact namespace byte delta",H(fixed).bytes-H(x.original).bytes===126);
 check("namespace full audit literal",I.audits[x.target_index]===x.original_audit);
 const signatures=s=>R.declarations(s).map(d=>[d.name,d.kind,d.visibility,d.raw_type]);
 check("namespace all declaration signatures literal",eq(signatures(fixed),signatures(x.original)));
 const predicates=s=>R.declarations(s).filter(d=>d.kind==="def").map(d=>[d.name,d.raw_type,d.body]);
 check("namespace complete predicates literal",eq(predicates(fixed),predicates(x.original)));
 const directives=s=>s.split("\n").filter(l=>/^(import |open |set_option |#print )/.test(l));
 check("namespace all imports opens options queries literal",eq(directives(fixed),directives(x.original)));
 check("namespace original compile failure unaccepted",x.failed.accepted===false&&x.failed.source.git_blob===H(x.original).git_blob&&x.failed.stages.length===1&&x.failed.stages[0].status==="FAILED"&&!x.failed.object);
 check("namespace unentered B1 source and audit literal",eq(I.manifest.targets[1],x.unchanged_second));
 check("namespace historical971 retained separately",x.original_source_api_review.passed===971&&I.manifest.targets[x.target_index].source_api_review.passed===113);
}

return{schema:"p196-root95-original-cohort-input-control-v1",status:checks.every(x=>x.ok)?"PASS":"FAIL",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,graph:{nodes:order.length,project_edges:edges,runtime_edges:runtime.length,holes,order},operations:{proof_execution:0,accepted_provider_builds:0,accepted_provider_replays:0,controller_edits:0,resource_limit_edits:0},qualification:"Exact source, API, original dependency and transport control only. Native proof acceptance requires original strict Lean compilation, same-object replay and full imported type/axiom audits."};
};
