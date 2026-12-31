function review(man,plan,baseMan,basePlan,sources,audits,peer,controller,H){
const checks=[];const c=(id,ok)=>checks.push({id,pass:!!ok});const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
c("two_exact_selected_targets",man.targets.length===2&&man.targets[0].source.git_blob==="8b1ab5511a9af3c8c05df199c39ae785b3cdc912"&&man.targets[1].source.git_blob==="3e11cb133fa504bcffe421c8c828fee765fdd185");
c("existing_runtime_literal",same(man.runtime,baseMan.runtime));c("existing_limits_literal",same(man.limits,baseMan.limits));c("allowed_axioms_literal",same(man.allowed_axioms,baseMan.allowed_axioms));
c("controller176_literal",pinEq(H(controller),man.execution_controller)&&man.execution_controller.git_blob==="ec5b696b9d9e0b2dff76a0baf938012e611d30d9");
c("zero_accepted_builds_replays",man.accepted_provider_builds===0&&man.accepted_provider_replays===0&&plan.accepted_provider_builds===0&&plan.accepted_provider_replays===0);
c("no_prior_accepted_targets",same(man.prior_accepted_targets_selected_again,[]));c("sixteen_providers",man.providers.length===16&&plan.provider_count===16);c("32_raw_files",Object.keys(plan.raw_files).length===32);
const names=new Set(man.providers.map(x=>x.module)),base=new Map(baseMan.providers.map(x=>[x.module,x]));
let total=0,edges=0;
for(const q of man.providers){const b=base.get(q.module);c("provider_literal:"+q.module,same(q,b));for(const role of["source","object"]){const id=q[role].git_blob,r=plan.raw_files[id],old=basePlan.raw_files[id];c("raw_literal:"+q.module+":"+role,!!r&&same(r,old)&&pinEq(r.pin,q[role]));total+=q[role].bytes;}for(const d of q.imports||[]){if(d.startsWith("P196.")){edges++;c("closed_import:"+q.module+":"+d,names.has(d));}}}
c("raw_bytes",total===25068628&&total===plan.maximum_restored_raw_bytes);c("original_aggregate_ceiling",total<=176*1024*1024);
for(const[k,a]of Object.entries(plan.archives)){const aa={...a},bb={...basePlan.archives[k]};delete aa.members;delete bb.members;c("archive_nonmembers_literal:"+k,same(aa,bb));for(const[path,pin]of Object.entries(a.members)){const raw=plan.raw_files[pin.git_blob];c("selected_member_literal:"+path,same(pin,basePlan.archives[k].members[path])&&!!raw&&same(raw.pin,pin)&&same(raw.recipe,{kind:"archive_member",archive:k,member:path}));}}for(const[id,r]of Object.entries(plan.raw_files)){if(r.recipe.kind==="archive_member")c("selected_member_coverage:"+id,same(plan.archives[r.recipe.archive].members[r.recipe.member],r.pin));}c("input_plan_pin",pinEq(man.input_transport_plan,H(JSON.stringify(plan,null,2)+"\n")));
c("distinct_source_peer_pass",peer.result.passed===251&&peer.result.failed===0&&peer.activity.inverse_evaluations===0&&peer.activity.native_invocations===0);
let callers=0,publics=0;
for(let i=0;i<2;i++){const t=man.targets[i],s=sources[i],a=audits[i];c("source_pin:"+i,pinEq(H(s),t.source));c("audit_pin:"+i,pinEq(H(a),t.audit));c("audit_import:"+i,a.includes("import "+t.module+"\n"));c("no_unverified_escape:"+i,!/\b(sorry|admit|native_decide|axiom)\b/.test(s));c("pending_native_only:"+i,t.native_acceptance_claimed===false&&t.pending_selected_dependencies.length===0);
const pubs=[...s.matchAll(/^theorem\s+(\w+)([\s\S]*?) := by/gm)];c("all_public_contracts:"+i,pubs.length===t.endpoints.length);
for(let j=0;j<pubs.length;j++){const h=pubs[j],e=t.endpoints[j];publics++;callers+=e.arguments.length;c("whole_type:"+e.name,e.name===t.module+"."+h[1]&&e.raw_type===h[2]);c("audit_whole_type:"+e.name,a.includes("example"+h[2]+" :="));c("audit_whole_call:"+e.name,a.includes(e.name+(e.arguments.length?" "+e.arguments.join(" "):"")));c("both_axiom_prints:"+e.name,s.includes("#print axioms "+h[1])&&a.includes("#print axioms "+e.name));}
for(const hit of s.matchAll(/^import\s+(\S+)/gm))if(hit[1].startsWith("P196."))c("selected_import:"+hit[1],names.has(hit[1]));
}
c("contract_totals",publics===2&&callers===4);
return{checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),provider_count:16,raw_roles:32,raw_bytes:total,provider_edges:edges,public_types:publics,ordered_arguments:callers};
}
