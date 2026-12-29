function reviewCurrent238(f,baseline,descriptor,index,cache,H,delta) {
const checks=delta.checks.slice(),add=(id,pass,data)=>checks.push({id,pass:!!pass,...(data===undefined?{}:{data})}),eq=(a,b)=>H.canon(a)===H.canon(b),pinraw=raw=>{for(const q of Object.values(cache)){if(q.raw===raw)return q.pin;}return H.fingerprint(raw);},pinok=(raw,p)=>{if(typeof raw!=="string"||!p)return false;const a=pinraw(raw);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob_sha1===p.git_blob_sha1;};
const b=JSON.parse(f["INPUT_BINDINGS.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),g=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),c=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),bc=JSON.parse(baseline["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),bg=JSON.parse(baseline["SOURCE_IMPORT_CLOSURE.json"]),ba=JSON.parse(baseline["ACTIVATION.TEMPLATE.json"]),id=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
const runner=f["HOSTED_RUNNER.py"],workflow=f["HOSTED_WORKFLOW.yml.txt"],targets=JSON.parse(runner.match(/^TARGETS = (\[.*\])$/m)[1]),t=targets[0];
add("sole exact current target",targets.length===1&&t.module==="OneEightLow111TwelveMiddleSuccessor");
for(const [key,pin] of Object.entries(b.pins))add("whole input binding "+key,pinok(f[b.pin_paths[key]],pin),{path:b.pin_paths[key],pin});
add("64 complete input bindings",Object.keys(b.pins).length===64&&Object.keys(b.pin_paths).length===64);
const src=f["source/"+t.module+".lean.txt"],aud=f["source/"+t.module+"Audit.lean.txt"];
add("source actual standalone pin",pinok(src,descriptor.source)&&t.source_git_sha1===descriptor.source.git_blob_sha1&&eq(t.source_pin,[descriptor.source.bytes,descriptor.source.sha256]));
add("audit actual standalone pin",pinok(aud,descriptor.audit)&&t.audit_git_sha1===descriptor.audit.git_blob_sha1&&eq(t.audit_pin,[descriptor.audit.bytes,descriptor.audit.sha256]));
for(const [kind,raw,ns,commands,queries] of [["source",src,t.module,t.source_commands,t.source_queries],["audit",aud,t.module+"Audit",t.audit_commands,t.audit_queries]]){const actual=raw.split("\n").filter(l=>/^#(check|print axioms) /.test(l));add(kind+" exact ordered four commands",actual.length===4&&eq(actual,commands));add(kind+" qualified ordered check and axiom pairs",eq(commands.map(s=>s.startsWith("#check ")?["check","P196.Research."+ns+"."+s.slice(7)]:["axioms","P196.Research."+ns+"."+s.slice(14)]),queries));}
add("two complete literal declarations",t.literal_declarations===2);
add("actual genuine source peer",t.source_review_blob===descriptor.genuine_source_peer.main.git_blob_sha1&&t.source_peer_descriptor===descriptor.genuine_source_peer.descriptor.git_blob_sha1&&t.source_peer_readback===descriptor.genuine_source_peer.readback.git_blob_sha1&&t.source_peer_carrier===descriptor.genuine_source_peer.carrier.git_blob_sha1);
add("exact explicit unbound blocker removed",!runner.includes("SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND"));
add("all36 accepted object rows unchanged",c.objects.length===36&&eq(c.objects,bc.objects));
add("72 encoded parts and81937768 raw bytes",c.objects.reduce((n,x)=>n+x.parts.length,0)===72&&c.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
add("52 historical identities exact",id.objects.length===52&&f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===baseline["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
add("same actual228 direct supplier",eq(g.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(t.source_imports,g.direct_imports));
add("unchanged transitive accepted graph",eq(g.accepted_imports,bg.accepted_imports)&&eq(g.topological_order,bg.topological_order));
const needed=new Set();function visit(m){if(m==="Std"||needed.has(m))return;needed.add(m);if(!g.accepted_imports[m])throw Error("Missing graph node "+m);g.accepted_imports[m].forEach(visit);}g.direct_imports.forEach(visit);
add("all36 and only36 reachable suppliers",needed.size===36&&g.topological_order.every(m=>needed.has(m)));
add("valid topological restoration order",g.topological_order.every((m,i)=>g.accepted_imports[m].every(x=>x==="Std"||g.topological_order.indexOf(x)<i)));
add("no target or235 provider",!needed.has(t.module)&&!needed.has("OneEightLow111ThirteenEightSuccessor"));
add("closed manifest disabled and complete",c.complete===true&&c.unresolved.length===0&&c.activation_enabled===false);
add("no inherited activation authority",a.enabled===false&&["task","activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id"].every(k=>a[k]===null));
add("exact fresh797 owner requirement",a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797&&["task","fence","expiresAt"].every(k=>a.required_actual_actor[k]===null));
add("same bounded runtime limits",eq(a.limits,ba.limits)&&a.limits.cpu_seconds===600&&a.limits.wall_seconds===600&&a.limits.memory_bytes===8589934592&&a.runner_budget_seconds===750);
add("provider compile and replay disabled",a.provider_restoration.accepted_modules===36&&a.provider_restoration.provider_compile_count===0&&a.provider_restoration.provider_replay_count===0);
add("no GitHub API credentials introduced",!/(api\.github\.com|Authorization|GITHUB_TOKEN)/.test(runner+workflow));
add("standard library pins exact",f["STANDARD_LIBRARY_PINS.json"]===baseline["STANDARD_LIBRARY_PINS.json"]);
add("public evidence helper exact",f["PUBLIC_EVIDENCE_EXPORT.py"]===baseline["PUBLIC_EVIDENCE_EXPORT.py"]);
const members=index.members;
for(const m of members){const p=m.path,pin=m.pin||m;add("materialized exact member "+p,pinok(f[p],pin));}
return {checks,focused_count:checks.length-members.length,whole_member_count:members.length,failed:checks.filter(x=>!x.pass),metadata_deltas:delta.details};
}
