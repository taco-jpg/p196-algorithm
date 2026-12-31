return function check(input,H,getDecl){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),n=s=>s.replace(/\s+/g," ").trim(),k=s=>s.replace(/\s+/g,""),pin=(a,b)=>["bytes","sha256","git_blob"].every(x=>a[x]===b[x]);
 const m=input.module,t=m.target,p=JSON.parse(input.plan.body),base=JSON.parse(input.base.body);
 for(const kind of ["source","full","imported"]){const f=m[kind];test(kind+" whole bytes",pin(H.pin(f.body),f.pin));test(kind+" no proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(f.body.replace(/\/-[\s\S]*?-\//g,"")));test(kind+" exact queries",JSON.stringify([...f.body.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(t.contracts.slice().reverse().map(x=>x.name)));}
 for(const d of t.contracts){const raw=getDecl(m.source.body,d.name.split(".").pop()),z=raw.indexOf(":="),h=raw.slice(0,z).replace(/^(theorem|def)\s+\S+\s*/,"");test(d.name+" exact full header",n(h)===n(d.header));if(d.kind==="theorem")test(d.name+" complete audit",n(m.full.body).includes("example "+n(h)+" :="));else{test(d.name+" full predicate",n(raw.slice(z+2))===n(d.body));test(d.name+" complete predicate audit",k(m.full.body).includes("=("+k(d.body)+"):=rfl"));}}
 test("audit namespace",m.full.body.includes("open "+t.module.slice(5)));
 test("plan bytes",pin(H.pin(input.plan.body),input.plan.pin));
 test("base bytes",pin(H.pin(input.base.body),input.base.pin));
 const rows=[...Object.values(p.providers),...Object.values(p.pending_providers),...p.targets],order=p.topological_order,pos=Object.fromEntries(order.map((m,i)=>[m,i]));let ok=true,edges=0;
 for(const r of rows)for(const d of r.imports)if(d.startsWith("P196.")){edges++;ok&&=d in pos&&pos[d]<pos[r.module];}
 test("complete acyclic graph",ok&&edges===p.project_import_edges&&rows.length===p.node_count&&new Set(order).size===rows.length);
 test("literal original125 rows",Object.keys(base.providers).length===125&&Object.entries(base.providers).every(([m,r])=>JSON.stringify(r)===JSON.stringify(p.providers[m])));
 const adopted=JSON.parse(input.adopted.body),original=JSON.parse(input.original.body),extra=Object.values(p.providers).filter(r=>!base.providers[r.module]);
 test("exact four original additions",extra.length===4&&Object.keys(p.providers).length===129);
 for(const r of extra){const a=adopted.modules.find(x=>x.module===r.module),f=original.targets.find(x=>x.module===r.module),cp=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.blob});test(r.module+" exact original adopted row",!!a&&pin(r.source,cp(a.source))&&pin(r.object,cp(a.object))&&JSON.stringify(r.imports)===JSON.stringify(a.imports)&&JSON.stringify(r.authority.original_record)===JSON.stringify(a));test(r.module+" original three stages",!!f&&f.status==="PASSED"&&f.stages.length===3&&f.stages.every(x=>x.status==="passed"&&x.exit_code===0)&&f.same_object_after_replay_and_audit&&f.accepted_inputs_unchanged);test(r.module+" physical immutable carrier",!!a&&pin(r.object_transport.physical[0],cp(a.object_transport))&&input.carrier_readbacks.some(x=>x.module===r.module&&pin(x.pin,cp(a.object_transport))&&x.whole_readback));}
 test("no pending suppliers",Object.keys(p.pending_providers).length===0);
 test("target identity",pin(t.source,m.source.pin)&&pin(t.audit,m.full.pin)&&pin(t.imported_audit,m.imported.pin)&&p.targets.length===1&&JSON.stringify(p.targets[0])===JSON.stringify(t)&&!t.object);
 test("exact imports",JSON.stringify([...m.source.body.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 test("source-only qualification",t.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.provider_replays===0);
 return {schema:"p196.root197.391210911-author-checks.v1",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Literal source contracts and dependency metadata only; Lean has not run.",native_actions:0,provider_replays:0};
};