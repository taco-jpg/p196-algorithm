function reviewFirst8Controls(d,H,patch){
 const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},same=(a,b)=>H.canon(a)===H.canon(b),pin=(s,p)=>same(H.fingerprint(s),p),delta=d.delta,back={};
 for(const[name,raw,old]of[["runner",d.runner,d.old_runner],["workflow",d.workflow,d.old_workflow]]){const ed=delta.executable[name];ck(name+" exact old pin",pin(old,ed.baseline));ck(name+" exact current pin",pin(raw,ed.current));let fw=old;for(const g of ed.groups){ck(name+" unique changed context "+g.label,fw.split(g.old_text).length-1===g.occurrences);fw=fw.split(g.old_text).join(g.new_text);}ck(name+" complete forward",fw===raw);let inv=raw;for(const g of [...ed.groups].reverse())inv=inv.split(g.new_text).join(g.old_text);ck(name+" complete inverse",inv===old);}
 ck("only14 runner and6 workflow changes",delta.executable.runner.groups.length===14&&delta.executable.workflow.groups.length===6);
 for(const p of delta.metadata_documents){const raw=d[p.name],now=JSON.parse(raw),old=patch(now,p,true,H),oldRaw=JSON.stringify(old,null,2)+"\n";ck(p.name+" inverse exact old hash",pin(oldRaw,p.baseline));ck(p.name+" current exact hash",pin(raw,p.current));ck(p.name+" forward exact whole bytes",JSON.stringify(patch(old,p,false,H),null,2)+"\n"===raw);back[p.name]=old;}
 const m=JSON.parse(d.manifest),oldM=JSON.parse(d.old_manifest),sub=delta.provider_subset,chosen=new Set(sub.selected_modules);
 ck("exact inherited donor manifest",pin(d.old_manifest,sub.baseline));
 ck("exact current subset manifest",pin(d.manifest,sub.current));
 ck("46 selected old rows literal",m.objects.length===46&&same(m.objects,oldM.objects.filter(x=>chosen.has(x.module))));
 const imports=Object.fromEntries(Object.entries(oldM.accepted_imports).filter(([n])=>chosen.has(n)));ck("only selected old import entries",same(m.accepted_imports,imports));
 const subset={...oldM,objects:oldM.objects.filter(x=>chosen.has(x.module)),accepted_imports:imports};
 ck("subset then metadata yields exact current bytes",JSON.stringify(patch(subset,sub.metadata_delta,false,H),null,2)+"\n"===d.manifest);
 const inv=patch(m,sub.metadata_delta,true,H);inv.objects=oldM.objects;inv.accepted_imports=oldM.accepted_imports;ck("inverse restores full original manifest exactly",JSON.stringify(inv,null,2)+"\n"===d.old_manifest);
 const seen=new Set(),active=new Set(),order=[];function visit(n){if(n==="Std")return;if(seen.has(n))return;if(active.has(n)||!Object.hasOwn(m.accepted_imports,n))throw Error("Unclosed graph "+n);active.add(n);for(const x of m.accepted_imports[n])visit(x);active.delete(n);seen.add(n);order.push(n);}visit("HeadTenTransientReflectedCarries");
 ck("exact minimal46-provider graph",seen.size===46&&same([...seen].sort(),[...chosen].sort()));
 ck("retained valid topological ordering",same(sub.selected_graph_order,m.objects.map(x=>x.module))&&sub.selected_graph_order.every((n,i)=>m.accepted_imports[n].every(x=>x==="Std"||sub.selected_graph_order.indexOf(x)<i)));
 ck("all63 historical identities retained",H.fingerprint(d.identities).git_blob_sha1==="a1fd8db58ebb9a415c2dc1251b8859a708c67dfc"&&JSON.parse(d.identities).objects.length===63);
 ck("exact92 parts and89813456 decoded bytes",m.objects.reduce((n,x)=>n+x.parts.length,0)===92&&m.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===89813456);
 const t=JSON.parse(d.template),c=JSON.parse(d.closure),inst=JSON.parse(d.installation),target=d.targets[0],peer=JSON.parse(d.source_peer);
 ck("one distinct current target",d.targets.length===1&&target.module==="OneEightLow111Complete31FirstEightImageGapCore"&&same(t.target_order,[target.module]));
 ck("source bytes bound",pin(d.source,t.current_source_authority.source)&&H.fingerprint(d.source).git_blob_sha1===target.source_git_sha1&&same([H.fingerprint(d.source).bytes,H.fingerprint(d.source).sha256],target.source_pin));
 ck("complete literal bytes bound",pin(d.audit,t.current_source_authority.audit)&&H.fingerprint(d.audit).git_blob_sha1===target.audit_git_sha1);
 ck("genuine source review exact",pin(d.source_peer,t.current_source_authority.source_peer)&&peer.independent_current.interface_and_custody_comparisons===100&&peer.independent_current.fixed_witness_checks===62&&peer.independent_current.mathematical_assessments===20);
 ck("source and audit authority not swapped",same(peer.source,H.fingerprint(d.source))&&same(peer.full_literal_audit,H.fingerprint(d.audit)));
 ck("source sole original import",same(d.source.match(/^import .+$/gm),["import HeadTenTransientReflectedCarries"]));
 ck("eight exact source commands",same(d.source.match(/^#.+$/gm),target.source_commands)&&target.source_queries.length===8);
 ck("eight exact audit commands",same(d.audit.match(/^#.+$/gm),target.audit_commands)&&target.audit_queries.length===8&&target.literal_declarations===4);
 ck("correct fully qualified source namespaces",target.source_queries.every(x=>x[1].startsWith("P196.Research.OneEightLow111Complete31FirstEightImageGap.")));
 ck("correct fully qualified audit namespaces",target.audit_queries.every(x=>x[1].startsWith("P196.Research.OneEightLow111Complete31FirstEightImageGapLiteralAudit.")));
 ck("four complete public and literal arities",same(t.current_source_authority.public_arities,[0,1,2,0])&&same(t.current_source_authority.full_literal_arities,[0,1,2,0]));
 const gates=r=>[...r.matchAll(/self\.stage\(base \+ "[^"]+", "leaf", "([^"]+)"/g)].map(x=>x[1]); ck("fixed three native gates",same(gates(d.runner),["compile","default_replay","full_literal_audit"])&&same(gates(d.runner),gates(d.old_runner)));
 ck("unchanged resource limits",same(t.limits,back.template.limits)&&t.runner_budget_seconds===750);
 ck("fresh disabled authority",!t.enabled&&["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record"].every(k=>t[k]===null));
 ck("permanent hash claim",t.claim_path.endsWith("/"+target.source_pin[1]+".json")&&t.activation_path.endsWith("/"+target.source_pin[1]+".json"));
 ck("current fixed runner and workflow pins",t.approved_runner_sha256===H.fingerprint(d.runner).sha256&&t.approved_workflow_sha256===H.fingerprint(d.workflow).sha256);
 ck("ten mandatory operative files",inst.operative_files.length===10&&new Set(inst.operative_files.map(x=>x.path)).size===10);
 const available=[d.runner,d.workflow,d.template,d.identities,d.manifest,d.closure,d.standard,d.source_peer,d.source,d.audit].map(x=>H.fingerprint(x));for(const f of inst.operative_files)ck("physical pin "+f.path.split("/").at(-1),available.some(p=>p.git_blob_sha1===f.git_blob_sha1&&p.bytes===f.bytes&&p.sha256===f.sha256));
 ck("standard runtime alias required",inst.operative_files.some(x=>x.path===inst.root+"/STANDARD_LIBRARY_PINS.json"&&x.git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"));
 ck("audit exact byte alias",inst.operative_files.some(x=>x.path.endsWith(target.module+"Audit.lean.txt")&&x.git_blob_sha1===target.audit_git_sha1)&&target.audit_origin.path.endsWith(target.module+"LiteralAudit.lean.txt"));
 ck("no provider compile or replay",t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0&&c.provider_compile===0&&c.provider_replay===0);
 return{schema:"P196_ROOT_FIRST8_CURRENT_CONTROL_CHECKS_V1",status:"PASS",checks,count:checks.length,provider_execution:0,old_source_suite_reruns:0,native_execution:0};
}