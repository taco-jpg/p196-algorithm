function reviewFrozen32(c,sha,bytes){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),checks=[],ok=(name,p)=>checks.push({name,passed:!!p});
 const d=c.docs,m=JSON.parse(d["manifest.json"]),reg=JSON.parse(d["registry.json"]).Completion32,fr=JSON.parse(d["freeze_receipt.json"]),aggregate=JSON.parse(d["source_interface_review.json"]),inv=JSON.parse(d["inventory.json"]),eps=JSON.parse(d["endpoint_statements.json"]),core=c.core.pairs;
 ok("Exact176 frozen files",Object.keys(d).length===176);
 ok("Exact3077045 frozen bytes",Object.values(d).reduce((n,s)=>n+bytes(s),0)===3077045);
 ok("Exact33 sources63 audits",m.targets.length===33&&m.new_module_count===33&&m.endpoint_audit_count===63&&m.targets.reduce((n,t)=>n+t.endpoints.length,0)===63);
 ok("Exact257422 Lean bytes",m.targets.reduce((n,t)=>n+bytes(d[t.source_path]),0)===257422);
 ok("Exact accepted461 core bytes",d["context/accepted461_core.json"]===c.coreRaw);
 ok("Exact original31 context binding",d["context/completion31_original_bindings.json"]===c.originalBindingRaw);
 ok("Original31 receipt remains unchanged",d["lineage/original31/gate_receipt.json"]===c.originalGateRaw);
 ok("Old review preserved",d["lineage/original31/root_original_review.json"]===c.originalReviewRaw);
 for(const r of inv.files)ok("Frozen inventory "+r.path,typeof d[r.path]==="string"&&sha(d[r.path])===r.sha256&&bytes(d[r.path])===r.utf8_bytes);
 ok("Only inventory excludes itself",inv.files.length===175&&!inv.files.some(x=>x.path==="inventory.json")&&inv.files.every(x=>x.path in d));
 for(const [name,pin] of Object.entries(c.packet.summary.controls))ok("Frozen control pin "+name,sha(d[name])===pin.sha256&&bytes(d[name])===pin.bytes);
 const accepted=new Map(core.map(x=>[x.module,x])),selected=new Map(m.targets.map(x=>[x.module,x])),done=new Set(accepted.keys()),direct=new Set(),imported=new Set();
 let oldPending=0,oldChanged=0,unchanged=0,newN=0;
 const headers=s=>[...s.matchAll(/^(?:private )?theorem [A-Za-z0-9_'.]+[\s\S]*?(?=\s*:=\s*by)/gm)].map(z=>z[0].trim());
 for(const t of m.targets){
   const s=d[t.source_path],old=c.oldSource[t.module];
   ok("Selected source hash "+t.module,sha(s)===t.source_sha256&&bytes(s)===t.source_utf8_bytes);
   ok("Selected import list "+t.module,eq((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.imports));
   ok("No accepted selection "+t.module,!accepted.has(t.module));
   ok("No holes or new axioms "+t.module,!/\b(sorry|admit|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
   for(const imp of t.imports){if(imp.startsWith("P196.")){ok("Topological import "+t.module+" <- "+imp,done.has(imp));if(accepted.has(imp))direct.add(imp);if(selected.has(imp))imported.add(imp);}}
   done.add(t.module);
   if(old!==undefined){oldPending++;const g=c.gate.targets.find(x=>x.module===t.module);ok("Original source was unaccepted "+t.module,g&&g.status!=="PASSED");ok("All original theorem headers preserved "+t.module,eq(headers(old),headers(s)));if(s===old){unchanged++;}else{oldChanged++;ok("Reviewed exact source replacement "+t.module,c.expectedCurrent[t.module]===sha(s));}}
   else{newN++;ok("New source exact reviewed identity "+t.module,c.expectedCurrent[t.module]===sha(s));}
   const row=aggregate.module_review_coverage.find(x=>x.module===t.module);
   ok("Current review coverage "+t.module,row?.source_sha256===t.source_sha256&&row?.reviews?.length>0&&row?.own_successor_gate==="PENDING");
   ok("Source binding seven-field projection "+t.module,eq(aggregate.source_bindings.find(x=>x.module===t.module),Object.fromEntries(["module","source_path","target_source_path","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,t[k]]))));
   for(const name of t.endpoints){const e=eps.find(x=>x.module===t.module&&x.name===name);const short=name.split(".").pop();const h=s.match(new RegExp("^theorem "+short+"\\b[\\s\\S]*?(?=\\s*:=\\s*by)","m"))?.[0]?.trim();ok("Exact endpoint header "+name,!!e&&h===e.header&&sha(e.header)===e.header_sha256&&e.source_sha256===sha(s)&&e.actual_axiom_audit_executed===false);ok("Registry endpoint module "+name,reg.endpoint_modules[name]===t.module);}
 }
 ok("28 original pending and5 new",oldPending===28&&newN===5&&oldChanged===7&&unchanged===21);
 ok("Six failures all selected",c.gate.failed_modules.length===6&&c.gate.failed_modules.every(x=>selected.has(typeof x==="string"?x:x.module)));
 ok("22 blocked all selected",c.gate.blocked_modules.length===22&&c.gate.blocked_modules.every(x=>selected.has(typeof x==="string"?x:x.module)));
 ok("25 actual direct accepted dependencies",direct.size===25&&m.accepted_direct_dependencies.length===25&&m.accepted_direct_dependencies.every(x=>direct.has(x.module)&&eq(x,accepted.get(x.module))));
 const terminal=m.targets.map(x=>x.module).filter(x=>!imported.has(x));
 ok("Four exact terminal registry roots",terminal.length===4&&eq(terminal,fr.registry_roots));
 ok("Registry order equals source order",eq(reg.modules,m.targets.map(x=>x.module))&&eq(reg.endpoints,m.targets.flatMap(x=>x.endpoints)));
 ok("Aggregate scope context preserved",eq(aggregate.scope,m.scope)&&eq(aggregate.accepted_context,m.accepted_context));
 for(const [name,wanted] of Object.entries(c.reviewHashes))ok("Current independent review "+name,sha(d[name])===wanted);
 for(const t of m.targets.filter(x=>x.provenance.scope==="repaired_actual_completion31_failure")){
   const n=t.module.split(".").pop(),p="lineage/original31/"+n+"/",r=c.failures[t.module];
   ok("Original failure source "+n,d[p+"source.before.lean.txt"]===c.oldSource[t.module]);
   ok("Original complete failed log "+n,!!r&&d[p+"compile.log"]===r.raw);
   const gateRecord=c.gate.targets.find(x=>x.module===t.module),receipt=JSON.parse(d[p+"receipt.json"]);
   ok("Original failed receipt pin "+n,sha(d[p+"receipt.json"])===gateRecord.builder_receipt_sha256&&receipt.status!=="PASS");
 }
 return {schema:"p196-completion32-frozen-source-root-validation/v1",status:checks.every(x=>x.passed)?"PASS":"REJECT",checks,check_count:checks.length,selected_modules:33,endpoint_audits:63,terminal_roots:terminal,direct_accepted_dependencies:direct.size,scope:"CLOUD_FROZEN_BYTES_AND_ADOPTED_SOURCE_REVIEWS;IMMUTABLE_ATTACHMENT_PENDING",proof_calls:0,accepted_reexecutions:0,p196_decided:false};
}
