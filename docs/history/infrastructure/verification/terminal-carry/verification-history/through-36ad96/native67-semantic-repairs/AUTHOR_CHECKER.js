function checkMeasured67(a, inv, registry, ledger, H) {
 const rows=[], findings=[];
 const ck=(id,ok,detail)=>{rows.push({id,pass:!!ok});if(!ok)findings.push({id,detail});};
 const eq=(x,y)=>H.equal(x,y), pin=(x,y)=>x&&y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const whole=new Map(a.whole_sources.map(s=>[s.module,s])), reg=new Map(registry.map(r=>[r.module,r])), used=new Set(ledger.consumed_source_ids);
 ck("canonical.registry_count",registry.length===1103); ck("canonical.consumed_count",ledger.count===800&&used.size===800);
 const root=new Set(a.subjects.map(s=>s.module));
 for(const s of a.subjects){
  const i=s.index, r=inv.repairs.find(x=>x.index===i), e=a.original_evidence.subjects.find(x=>x.index===i);
  ck("own.pin."+i,pin(H.textPin(s.full_source),s.source)); ck("own.fresh."+i,!used.has(s.source.git_blob));
  ck("old.consumed."+i,used.has(r.before.git_blob)); ck("old.pin."+i,pin(H.textPin(r.full_before),r.before));
  ck("own.source_inverse."+i,r.full_after===s.full_source&&pin(r.after,s.source));
  ck("own.no_escape."+i,!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s/m.test(s.full_source));
  ck("own.imports."+i,eq([...s.full_source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),s.imports));
  ck("own.options."+i,eq(s.full_source.split("\n").filter(x=>x.startsWith("set_option ")),s.options));
  ck("own.audits."+i,eq(s.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")),s.audits.map(x=>x.command)));
  ck("evidence.original_pin."+i,pin(e.source,r.before)&&e.full_source===r.full_before);
  ck("evidence.receipt_source."+i,pin(e.receipt.value.source,r.before)&&e.receipt.value.module===s.module);
  ck("evidence.rejected."+i,e.receipt.value.status==="REJECTED"&&e.receipt.value.exit_code===1&&e.receipt.value.adoptable_object===false);
  ck("evidence.single_call."+i,e.receipt.value.original_invocations===1&&e.receipt.value.accepted_provider_invocations===0);
  ck("evidence.stdout_pin."+i,pin(H.textPin(e.stdout.full_text),e.stdout.pin));
  ck("evidence.stdout_receipt."+i,e.stdout.pin.bytes===e.receipt.value.stdout.bytes&&e.stdout.pin.sha256===e.receipt.value.stdout.sha256);
  ck("evidence.stderr."+i,pin(H.textPin(e.stderr.full_text),e.stderr.pin)&&e.stderr.pin.bytes===0&&eq(e.receipt.value.stderr,{bytes:0,sha256:e.stderr.pin.sha256}));
  ck("evidence.marker_raw."+i,pin(H.textPin(e.consumed.full_text),e.consumed.pin)&&eq(JSON.parse(e.consumed.full_text),e.consumed.value));
  const m=e.consumed.value;
  ck("evidence.marker_state."+i,m.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&m.reentry_allowed===false&&m.target.index===i&&pin(m.target.source,r.before));
  ck("evidence.marker_options."+i,eq(m.target.imports,s.imports)&&eq(m.target.options,s.options)&&eq(m.target.literal_ordered_audits,s.audits.map(x=>x.command)));
  ck("evidence.marker_commands."+i,m.command.length===6&&m.command[1]==="-j"&&m.command[2]==="1"&&m.command[3]==="-o"&&m.command[5]===s.relative_source);
  ck("evidence.limits."+i,eq(m.limits,e.receipt.value.limits)&&m.limits.address_space_bytes===6442450944&&m.limits.jobs===1&&m.limits.timeout_seconds===1200);
  ck("evidence.batch."+i,eq(e.batch_row.source,e.receipt.value.source)&&e.batch_row.status==="REJECTED"&&e.batch_row.exit_code===1&&eq(e.batch_row.stdout,e.receipt.value.stdout));
  for(const f of e.custody_rows){const t=f.path.split("/").pop();const p=t==="SOURCE.lean.txt"?e.source:t==="STDOUT.txt"?e.stdout.pin:t==="STDERR.txt"?e.stderr.pin:t==="RECEIPT.json"?e.receipt.pin:e.consumed.pin;ck("evidence.custody."+i+"."+t,pin(f,p));}
  let x=r.full_before;for(const [j,d] of r.forward.entries()){ck("inverse.unique."+i+"."+j,x.split(d.before).length===2);ck("inverse.offset."+i+"."+j,x.indexOf(d.before)===d.offset_utf16);x=x.replace(d.before,d.after);}ck("inverse.forward."+i,x===r.full_after);
  for(const [j,d] of r.inverse.entries()){ck("inverse.reverse_unique."+i+"."+j,x.split(d.before).length===2);ck("inverse.reverse_offset."+i+"."+j,x.indexOf(d.before)===d.offset_utf16);x=x.replace(d.before,d.after);}ck("inverse.reverse."+i,x===r.full_before);
  const original=a.original_declarations.filter(d=>d.module===s.module),curr=a.own_declarations.filter(d=>d.module===s.module);
  for(const d of original){const n=curr.find(n=>n.name===d.name);ck("preserve.type."+i+"."+d.name,!!n&&n.full_type===d.full_type);if(d.name!==r.changed_declaration)ck("preserve.body."+i+"."+d.name,!!n&&n.full_declaration===d.full_declaration);}
 }
 for(const s of a.whole_sources){ck("whole.pin."+s.module,pin(H.textPin(s.full_source),s.source));ck("whole.imports."+s.module,eq([...s.full_source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),s.imports));if(!root.has(s.module)){const r=reg.get(s.module);ck("whole.accepted."+s.module,!!r&&pin(s.source,r.source));}}
 const ds=[...a.own_declarations,...a.retained_defining_contracts],unique=new Set();
 for(const d of ds){const key=d.module+"::"+d.qualified_name,s=whole.get(d.module);ck("decl.unique."+key,!unique.has(key));unique.add(key);ck("decl.source."+key,!!s&&pin(s.source,d.source));ck("decl.body."+key,!!s&&s.full_source.includes(d.full_declaration));ck("decl.type."+key,d.full_declaration.includes(d.full_type));ck("decl.identity."+key,pin(H.textPin(d.full_declaration),d.declaration_identity));ck("decl.offset."+key,!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);}
 for(const d of a.direct_defining_contracts)ck("direct."+d.qualified_name,ds.some(x=>x.qualified_name===d.qualified_name&&x.module===d.module&&x.full_type===d.full_type&&x.full_declaration===d.full_declaration&&pin(x.source,d.source)));
 const g=a.dependency_graph,by=new Map(g.nodes.map(n=>[n.module,n])),rank=new Map(g.topological_modules.map((m,i)=>[m,i])),edges=new Set(g.edges.map(e=>e.from+"->"+e.to));
 ck("graph.complete",g.missing.length===0&&g.cycles.length===0);
 for(const n of g.nodes){ck("graph.whole."+n.module,whole.has(n.module)&&pin(n.source,whole.get(n.module).source));if(!root.has(n.module)){const r=reg.get(n.module);ck("graph.accepted."+n.module,!!r&&pin(n.source,r.source)&&eq(n.imports,r.imports)&&eq(n.accepted_object,r.object));}for(const imp of n.imports){ck("graph.edge."+n.module+"->"+imp,edges.has(n.module+"->"+imp));ck("graph.target."+n.module+"->"+imp,imp==="Std"||by.has(imp));if(imp!=="Std")ck("graph.order."+n.module+"->"+imp,rank.get(imp)<rank.get(n.module));}}
 ck("counts.named",a.own_declarations.length===53&&a.original_declarations.length===48&&a.private_instances.length===5);
 ck("counts.audit",a.subjects.reduce((n,s)=>n+s.audits.length,0)===22);
 ck("counts.graph",g.nodes.length===23&&g.edges.filter(e=>e.kind==="project").length===28&&g.edges.filter(e=>e.kind==="SDK").length===1);
 ck("ineligible.consumed",used.has(inv.superseded_draft.source46.git_blob)&&inv.superseded_draft.status.includes("INELIGIBLE"));
 const s46=a.subjects.find(s=>s.index===46),c46=a.own_declarations.find(d=>d.module===s46.module&&d.name==="fourteen_certificate");
 ck("new46.closed_body",!c46.full_declaration.includes("letI")&&c46.full_declaration.endsWith("  decide +kernel\n"));
 for(const d of a.private_instances)ck("new46.private."+d.name,d.kind==="instance"&&d.visibility==="private"&&d.full_declaration.includes("infer_instance"));
 ck("execution.zero",Object.values(a.execution).every(x=>x===0));
 return {schema:"P196_NATIVE67_32_46_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_ONLY",checks:rows.length,passed:rows.length-findings.length,findings,rows,qualification:"Text/hash/source/type/import/evidence/inverse checks only. No Lean/certificate/provider/source evaluation."};
}