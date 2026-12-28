(function validateCopy371Closure(records,core,selected,plan,scope){
const rows=[],ok=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pending=new Map(records.map(r=>[r.module,r])),accepted=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}])),seenP=new Set(),seenA=new Set(),external=new Set(),edges=[],missing=[];
function visit(module){if(pending.has(module)){if(seenP.has(module))return;seenP.add(module);for(const d of pending.get(module).direct_imports){edges.push([module,d]);visit(d);}return;}if(accepted.has(module)){if(seenA.has(module))return;seenA.add(module);for(const d of accepted.get(module).imports){edges.push([module,d]);visit(d);}return;}if(module.startsWith("P196."))missing.push(module);else external.add(module);}
records.forEach(r=>visit(r.module));
const list=[...seenA].map(m=>accepted.get(m)).sort((a,b)=>a.ordinal-b.ordinal);
ok("pending_exact21",records.length===21&&seenP.size===21&&pending.size===21);
ok("accepted_exact371",list.length===371&&selected.length===371);
ok("no_missing_project_import",missing.length===0,missing);
ok("exact_selected_module_order",eq(list.map(r=>r.module),selected.map(r=>r.module)));
ok("exact_selected_ordinal_order",eq(list.map(r=>r.ordinal),selected.map(r=>r.ordinal)));
for(let i=0;i<records.length;i++){const r=records[i],o=plan.targets[i+3];ok("target_"+(i+1)+"_module",r.module===o.module&&r.position===i+1);ok("target_"+(i+1)+"_imports_literal",eq(r.direct_imports,o.direct_imports));ok("target_"+(i+1)+"_resources",r.autoImplicit_false===true&&String(r.max_heartbeats)==="4000000");ok("target_"+(i+1)+"_bodies_audits",r.theorem_body_count===o.theorem_body_count&&eq(r.expected_audits,o.expected_audits));}
ok("fixed_scope_totals",records.reduce((s,r)=>s+r.theorem_body_count,0)===260&&records.reduce((s,r)=>s+r.expected_audits.length,0)===143&&records.reduce((s,r)=>s+r.source_bytes,0)===661427);
ok("fixed_scope_root",scope.targets===21&&scope.bodies===260&&scope.audits===143&&scope.source_bytes===661427&&scope.accepted_pairs===371&&scope.parent==="dc12c3299bdb63ee9ebe6a457977eb3eca5b89fd");
ok("no_pending_accepted_overlap",records.every(r=>!accepted.has(r.module)));
ok("excluded706_not_reachable",!seenA.has(core.pairs[705].module));
ok("excluded708_not_reachable",!seenA.has(core.pairs[707].module));
ok("selected709710_reachable",seenA.has(core.pairs[708].module)&&seenA.has(core.pairs[709].module));
return{checks:rows,derived:{pending:seenP.size,accepted:seenA.size,edge_count:edges.length,external:[...external].sort(),accepted_pairs:list,edges,missing}};
})
