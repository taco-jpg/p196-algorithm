function compareLocalCycle(inputs,H){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pinCore=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 function decls(raw){const s=strip(raw),m=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)],out={};
  for(let i=0;i<m.length;i++){let x=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length);x=x.split(/\n(?:end |#)/)[0].trim();const start=m[i][0].length,j=x.indexOf(":=");if(j<0){out[m[i][3]]={kind:m[i][2],private:!!m[i][1],header:x.slice(start).trim(),body:"",equationStyle:true};continue;}out[m[i][3]]={kind:m[i][2],private:!!m[i][1],header:x.slice(start,j).trim(),body:x.slice(j+2).trim()};}return out;}
 function binders(header){let depth=0;for(let i=0;i<header.length;i++){const c=header[i];if("({[".includes(c))depth++;if(")}]".includes(c))depth--;if(c===":"&&depth===0)return header.slice(0,i).trim();}throw Error("No result type");}
 const source=inputs.source,full=inputs.full,imported=inputs.imported,p=JSON.parse(inputs.plan),old=JSON.parse(inputs.oldPlan),stage=JSON.parse(inputs.preZeroPlan),data=JSON.parse(inputs.data),bindings=JSON.parse(inputs.bindings),parents=[JSON.parse(inputs.parent0),JSON.parse(inputs.parent1)],target=p.targets[0],ds=decls(source),pub=Object.entries(ds).filter(([k,v])=>!v.private);
 for(const k of["source","audit","imported_audit"]){const key={source:"source",audit:"full",imported_audit:"imported"}[k];add("selected-pin:"+key,same(pinCore(H.pin(inputs[key])),pinCore(target[k])));}
 add("target-only",p.targets.length===1&&target.module==="P196.Direct196Overflow.BCZeroSevenLocalCycle");
 add("source-imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),target.imports));
 add("full-import",full.startsWith("import "+target.module+"\n"));
 add("imported-import",imported.startsWith("import "+target.module+"\n"));
 add("public-counts",pub.filter(([k,v])=>v.kind==="def").length===6&&pub.filter(([k,v])=>v.kind==="theorem").length===6);
 add("private-helper-count",Object.values(ds).filter(v=>v.private).length===5);
 add("decl-name-order",same(pub.map(([k,v])=>"Direct196Overflow.BCZeroSevenLocalCycle."+k),target.query_names));
 for(const c of target.contracts){const name=c.name.split(".").at(-1),d=ds[name];add("header:"+name,!!d&&norm(d.header)===norm(c.header)&&d.kind===(c.kind==="definition"?"def":"theorem")&&!d.private);
  if(c.kind==="definition"){add("body:"+name,norm(d.body)===norm(c.body));const e="example "+binders(c.header)+" : "+c.name+(c.arguments?" "+c.arguments:"")+" = ("+c.body+") := rfl";add("full-body-example:"+name,norm(full).includes(norm(e)));}
  else{const e="example "+c.header+" := "+c.name+(c.arguments?" "+c.arguments:"");add("full-type-example:"+name,norm(full).includes(norm(e)));}}
 const queries=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 for(const [k,s]of[["source",source],["full",full],["imported",imported]])add("axiom-query-order:"+k,same(queries(s),target.query_names));
 add("imported-check-order",same([...imported.matchAll(/^#check (\S+)$/gm)].map(x=>x[1]),target.query_names));
 add("full-example-count",([...full.matchAll(/^example\b/gm)]).length===12);
 add("finite-kernel-check-count",([...strip(source).matchAll(/decide \+kernel/g)]).length===2);
 add("no-placeholder-or-extra-axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(strip(source)));
 add("only-owned-namespace",same([...source.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),["Direct196Overflow.BCZeroSevenLocalCycle"]));
 add("source-only-status",p.status==="SOURCE_ONLY_UNCOMPILED"&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 const er=JSON.parse(ds.entryRows.body),cr=JSON.parse(ds.cycleRows.body);
 add("entry-literal-data",same(er,data.entry));add("cycle-literal-data",same(cr,data.cycle));
 add("entry-cardinality",er.length===48&&data.entry_edges===47);
 add("cycle-cardinality",cr.length===200&&data.cycle_edges===199);
 add("width-seven",er.concat(cr).every(w=>w.length===7));
 add("digits-bounded",er.concat(cr).every(w=>w.every(v=>Number.isInteger(v)&&0<=v&&v<=18)));
 add("root-literal",same(er[0],[1,7,7,8,14,11,9]));
 add("entry-end-cycle-start",same(er[47],cr[0]));
 add("cycle-closed",same(cr[199],cr[0]));
 add("entry-getD",norm(ds.entryAt.body)==="entryRows.getD i []");
 add("cycle-getD",norm(ds.cycleAt.body)==="cycleRows.getD i []");
 add("original-filter-predicate",norm(ds.FilteredEdge.body)==="LongCompatible p q ∧ Mem Agent124.FwdW3.fset (q.take 3)");
 add("original-filter-enumerator",norm(ds.filteredPred.body)==="(fastPrefixPredecessors p).filter (fun q => (lookupC Agent124.FwdW3.fset (wordCode (q.take 3))).isSome)");
 add("retained-data-qualification",data.qualification.includes("No actual-orbit cycle"));
 const originalDecl=decls(inputs.originalCertificate),fastDecl=decls(inputs.originalFast),forwardDecl=decls(inputs.originalForward);
 add("original-BackPath-step",norm(inputs.originalCertificate).includes("R p q → BackPath R n q z → BackPath R (n + 1) p z"));
 add("original-checked-rank-API",norm(originalDecl.backPath_length_le.header).includes("(path : BackPath R n p z) (hp : lookup tree p = some r) (hr : r ≤ bound) : n ≤ bound"));
 add("original-fast-iff",norm(fastDecl.mem_fastPrefixPredecessors_iff.header)==="{p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ LongCompatible p s");
 add("original-Mem-definition",norm(forwardDecl.Mem.body)==="(lookupC t (wordCode w)).isSome = true");
 add("complete-filter-proof",norm(ds.no_rank_certificate.body).includes("exact ⟨mem_fastPrefixPredecessors_iff.mpr edge.1,edge.2⟩"));
 add("rank-bound-join",norm(ds.no_rank_certificate.body).includes("backPath_length_le checked complete path root (Nat.le_refl r)"));
 add("rank-witness-length",norm(ds.no_rank_certificate.body).includes("append_path entry_backPath (repeated_cycle (r+1))"));
 add("ZERO-ADD-01-one-span",source.split("simpa only [Nat.zero_add] using right").length===2&&source.replace("simpa only [Nat.zero_add] using right","exact right")===inputs.preZeroSource);
 const reverted=JSON.parse(inputs.plan);reverted.targets[0].source=stage.targets[0].source;
 add("ZERO-ADD-01-plan-only-pin",same(reverted,stage));
 const restoredStage=JSON.parse(inputs.preZeroPlan);restoredStage.targets[0].source_stage_query_contract=[12,6,12,12];delete restoredStage.targets[0].query_contract_qualification;
 add("STAGE-01-exact-metadata-delta",same(restoredStage,old));
 add("selected-stage-contract",same(target.source_stage_query_contract,[12,0,12,12])&&target.full_theorem_count===6&&target.predicate_bodies===6);
 add("stage-qualification-present",target.query_contract_qualification==="Twelve source axiom queries, zero checker-stage queries, twelve full-audit queries, twelve imported-audit queries. Full audit separately checks six definition bodies and six theorem types.");
 const providers=Object.entries(p.providers),nodes=Object.keys(p.graph),indices=new Map(p.topological_order.map((n,i)=>[n,i]));
 add("plan-counts",providers.length===25&&Object.keys(p.pending_providers).length===0&&nodes.length===26&&p.node_count===26&&p.provider_count===25&&p.pending_provider_count===0);
 add("topological-nodes",indices.size===26&&nodes.every(n=>indices.has(n)));
 let edges=0;for(const[n,deps]of Object.entries(p.graph)){const rec=p.providers[n]??target;add("graph-imports:"+n,same(deps,rec.imports));for(const d of deps)if(d.startsWith("P196.")){edges++;add("topological-edge:"+n+"->"+d,indices.has(d)&&indices.get(d)<indices.get(n));}else add("standard-import:"+n,p.standard_roots.includes(d));}
 add("edge-count",edges===43&&p.project_import_edges===43);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of p.graph[n]??[])if(d.startsWith("P196."))visit(d);}visit(target.module);
 add("all-reachable",seen.size===26&&p.reachable_node_count===26&&nodes.every(n=>seen.has(n)));
 for(const[n,v]of providers){const b=bindings[n],parent=parents.find(z=>z.providers[n]);add("literal-parent:"+n,!!parent&&same(v,parent.providers[n]));add("original-source:"+n,!!b&&b.source_sha256===v.source.sha256);add("original-object:"+n,!!b&&b.object_sha256===v.object.sha256);add("original-imports:"+n,!!b&&same(b.imports,v.imports));add("original-no-replay:"+n,!!b&&b.new_compilation===false&&b.new_replay===false);}
 add("zero-plan-executions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0);

 for(const[key,module]of[["originalCertificate","P196.Agent104P620Witness.PrefixCertificate"],["originalFast","P196.Agent104P620Witness.FastInverse"],["originalForward","P196.Agent124ForwardInvariant.Agent124Forward"]])add("read-original-source-pin:"+key,same(pinCore(H.pin(inputs[key])),pinCore(p.providers[module].source)));
 const cached=JSON.parse(inputs.cachedAuthorResult);
 add("cached-author-witness-pin",same(pinCore(cached.witness),pinCore(H.pin(inputs.data))));
 add("cached-author-source-pin",same(pinCore(cached.selected_source),pinCore(target.source)));
 add("cached-author-plan-pin",same(pinCore(cached.selected_plan),pinCore(H.pin(inputs.plan))));
 add("cached-author-counts",cached.edge_and_filter_checks===492&&cached.failures===0&&cached.entry_edges===47&&cached.cycle_edges===199);
 add("cached-author-qualification",cached.early_or_actual===false&&cached.qualification==="492 cached edge/filter comparisons. No inverse enumeration or original finite proof replay; not Lean acceptance.");

 return{schema:"P196_CZERO_SEVEN_LOCAL_CYCLE_INDEPENDENT_COMPARISON_V1",comparisons:checks.length,failed:checks.filter(c=>!c.pass).length,checks,inverse_evaluations:0,orbit_evaluations:0,original_table_evaluations:0,lean_executions:0,qualification:"Source/API/data identity and topology review only. No finite edge proof, table proof, or native Lean claim."};
}
return compareLocalCycle;
