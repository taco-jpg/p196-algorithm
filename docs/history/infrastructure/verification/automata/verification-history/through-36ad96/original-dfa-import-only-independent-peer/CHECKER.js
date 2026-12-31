function reviewDfaImportOnly(I,H){
 const checks=[];const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(name,a,b)=>checks.push({name,pass:stable(a)===stable(b)}),ok=(name,a)=>checks.push({name,pass:!!a});
 const iv=I.inverse,m=I.manifest,b=I.batch,f=I.fresh;
 eq("old.identity",H.textPin(I.old),iv.before);eq("new.identity",H.textPin(I.current),iv.after);
 ok("old.import_prefix",I.old.startsWith(iv.old_import));ok("new.import_prefix",I.current.startsWith(iv.new_imports));
 eq("whole.forward",iv.new_imports+I.old.slice(iv.old_import.length),I.current);
 eq("whole.reverse",iv.old_import+I.current.slice(iv.new_imports.length),I.old);
 eq("whole.suffix",I.old.slice(iv.old_import.length),I.current.slice(iv.new_imports.length));
 eq("imports.old",I.old.split("\n").filter(x=>x.startsWith("import ")),["import P196.Agent107FoldedTransducer.Agent107TransducerGraph"]);
 eq("imports.current",I.current.split("\n").filter(x=>x.startsWith("import ")),["import P196.Agent107FoldedTransducer.Agent107TransducerOutput","import P196.Agent107FoldedTransducer.Agent107TransducerTablesData"]);
 for(const [name,raw,pin] of I.providers)eq("provider."+name,H.textPin(raw),pin);
 const declarations=[...I.old.matchAll(/^(?:@\[[^\n]*\]\s*)?(structure|def|theorem)\s+([^\s({:]+)/gm)].map(x=>({kind:x[1],name:x[2]}));
 eq("decl.count",declarations.length,10);
 eq("decl.list",declarations,[{kind:"structure",name:"DFA"},{kind:"def",name:"start"},{kind:"def",name:"run"},{kind:"def",name:"accepts"},{kind:"theorem",name:"run_nil"},{kind:"theorem",name:"run_cons"},{kind:"theorem",name:"run_append"},{kind:"theorem",name:"run_singleton"},{kind:"theorem",name:"run_ofFn_succ"},{kind:"structure",name:"Horn"}]);
 const audits=raw=>raw.split("\n").filter(x=>x.startsWith("#print axioms "));
 eq("audits.full",audits(I.current),audits(I.old));eq("audits.count",audits(I.current).length,5);
 eq("options.literal",I.current.split("\n").filter(x=>x.startsWith("set_option ")),I.old.split("\n").filter(x=>x.startsWith("set_option ")));
 for(const text of ["positive : 0 < N","step : Fin N → Nat → Fin N","final : Fin N → Option Nat → Bool","xs.foldl M.step a","M.final (M.run M.start w.pairs) w.center = true","R (initial h) M.start M.start","∀ e ∈ Table.edges","R e.source a b → R e.target (M.step a e.input) (M.step b e.output)","∀ r ∈ Table.terminals","M.final (M.run b r.extra.toList) r.outputCenter = true","simp [run, List.foldl_append]","rw [ofFn_append_last, M.run_append, M.run_singleton]"])ok("unchanged.semantic."+text.slice(0,40),I.current.includes(text));
 eq("supplier.output",iv.direct_original_suppliers[0],m.build_order[4].source);eq("supplier.data",iv.direct_original_suppliers[1],m.build_order[6].source);
 const rows=new Map(f.rows.map(r=>[r.module,r])),order=[0,1,2,4,6],seen=new Set(["Std","Lean"]);
 for(const i of order){
   const t=m.build_order[i],r=rows.get(t.module),result=b.results.find(x=>x.index===i);
   ok("fresh.exists."+i,!!r);eq("fresh.source."+i,r.fresh.source,t.source);
   eq("fresh.index."+i,r.fresh.index,i);eq("fresh.batch_source."+i,result.source,t.source);
   eq("fresh.batch_status."+i,result.status,"PASS");eq("fresh.usable."+i,result.usable_fresh_object,true);
   eq("fresh.object."+i,result.original.candidate_object,r.fresh.object);
   eq("fresh.original_calls."+i,result.original.dependency_cache_compiler_invocations,1);
   eq("fresh.new_guard_calls."+i,result.original.new_guard_source_compiler_invocations,0);
   for(const dep of t.imports)ok("fresh.topology."+i+"."+dep,seen.has(dep));
   seen.add(t.module);
 }
 for(const module of ["P196.Agent107FoldedTransducer.Agent107TransducerOutput","P196.Agent107FoldedTransducer.Agent107TransducerTablesData"])ok("new.direct_available."+module,seen.has(module));
 for(const i of [7,8,9,10])ok("excluded.dependency."+i,!order.includes(i));
 eq("batch.exact_run",b.run_id,52932851288);eq("batch.attempt",b.attempt,1);eq("batch.original_head",b.head,"56565d7b06b2dcefe605af6047f0139a7272a8fd");
 eq("batch.results",b.results.length,8);eq("batch.passes",b.results.filter(x=>x.status==="PASS").length,7);eq("batch.new_guard_calls",b.new_guard_source_compiler_invocations,0);
 const dfa=b.uninvoked.find(x=>x.index===11);eq("dfa.uninvoked",dfa.status,"EXPLICIT_UNINVOKED");eq("dfa.old_source_uninvoked",dfa.source,iv.before);eq("dfa.original_calls",dfa.compiler_invocations,0);
 for(const i of [12,13,14,15,16]){const r=b.uninvoked.find(x=>x.index===i);eq("downstream.uninvoked."+i,r.status,"EXPLICIT_UNINVOKED");eq("downstream.calls."+i,r.compiler_invocations,0);}
 eq("failed.TablesChecks.source",I.oom.source,m.build_order[7].source);eq("failed.TablesChecks.status",I.oom.status,"REJECTED");eq("failed.TablesChecks.adoptable",I.oom.adoptable_object,false);
 eq("failed.limits",I.oom.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});
 for(const [name,body] of [["Core",I.core],["Product",I.product],["Numeric",I.numeric],["Recognizer",I.recognizer],["GuardedDFA",I.guarded]])ok("no.Graph_reference."+name,!/\b(?:Table\.(?:edge_sound|transition_complete|terminal_sound|terminal_complete)|graphAccepts_iff_accepts|indexed_numeric_realizable|accepting_numeric_realizable|reachable_iff_mem_states)\b/.test(body));
 for(const [name,raw,pin] of I.downstream)eq("downstream.unchanged."+name,H.textPin(raw),pin);
 eq("source.definitions_removed",iv.definitions_removed,0);eq("source.proofs_changed",iv.proofs_changed,0);eq("source.checker_change",iv.original_checker_source_changes,0);eq("source.limits_change",iv.limits_changed,false);
 return {schema:"P196_DFA_IMPORT_ONLY_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_provider_or_control_execution:0};
}
