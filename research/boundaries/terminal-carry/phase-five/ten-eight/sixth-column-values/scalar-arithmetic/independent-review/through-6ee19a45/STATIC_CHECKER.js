function checkSixthPure(x,textPin){
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const raw=x.source.raw,work=x.work,ns="W20ScalarT240.Terminal5TenEightSixthValues";
 const imports=Array.from(raw.matchAll(/^import (.+)$/gm),m=>m[1]);
 const audits=Array.from(raw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
 ck("source.hash",pin(textPin(raw),x.source.pin));
 ck("work.source_hash",pin(work.source,x.source.pin));
 ck("work.full_source",work.source_text===raw);
 ck("source.import",eq(imports,["P196.W20ScalarT240.Terminal76BoundaryAlgebra"]));
 ck("source.namespace",raw.includes("namespace "+ns)&&raw.includes("end "+ns));
 ck("source.uncompiled",work.status==="SOURCE_ONLY_UNCOMPILED"&&work.lean_execution===false);
 ck("source.audits_order",eq(audits,work.audits)&&audits.length===12);
 ck("source.no_escape",!/\b(sorry|admit|unsafe|native_decide|run_tac|axiom)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
 ck("source.four_kernel_proofs",(raw.match(/decide \+kernel/g)||[]).length===4);
 ck("source.fin4",raw.includes("(k : Fin 4)"));
 ck("source.fin19",raw.includes("(y : Fin 19)"));
 ck("source.sixteen_bits",raw.includes("(A B C D E F G H I J K L M N O P : Fin 2)"));
 ck("source.new_coefficients",raw.includes("def row5 (w x y : Nat) : List Nat := [7,10,8,w,x,y]"));
 const declared=Array.from(raw.matchAll(/^(?:(private)\s+)?(def|theorem|instance)\s+([A-Za-z_][A-Za-z0-9_']*)?/gm));
 const stop=raw.indexOf("#print axioms");const decls=declared.map((m,i)=>{
   const end=i+1<declared.length?declared[i+1].index:stop;
   const full=raw.slice(m.index,end).trimEnd()+"\n",kind=m[2];
   const cut=kind==="theorem"||kind==="instance"?full.search(/:=\s*by\b/):full.indexOf(":=");
   return {name:m[3]||"anonymous_instance_"+(declared.slice(0,i+1).filter(z=>z[2]==="instance").length),kind,visibility:m[1]?"private":"public",source_start_utf16:m.index,full_declaration:full,full_type:full.slice(0,cut).trimEnd(),source:x.source.pin};
 });
 for(const d of decls){ck("decl.nonempty_type."+d.name,d.full_type.length>0);ck("decl.span."+d.name,raw.startsWith(d.full_declaration,d.source_start_utf16));}
 ck("declarations.named_count",decls.filter(d=>d.kind!=="instance").length===41);
 ck("declarations.instances",decls.filter(d=>d.kind==="instance").length===4);
 for(const n of audits)ck("audit.public."+n,decls.some(d=>d.name===n&&d.kind==="theorem"&&d.visibility==="public"));
 const R=new Map(x.registry.map(r=>[r.module,r]));
 ck("provider_count",x.providers.length===6);
 for(const p of x.providers){const r=R.get(p.module);ck("provider.hash."+p.module,pin(textPin(p.full_source),p.source));ck("provider.accepted."+p.module,!!r&&pin(r.source,p.source));ck("provider.imports."+p.module,!!r&&eq(r.imports,p.imports));}
 const W=new Map(x.providers.map(p=>[p.module,p]));
 for(const d of x.retained_contracts){const p=W.get(d.module),key=d.module+"."+d.name;ck("retained.body."+key,!!p&&p.full_source.startsWith(d.full_declaration,d.source_start_utf16));ck("retained.hash."+key,pin(textPin(d.full_declaration),d.declaration_identity));ck("retained.type."+key,d.full_type.length>0&&d.full_declaration.startsWith(d.full_type));}
 for(const t of [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20])ck("step_index."+t,decls.find(d=>d.name==="row"+(t+1))?.full_declaration.includes("step "+t+" "));
 for(const name of ["allFourBits","all_four_bits_elim","phase9_from_seam","phase13_from_seam","phase17_from_seam"]){
   const prior=x.prior_declarations.find(d=>d.name===name);
   const current=decls.find(d=>d.name===name);
   ck("reuse.logical_body."+name,!!prior&&!!current&&prior.full_declaration.trim()===current.full_declaration.trim());
 }
 ck("gate9.fourth_bound",decls.find(d=>d.name==="Gate9").full_declaration.includes("(row11 q a b).getD 3 0≤7"));
 const g17=decls.find(d=>d.name==="Gate17").full_declaration;
 ck("gate17.phase19",g17.includes("[6,7,9] ∨ (row19 q a b).take 3 = [6,7,14]"));
 ck("gate17.phase20",g17.includes("(row20 q a b c).take 3 = [12,15,9]"));
 ck("gate17.phase21",g17.includes("(row21 q a b c d).take 2 = [9,5]"));
 const allowedText=decls.find(d=>d.name==="allowed").full_declaration;
 const literalAllowed=Array.from(allowedText.matchAll(/\[([0-9, ]+)\]/g),m=>m[1].split(",").map(Number));
 ck("allowed.literal_sets",eq(literalAllowed,work.allowed));
 ck("branchW.literal_mapping",decls.find(d=>d.name==="branchW").full_declaration.includes("if k.val<2 then 6 else 7"));
 ck("branchX.literal_mapping",decls.find(d=>d.name==="branchX").full_declaration.includes("if k.val=1 then 6 else if k.val=3 then 5 else 1"));
 ck("branches.pair_mapping",eq(work.pairs,[[6,1],[6,6],[7,1],[7,5]]));
 for(const [i,name]of ["six_one_sixth_values","six_six_sixth_values","seven_one_sixth_values","seven_five_sixth_values"].entries()){
   const d=decls.find(d=>d.name===name);
   ck("specialization."+name,d.full_declaration.includes("exact indexed_sixth_values "+i+" y A B C D E F G H I J K L M N O P g5 g9 g13 g17"));
   ck("specialization.membership."+name,d.full_type.includes("y.val∈["+work.allowed[i].join(",")+"]"));
 }
 ck("work.exclusions",work.excluded_triples.length===28&&work.new_exclusions===28);
 ck("work.allowed_count",work.allowed.reduce((n,r)=>n+r.length,0)===48&&work.retained_candidate_triples===48);
 ck("replication.excluded_exact",eq(x.replication.excluded_triples,work.excluded_triples));
 ck("replication.counts_exact",eq(x.replication.layers.map(({table_exact_as_set,...r})=>r),work.seam_counts));
 ck("replication.exact_tables",x.replication.layers.every(r=>r.table_exact_as_set));
 ck("replication.zero_counterexamples",x.replication.counterexamples.length===0&&x.replication.invariant_failures.length===0);
 ck("current.not_accepted",!R.has(work.module));
 ck("current.not_consumed",!x.ledger.consumed_source_ids.includes(x.source.pin.git_blob));
 ck("current.not_selected",!x.selection.subjects.some(s=>s.source.git_blob===x.source.pin.git_blob||s.module===work.module));
 return {schema:"P196_SIXTH_VALUES_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.ok),own_declarations:decls};
}
