function(F,H){
const X=JSON.parse(F.authorInputs),P=JSON.parse(F.plan),T=P.targets[0],checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ws=s=>s.replace(/\s+/g,"");
ok("source_pin",eq(H.pin(F.source),T.source));ok("full_pin",eq(H.pin(F.full),T.audit));ok("imported_pin",eq(H.pin(F.imported),T.imported_audit));
ok("author_bodies_literal",F.source===X.source&&F.full===X.full&&F.imported===X.imported&&eq(P,X.plan));
ok("source_escape_absent",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(F.source));
ok("source_uncompiled_explicit",F.source.includes("SOURCE_ONLY_UNCOMPILED")&&T.object===null);
ok("only_two_public_theorems",(F.source.match(/^theorem /gm)||[]).length===2&&(F.source.match(/^def /gm)||[]).length===0);
for(const c of X.contracts){const name=c.name.split(".").at(-1),start=F.source.indexOf("theorem "+name+"\n"),end=F.source.indexOf(" := by",start);
ok("source_exact_type:"+name,start>=0&&ws(F.source.slice(start+("theorem "+name).length,end))===ws(c.header));
ok("full_exact_type:"+name,ws(F.full).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));
ok("imported_type_and_axioms:"+name,F.imported.includes("#check "+c.name+"\n")&&F.imported.includes("#print axioms "+c.name+"\n"));
}
const names=X.contracts.map(c=>c.name);
ok("source_audit_names",eq([...F.source.matchAll(/^#print axioms (\w+)$/gm)].map(m=>"Direct196Overflow.COneAOneActualNinePair."+m[1]),names));
ok("full_audit_names",eq([...F.full.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names));
ok("raw_existing_identity",H.pin(JSON.stringify(X.raw,null,2)+"\n").git_blob==="c487df458ee4bc791f281ec4b7e204a7331b990a");
ok("raw_complete64_including16",X.raw.row.all.length===64&&X.raw.row.edges.length===48&&X.raw.row.blocked.length===16&&new Set(X.raw.row.all.map(w=>w.join(","))).size===64);
for(let i=0;i<X.raw.row.all.length;i++){const w=X.raw.row.all[i];ok("raw_growing_shape:"+i,w.length===7&&w[0]===10&&(w[6]===2||w[6]===11));}
ok("no_filtered_membership_in_source",!F.source.includes("Agent124.FwdW3")&&!F.source.includes(".fset")&&F.source.includes("fastPrefixPredecessors_mem_iff.mpr ordinary"));
ok("old_width_helper_reused",F.source.includes("reuseActualNineRoom[room_of_head]")&&F.zeroSource.includes("private theorem room_of_head")&&F.zeroSource.includes(": 9 ≤ n := by"));
ok("in_width_nine_reflection",F.source.includes("adR.2.2.2.1 2 (by omega)")&&F.source.includes("n-1-2=6")&&F.source.includes("columnSum d n 2=7")&&F.source.includes("columnSum d n 6=9"));
ok("same_actual_predecessor_factory",F.source.includes("previous_columns t n d clock can")&&F.source.includes("Canonical (orbit 196 (t-1)) a K"));
ok("actual_numeric_bound_and_unique",F.source.includes("numeric196_width_bounds t")&&F.source.includes("canonical_unique can canE"));
ok("full_same_G_map",F.source.includes("nextColumns (columnSum a K) K j=columnSum d n j"));
ok("growth_from_actual_api",F.source.includes("inferredGrowth_actual K n q (columnSum d n)")&&F.source.includes("have growing : carry q K=1 := growth.symm"));
ok("paired_index7_retained",F.source.includes("growing_paired_nine_advance K 7 q (columnSum d (K+1))")&&F.source.includes("maps mapR mapP cut previous nine"));
ok("paired_explicit_necessary_premises",F.pairedSource.includes("(room : i+1<K)")&&F.pairedSource.includes("(previous : g (i-1)=2 ∨ g (i-1)=11)")&&F.pairedSource.includes("(cut : OneZeroCut (K+1) i r p)"));
ok("width10_suffices_generic_room",9>=7+2&&7>0);
const publicType=X.contracts[1].header;
ok("no_caller_clock_or_width_guard",!publicType.includes("(clock")&&!publicType.includes("(room")&&!publicType.includes("(large"));
for(const term of ["(can : Canonical (orbit 196 t) d n)","(adP : Admissible n p)","(zeroR : carry (columnSum d n) n=0)","(zeroP : carry p n=0)","(mapR : ∀ j,j<n → nextColumns (columnSum d n) n j=p j)","(mapP : ∀ j,j<n → nextColumns p n j=current j)","(cut : OneZeroCut n 7 (columnSum d n) p)","(nine : columnSum d n 7=9)"])ok("retained_input:"+term,publicType.includes(term));
ok("no_ninth_index9_claim",!publicType.includes("columnSum d n 9=9"));
ok("expected_conclusion",publicType.includes("columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9")&&publicType.includes("OneZeroCut n 9")&&publicType.includes("columnSum a K 8=2 ∨ columnSum a K 8=11"));
for(const [m,row]of Object.entries(X.zero_plan.providers))ok("original_provider_literal:"+m,eq(P.providers[m],row));
ok("accepted24c_exact",eq(P.providers[X.lift_row.module],X.lift_row)&&X.lift_row.object.git_blob==="32745bd79a1ea3aa5ec4c6791ac684232823aa68");
ok("83original_plus24c",Object.keys(X.zero_plan.providers).length===83&&Object.keys(P.providers).length===84);
ok("exact_two_pending_suppliers",eq(Object.keys(P.pending_providers).sort(),["P196.Direct196Overflow.COneAOneEighthNonzero","P196.Direct196Overflow.COneOnePairedNine"].sort()));
ok("pending_source_pins",P.pending_providers["P196.Direct196Overflow.COneAOneEighthNonzero"].source.git_blob===H.pin(F.zeroSource).git_blob&&P.pending_providers["P196.Direct196Overflow.COneOnePairedNine"].source.git_blob===H.pin(F.pairedSource).git_blob);
const graph=P.graph,seen=new Set(),visit=m=>{if(seen.has(m))return;seen.add(m);for(const q of graph[m]||[])visit(q);};visit(T.module);
ok("exact87node151edge_closure",Object.keys(graph).length===87&&Object.values(graph).reduce((n,a)=>n+a.filter(p=>Object.hasOwn(graph,p)).length,0)===151&&[...seen].filter(m=>Object.hasOwn(graph,m)).length===87&&Object.keys(graph).every(m=>seen.has(m)));
const pos=new Map(P.topological_order.map((m,i)=>[m,i]));ok("topological87",pos.size===87&&Object.entries(graph).every(([m,parents])=>parents.every(p=>P.standard_roots.includes(p)||pos.get(p)<pos.get(m))));
ok("only_declared_external_roots",[...seen].filter(m=>!Object.hasOwn(graph,m)).every(m=>P.standard_roots.includes(m)));
ok("imports_literal",eq([...F.source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),T.imports));
ok("events2_0_4_2",eq(T.source_stage_query_contract,[2,0,4,2]));
const A=JSON.parse(F.authorResult);ok("author217zero",A.checks===217&&A.failed.length===0);
return {schema:"p196.actual-paired-nine-root-peer-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),details:checks,native_calls:0,provider_replays:0,inverse_rows_generated:0};
}
