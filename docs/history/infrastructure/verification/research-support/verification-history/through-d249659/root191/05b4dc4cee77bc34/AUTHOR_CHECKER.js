function checkSameOlderSixth(I) {
const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)();
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),N=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
const need=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail:pass?null:detail});
const exact=(id,x)=>need("identity:"+id,eq(H.pin(x.body),N(x.pin)));
const rows=x=>Array.isArray(x)?Object.fromEntries(x.map(r=>[r.module,r])):x;
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
const propBody=(s,n)=>{const d=decl(s,n);return d.slice(d.indexOf(": Prop :=")+": Prop :=".length).trimEnd();};
for(const k of ["plan","historical_union","c72_acceptance","c72_selected_source","hash_utility","declaration_utility","pre_local_overlay_plan"])exact(k,I[k]);
for(const [k,x]of Object.entries(I.parent_plans))exact("parent-plan:"+k,x);
const P=JSON.parse(I.plan.body),U=JSON.parse(I.historical_union.body),A=JSON.parse(I.parent_plans.selected.body),B=JSON.parse(I.parent_plans.older.body),V=JSON.parse(I.c72_acceptance.body),M=I.modules;
need("three-targets",M.length===3&&P.targets.length===3);
need("exact-target-order",eq(P.targets.map(x=>x.module),M.map(x=>x.module)));
for(const m of M){
for(const k of ["source","full","imported"])exact(m.key+":"+k,m[k]);
const S=m.source.body,F=m.full.body,Q=m.imported.body,t=P.targets.find(x=>x.module===m.module);
need("target-pins:"+m.key,eq(t.source,m.source.pin)&&eq(t.audit,m.full.pin)&&eq(t.imported_audit,m.imported.pin));
need("target-imports:"+m.key,eq(t.imports,imports(S)));
need("target-scope:"+m.key,t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null&&t.full_theorem_count===3&&t.predicate_bodies===1);
need("source-declaration-names:"+m.key,eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),m.contracts.map(x=>x.name))&&eq([...S.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),m.predicates.map(x=>x.name)));
need("no-unchecked-proof:"+m.key,!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|prefix)\b/.test(S));
need("fixed-options:"+m.key,S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
const endpoints=[...m.contracts.map(x=>x.endpoint),...m.predicates.map(x=>x.endpoint)];
need("query-contract:"+m.key,eq(queries(S),endpoints)&&eq(queries(F),endpoints)&&eq(queries(Q),endpoints)&&eq(m.query_counts,[4,0,4,4]));
need("audit-imports-and-scope:"+m.key,eq(imports(F),[m.module])&&eq(imports(Q),[m.module])&&F.includes("open "+m.namespace+"\n"));
for(const c of m.contracts){const d=decl(S,c.name),header=d.slice(0,d.indexOf(" := by")).trimEnd();
need("literal-source-type:"+m.key+":"+c.name,header===c.header);
need("literal-full-type-and-call:"+m.key+":"+c.name,F.includes("example"+header.slice(("theorem "+c.name).length)+" :=\n  "+c.endpoint+" "+c.arguments));
}
for(const d of m.predicates){const body=propBody(S,d.name);need("literal-predicate-body:"+m.key,body===d.body&&eq(H.pin(body),d.body_pin));need("expanded-full-body:"+m.key,F.includes(d.endpoint+" "+d.arguments+" = ("+body+"\n    ) := rfl"));}
}
const parentMap=new Map(I.parents.map(x=>[x.module,x]));
need("complete-parent-api-set",I.parents.length===6&&I.apis.length===11);
for(const p of I.parents){exact("parent-source:"+p.module,p);const r=P.providers[p.module]??P.pending_providers[p.module];need("parent-source-binding:"+p.module,!!r&&eq(N(r.source),p.pin));need("parent-import-header:"+p.module,eq(imports(p.body),r.imports));}
for(const a of I.apis){exact("API:"+a.module+"."+a.name,a);need("complete-API-body:"+a.name,decl(parentMap.get(a.module).body,a.name)===a.body);}
const hs=M[0].source.body,fs=M[1].source.body,os=M[2].source.body;
const oldH=parentMap.get("P196.Direct196Overflow.BTenNineFiveFifthEighteenSixthBounds").body;
const oldF=parentMap.get("P196.Direct196Overflow.BOneZeroFifteenTenFourteenSelectedSixthReturn").body;
const oldO=parentMap.get("P196.Direct196Overflow.BFifteenZeroSixEightSelectedSixthReturn").body;
const hBody=propBody(hs,"TenNineFiveSixthOlderAt"),oldHBody=propBody(oldH,"TenNineFiveFifthEighteenGrowingAt");
need("entire-old-H-body-literal-prefix",hBody.startsWith(oldHBody+" ∧\n"));
const fBody=propBody(fs,"OneZeroFifteenTenFourteenOlderAt"),oldFBody=propBody(oldF,"OneZeroFifteenTenFourteenSelectedSixthAt");
need("F-definition-whole-inverse",fBody.replace(I.f_definition_inverse.selected,I.f_definition_inverse.old)===oldFBody&&I.f_definition_inverse.exact_inverse);
const newFPort="_root_.Direct196Overflow.BOneZeroFifteenTenFourteenOlderReturn.OneZeroFifteenTenFourteenOlderAt";
const oldFPort="_root_.Direct196Overflow.BOneZeroFifteenTenFourteenSelectedSixthReturn.OneZeroFifteenTenFourteenSelectedSixthAt";
need("outer-definition-whole-inverse",propBody(os,"FifteenZeroSixEightOlderHistoryAt").replace(newFPort,oldFPort)===propBody(oldO,"FifteenZeroSixEightSelectedSixthHistoryAt"));
let inv=os;for(const e of I.outer_exact_edits.toReversed())inv=inv.split(e.to).join(e.from);
need("outer-whole-source-exact-inverse",inv===oldO&&I.outer_exact_edits.length===15);
for(const [now,prior,newName,oldName,newPred,oldPred]of [
[fs,oldF,"actual_one_zero_fifteen_ten_fourteen_older","actual_one_zero_fifteen_ten_fourteen_selected_sixth","OneZeroFifteenTenFourteenOlderAt","OneZeroFifteenTenFourteenSelectedSixthAt"],
[os,oldO,"actual_fifteen_zero_six_eight_older_history","actual_fifteen_zero_six_eight_selected_sixth_history","FifteenZeroSixEightOlderHistoryAt","FifteenZeroSixEightSelectedSixthHistoryAt"]]){
const d=decl(now,newName),p=decl(prior,oldName);need("caller-hypotheses-unchanged:"+newName,d.slice(0,d.indexOf(" := by")).replace(newName,oldName).replace(newPred,oldPred)===p.slice(0,p.indexOf(" := by")));
}
const phys=decl(hs,"physical_sixth_on_same_source");
need("exact-private-provider",hs.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&hs.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
need("accepted-emission-called-not-copied",phys.includes("reuseHOlderTen[growing_emission] q K 5 ad")&&!hs.includes("private theorem growing_emission"));
need("physical-width-and-bound",phys.includes("(room : 6≤K)")&&phys.includes("have bound : q 5≤18 := ad.2.2.1 5 (by omega)"));
need("physical-reflected-seam",phys.includes("carry q (K-5)=(q 5+carry q (K-6))/10")&&phys.includes("carry_bounded q K ad.2.2.1 (K-6)"));
need("physical-low-seam",phys.includes("carry q 6=q 5/10")&&phys.includes("rw [low5,Nat.add_zero]"));
need("physical-emission-normalization",phys.includes("rw [sixth,fifth,low5,far5,Nat.add_zero] at emitted"));
need("physical-conclusions",phys.includes("q 5=1+s+9*f ∧ carry q 6=f")&&phys.includes("q 5=10+s ∧ carry q 6=1")&&phys.includes("s=0 ∧ q 5=9 ∧ carry q 6=0 ∧\n      carry q (K-6)=1"));
need("free-next-far-preserved",!/\bf\s*=\s*carry q \(K-6\)/.test(phys)&&!/\bcarry q \(K-6\)\s*=\s*f\b/.test(phys));
need("same-R-physical-call",hs.includes("physical_sixth_on_same_source (columnSum e K) K b k s f adE roomK\n      bbit kbit sbit fbit mode fifth low5 far5 highF lowK highS output"));
need("same-R-older-call",hs.includes("(t-1) K b e roomK bbit canE sourceHead"));
need("same-H-and-R-in-F",fs.includes("(t-1) K b k s e bbit kbit sbit headE prior")&&!fs.includes("actual_ten_nine_five_fifth_eighteen_growing_history"));
need("same-r6-in-outer",os.includes("(t-6) R (columnSum r5 R 5) r6 small growingOld"));
need("a1-original-window-preserved",os.includes("(a=1 → 1≤columnSum r5 R 5 ∧\n      (columnSum r5 R 5≤4 ∨ columnSum r5 R 5=9))"));
for(const c of I.audit_open_corrections){need("audit-open-exact-inverse:"+c.module,c.selected.body.replace("open "+c.module.slice(5)+"\n","")===c.original.body&&c.exact_inverse);need("selected-audit-open-pin:"+c.module,eq(M.find(x=>x.module===c.module).full,c.selected));}
need("147-original-provider-count",Object.keys(U.providers).length===147);
for(const [m,r]of Object.entries(U.providers))need("literal-historical:"+m,eq(P.providers[m],r));
const inheritedPending={...rows(A.pending_providers),...Object.fromEntries(A.targets.map(r=>[r.module,r])),...rows(B.pending_providers),...Object.fromEntries(B.targets.map(r=>[r.module,r]))};
need("13-original-source-only-rows",Object.keys(inheritedPending).length===13);
for(const [m,r]of Object.entries(inheritedPending)){if(m===V.module)need("literal-consumed-C72-archive",eq(P.historical_superseded_rows[0].original_pending_row,r)&&P.pending_providers[m]===undefined);else need("literal-pending:"+m,eq(P.pending_providers[m],r));}
need("C72-reported-local-acceptance",V.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES"&&V.canonical_pool_admission===false&&V.current1073_registry_modified===false&&V.root_original_checks_passed===31&&V.root_original_checks.every(x=>x.pass));
need("C72-four-stage-contract",eq(V.ordered_original_stages.map(x=>x.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&V.ordered_original_stages.every(x=>x.status==="PASS"&&x.returncode===0)&&eq(V.original_query_counts,[0,0,4,4]));
const C=P.providers[V.module];
need("C72-exact-authority-row",C.authority.kind==="LOCAL_FOUR_GATE_VERIFIED"&&eq(C.authority.original_acceptance_record,V)&&eq(C.authority.component_acceptance,I.c72_acceptance.pin));
need("C72-exact-pairs-and-audits",eq(C.source,V.source)&&eq(C.object,V.object)&&eq(C.audit,V.predicate_audit)&&eq(C.imported_audit,V.imported_audit)&&eq(C.imports,V.imports));
need("C72-source-byte-and-header",eq(I.c72_selected_source.pin,V.source)&&eq(imports(I.c72_selected_source.body),V.imports));
for(const c of V.formal_statements){const n=c.name.split(".").at(-1),d=decl(I.c72_selected_source.body,n);need("C72-public-statement:"+n,d.slice(("theorem "+n).length,d.indexOf(" := by")).trim()===c.statement);}
const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))},G=P.graph,std=new Set(["Lean","Std"]),keys=Object.keys(G);
need("scope-counts",Object.keys(P.providers).length===148&&Object.keys(P.pending_providers).length===12&&P.target_count===3&&keys.length===163&&P.node_count===163&&P.historical_provider_count===147&&P.local_four_gate_provider_count===1);
need("graph-node-set",eq(keys.toSorted(),Object.keys(all).sort()));
let edges=0;for(const m of keys){need("graph-import:"+m,eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(x=>std.has(x)||Object.hasOwn(G,x)));edges+=G[m].filter(x=>!std.has(x)).length;}
need("graph-edges",edges===251&&P.project_import_edges===251);
const order=P.topological_order,pos=new Map(order.map((m,j)=>[m,j]));
need("topology",pos.size===163&&order.length===163&&keys.every(m=>pos.has(m)&&G[m].every(x=>std.has(x)||pos.get(x)<pos.get(m))));
for(let j=0;j<M.length;j++){const set=new Set();function walk(m){if(std.has(m)||set.has(m))return;set.add(m);G[m].forEach(walk);}walk(M[j].module);need("target-minimum:"+M[j].key,set.size===[153,156,163][j]&&eq(P.minimal_target_closures[M[j].module],order.filter(m=>set.has(m))));}
need("C72-overlay-graph-preserved",eq(P.graph,JSON.parse(I.pre_local_overlay_plan.body).graph));
const fixture=(new Function("return "+I.fixture_checker)())(I.fixtures);
need("explicit-fixtures-reproduce",eq(fixture,I.fixture_actual)&&fixture.passed===46&&fixture.failed===0&&fixture.profile_enumeration===false&&fixture.occurrence_claim===false);
need("zero-execution-actions",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.profile_enumerations===0&&P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
return {schema:"p196-fourth8-same-older-sixth-author-actual-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_GRAPH_CHECKS_SOURCE_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source_only:true,native_actions:0,provider_replays:0,object_acquisitions:0,profile_enumerations:0};
}