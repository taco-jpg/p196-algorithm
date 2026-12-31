function review5910159(I) {
const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)();
const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pid=p=>p.git_blob??p.blob;
function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
function exact(id,x){const p=H.pin(x.body);need("identity:"+id,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===pid(x.pin),{expected:x.pin,actual:p});}
for(const k of ["source","full","imported","plan","historical_union","local_provider","original_acceptance","saved_cells","initial_source","append_record","original_source","original_plan","finding","hash_utility","declaration_utility"])exact(k,I[k]);
const S=I.source.body,F=I.full.body,A=I.imported.body,P=JSON.parse(I.plan.body),U=JSON.parse(I.historical_union.body),L=JSON.parse(I.local_provider.body),V=JSON.parse(I.original_acceptance.body);
const mod="P196.Direct196Overflow.BFiveNineTenFifteenNineGrowing",ns="Direct196Overflow.BFiveNineTenFifteenNineGrowing";
const names=["actual_fourteen_four_six_nine_parameters","previous_five_nine_ten_fifteen_nine_growing_restrictions","previous_five_nine_ten_fifteen_nine_nine_growing_source"],ends=names.map(x=>ns+"."+x);
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
need("exact-public-names",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),names));
need("no-definitions-or-bypass",!/^def\s/m.test(S)&&!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
need("source-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
need("queries",eq([queries(S).length,0,queries(A).length,queries(F).length],[0,0,3,3])&&eq(queries(A),ends)&&eq(queries(F),ends));
need("audit-imports",eq(imports(F),[mod])&&eq(imports(A),[mod]));
const ex=[...F.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)/gm)];need("full-audit-three",ex.length===3);
for(let j=0;j<3;j++){const n=names[j],d=decl(S,n),h=d.slice(0,d.indexOf(" := by")).trimEnd(),o=decl(I.original_source.body,n),oh=o.slice(0,o.indexOf(" := by")).trimEnd();
need("header:"+n,h===I.author_contracts[j].header&&h===oh);
need("full-header:"+n,ex[j]?.[1]===h.slice(("theorem "+n).length));
need("full-call:"+n,ex[j]?.[2]===ends[j]+" "+I.author_contracts[j].arguments);
need("no-added-clock:"+n,!/\b(?:100|102|109)\s*≤/.test(h));}
const T=P.targets[0],rows=P.providers,old=U.providers;
need("one-target",P.targets.length===1&&T.module===mod);
for(const [key,src] of [["source","source"],["audit","full"],["imported_audit","imported"]])need("target-"+key,eq(T[key],I[src].pin));
need("target-imports",eq(T.imports,imports(S)));
need("target-contract",eq(T.theorem_endpoints,ends)&&T.full_theorem_count===3&&T.predicate_bodies===0&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("provider-counts",Object.keys(old).length===147&&Object.keys(rows).length===148&&Object.keys(P.pending_providers).length===0);
for(const [m,r] of Object.entries(old))need("literal-historical:"+m,eq(rows[m],r));
need("literal-local-provider",eq(rows[L.module],L));
need("authority-counts",P.historical_provider_count===147&&P.local_four_gate_provider_count===1&&P.pending_provider_count===0);
need("basis-identities",eq(P.literal_provider_basis.historical_union,I.historical_union.pin)&&eq(P.literal_provider_basis.local_row,I.local_provider.pin));
need("local-whole-acceptance",eq(L.authority.original_acceptance_record,V)&&eq(L.authority.component_acceptance,I.original_acceptance.pin));
need("local-scope",L.authority.kind==="LOCAL_FOUR_GATE_VERIFIED"&&V.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES"&&L.authority.canonical_pool_admission===false&&L.authority.current1073_registry_modified===false&&V.canonical_pool_admission===false&&V.current1073_registry_modified===false);
need("local-source-object",eq(L.source,V.source)&&eq(L.object,V.object)&&eq(L.imported_audit,V.imported_audit));
need("local-axioms",eq(V.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(L.authority.allowed_axioms,V.allowed_axioms));
need("local-stages-whole",eq(L.authority.ordered_original_stages,V.ordered_original_stages)&&eq(L.authority.original_query_counts,[0,0,2,2]));
const kinds=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
for(let j=0;j<4;j++){const s=V.ordered_original_stages[j];need("local-original-stage:"+j,s.index===j&&s.kind===kinds[j]&&s.status==="PASS"&&s.returncode===0&&s.protected_unchanged===true&&s.query_outputs===[0,0,2,2][j]);}

const G=P.graph,nodes=Object.keys(G),std=new Set(["Lean","Std"]),all={...rows,[T.module]:T};
need("graph-nodes",nodes.length===149&&P.node_count===149&&Object.keys(all).length===149);
let edges=0;for(const m of nodes){need("graph-imports:"+m,!!all[m]&&eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(x=>std.has(x)||Object.hasOwn(G,x)));edges+=G[m].filter(x=>!std.has(x)).length;}
need("graph-edges",edges===224&&P.project_import_edges===224);
const order=P.topological_order,pos=new Map(order.map((m,j)=>[m,j]));
need("topology-nodes",order.length===149&&new Set(order).size===149&&nodes.every(x=>pos.has(x)));
need("topology-edges",nodes.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
const visit=new Set();function reach(m){if(visit.has(m))return;visit.add(m);for(const d of G[m])if(!std.has(d))reach(d);}reach(mod);
need("minimal-closure",visit.size===135&&eq(order.filter(x=>visit.has(x)),P.minimal_target_closures[mod]));
const byModule=new Map(I.suppliers.map(x=>[x.module,x]));
for(const s of I.suppliers){exact("supplier:"+s.module,s);need("supplier-row:"+s.module,rows[s.module]&&pid(rows[s.module].source)===s.pin.git_blob&&rows[s.module].source.sha256===s.pin.sha256&&rows[s.module].source.bytes===s.pin.bytes);need("supplier-import-header:"+s.module,eq(imports(s.body),G[s.module]));}
for(const a of I.apis){exact("api:"+a.module+"."+a.name,a);need("whole-api-body:"+a.module+"."+a.name,byModule.has(a.module)&&decl(byModule.get(a.module).body,a.name)===a.body);}
need("complete-consulted-api-set",I.apis.length===15&&I.suppliers.length===8);
const macros=[
["reuse5910159GParent","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",["previous_context","ng_step","growing_first"]],
["reuse5910159GTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["ng_cell","growing_emission"]],
["reuse5910159GLast","P196.Actual196TwoFourteenOuterLastRows","Actual196TwoFourteenOuterAncestry",["growing_actual_plus_nine_balance"]]];
for(const [m,s,ns0,uses]of macros){const i=S.indexOf('macro "'+m+'["'),part=S.slice(i,S.indexOf("\ntheorem ",i));
need("private-binding:"+m,i>=0&&part.includes("let supplier := "+String.fromCharCode(96)+s)&&part.includes("let space := "+String.fromCharCode(96)+ns0));
need("private-namespace:"+m,byModule.get(s).body.includes("namespace "+ns0));
const actual=[...S.matchAll(new RegExp(m+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);need("private-call-set:"+m,eq([...new Set(actual)].sort(),[...uses].sort()));
for(const u of uses)need("private-definition:"+m+u,/^private theorem /.test(decl(byModule.get(s).body,u)));}
const C=JSON.parse(I.saved_cells.body);need("saved-counts",C.rows.length===95&&C.exact_sixth_nine.length===8);
for(let j=0;j<C.rows.length;j++){const a=C.rows[j],{c,z,r,s,x,y,low_next}=a;need("saved-equations:"+j,[c,z,r,s].every(v=>v===0||v===1)&&Number.isInteger(x)&&0<=x&&x<=18&&z<=c&&z===Math.floor((9*z+r)/10)&&r===Math.floor((x+s)/10)&&y===(x+z)%10+(9*z+r)%10&&low_next===Math.floor((x+z)/10));}
need("saved-exact-nine-subset",eq(C.exact_sixth_nine,C.rows.filter(x=>x.y===9)));
need("saved-sixth-bounds",C.rows.every(x=>x.y<=10&&(x.z!==1||x.y<=9)));
need("saved-exact-nine-form",C.exact_sixth_nine.every(x=>x.x===9+9*x.r&&x.low_next===x.r&&x.s<=x.r));
need("free-r-retained",C.rows.some(x=>x.z===0&&x.r===1)&&!/\bz\s*=\s*r\b/.test(I.author_contracts[1].header));
const append=JSON.parse(I.append_record.body);
need("append-forward",I.initial_source.body.replace(append.insert_before,append.inserted_text+append.insert_before)===I.original_source.body);
need("append-inverse",I.original_source.body.replace(append.inserted_text,"")===I.initial_source.body);
need("reserved-prefix-absent",!/\bprefix\b/.test(S),{finding:"G5910159-PREFIX-01",tokens:[...S.matchAll(/\bprefix\b/g)].length});
need("conditional-growing-guards",I.author_contracts.slice(1).every(c=>(c.header.match(/carry \(columnSum e K\) K=1 →/g)||[]).length===1));
need("same-predecessor-once",decl(S,names[2]).includes("previous_five_nine_ten_fifteen_nine_growing_restrictions\n      t n d")&&!decl(S,names[2]).includes("[previous_context]"));
need("sixth-physical-indices",S.includes("have reverse4 := (folded_carry_transition q K 4")&&S.includes("have reverse5 := (folded_carry_transition q K 5")&&S.includes("show K-1-5=K-6")&&S.includes("carry q 6=r"));
need("width-corner-reflections",S.includes("have K5 : K=5")&&S.includes("have K6 : K=6")&&S.includes("show K-1-0=4")&&S.includes("show K-1-0=5"));

if(I.phase==="selected"){
const a="(by have bound := ad.2.2.1 5 (by omega); omega)",b="(by have bound : q 5≤18 := ad.2.2.1 5 (by omega); omega)";
need("q-bound-single",I.original_source.body.split(a).length===2);
need("alpha-eight-original",([...I.original_source.body.matchAll(/\bprefix\b/g)]).length===8);
need("exact-readiness-successor",I.original_source.body.replace(a,b).replace(/\bprefix\b/g,"sourcePrefix")===S);
need("whole-source-inverse",S.replace(/\bsourcePrefix\b/g,"prefix").replace(b,a)===I.original_source.body);
need("alpha-no-capture",!/\bsourcePrefix\b/.test(I.original_source.body)&&([...S.matchAll(/\bsourcePrefix\b/g)]).length===8);
const oldP=JSON.parse(I.original_plan.body);
need("successor-provider-inverse",eq(P.providers,oldP.providers));
need("successor-graph-inverse",eq(P.graph,oldP.graph)&&eq(P.topological_order,oldP.topological_order)&&eq(P.minimal_target_closures,oldP.minimal_target_closures));
for(const k of ["audit","imported_audit","theorem_endpoints","definition_endpoints","imports"])need("successor-target-preserved:"+k,eq(T[k],oldP.targets[0][k]));
for(const key of ["alpha_record","qbound_record","author_successor_map"])exact(key,I[key]);
const ar=JSON.parse(I.alpha_record.body),qr=JSON.parse(I.qbound_record.body);
need("repair-record-chain",eq(ar.selected_source,I.source.pin)&&eq(ar.initial_source,qr.selected_source)&&eq(qr.initial_source,I.original_source.pin)&&ar.exact_token_count===8);
}
need("no-execution-actions",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.source_only===true);
return {schema:"p196-5910159-independent-whole-source-api-checks-v1",phase:I.phase,source:I.source.pin,full:I.full.pin,imported:I.imported.pin,plan:I.plan.pin,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,provider_replays:0,object_acquisitions:0,scope:"Exact bodies, literal contracts, original authority/graph joins, defining APIs, recorded-profile equations and source readiness. No Lean, provider execution, new orbit/graph generation or finite-profile enumeration."};
}
