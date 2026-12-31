function check27812(I){
const H=new Function(I.hash_utility.body)(),D=new Function("return "+I.declaration_utility.body)(),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=p=>p.git_blob??p.blob;
function need(name,ok,detail=null){checks.push({name,pass:!!ok,detail:ok?null:detail});}
function exact(name,x){const p=H.pin(x.body);need("identity:"+name,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===id(x.pin));}
for(const k of ["source","full","imported","plan","qualified_union","cells","cells_code","draft","draft_inverse","hash_utility","declaration_utility"])exact(k,I[k]);
const S=I.source.body,F=I.full.body,A=I.imported.body,P=JSON.parse(I.plan.body),U=JSON.parse(I.qualified_union.body),T=P.targets[0];
const names=["actual_two_seven_eight_twelve_fifth_lower","actual_four_fourteen_seventeen_four_four_impossible"],ns="Direct196Overflow.BTwoSevenEightTwelveFifthLower",mod="P196."+ns,ends=names.map(n=>ns+"."+n);
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
need("public-names",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),names));
need("no-bypass",!/\b(?:sorry|admit|unsafe|native_decide|by_contra|prefix)\b/.test(S));
need("no-new-axiom",!/^axiom\s/m.test(S));
need("query-contract",eq(queries(S),ends)&&eq(queries(F),ends)&&eq(queries(A),ends)&&eq(T.source_stage_query_contract,[2,0,2,2]));
need("audit-imports",eq(imports(F),[mod])&&eq(imports(A),[mod]));
const ex=[...F.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)/gm)];need("full-two",ex.length===2);
for(let j=0;j<2;j++){const d=D(S,names[j]),h=d.slice(0,d.indexOf(" := by")).trimEnd(),c=I.contracts[j];need("header:"+names[j],h===c.header);need("audit-header:"+names[j],ex[j]?.[1]===h.slice(("theorem "+names[j]).length));need("audit-call:"+names[j],ex[j]?.[2]===c.full_name+" "+c.arguments);need("public-no-clock:"+names[j],!/\((?:clock|ht)\b/.test(h));}
need("literal-first-contract",I.contracts[0].header.includes("(room : 6≤n)")&&I.contracts[0].header.endsWith("8≤v"));
need("literal-second-contract",I.contracts[1].header.includes("(room : 5≤n)")&&I.contracts[1].header.endsWith("False"));
need("source-target-identities",eq(T.source,I.source.pin)&&eq(T.audit,I.full.pin)&&eq(T.imported_audit,I.imported.pin));
need("target-scope",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&T.full_theorem_count===2&&T.predicate_bodies===0&&eq(T.imports,imports(S)));
need("no-pending",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
need("selected125-original147",Object.keys(P.providers).length===125&&Object.keys(U.providers).length===147);
for(const [m,r]of Object.entries(P.providers))need("whole-provider:"+m,eq(U.providers[m],r));
const all={...P.providers,[mod]:T},G=P.graph,std=new Set(["Lean","Std"]),nodes=Object.keys(G);
need("graph-node-set",nodes.length===126&&P.node_count===126&&eq(Object.keys(all),nodes));
let e=0;for(const m of nodes){need("graph-literal:"+m,eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(x=>std.has(x)||Object.hasOwn(G,x)));e+=G[m].filter(x=>!std.has(x)).length;}
need("graph-196",e===196&&P.project_import_edges===196);
const order=P.topological_order,pos=new Map(order.map((m,j)=>[m,j]));
need("topological",order.length===126&&pos.size===126&&nodes.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of G[m])if(!std.has(d))visit(d);}visit(mod);
need("minimal126",seen.size===126&&eq(order.filter(x=>seen.has(x)),P.minimal_target_closures[mod]));
const sources=new Map(I.suppliers.map(x=>[x.module,x]));
for(const s of I.suppliers){exact("supplier:"+s.module,s);need("source-row:"+s.module,id(P.providers[s.module].source)===s.pin.git_blob);need("source-imports:"+s.module,eq(imports(s.body),G[s.module]));}
for(const a of I.apis){exact("api:"+a.name,a);need("full-api:"+a.name,D(sources.get(a.module).body,a.name)===a.body);}
need("API-counts",I.suppliers.length===4&&I.apis.length===12);
for(const [macro,m,ns0,uses]of [
["reuse27812Nine","P196.Actual196NineNineSixteenIncomingModes","Actual196NineNineSixteenIncomingModes",["two_seven_eight_overflow_tail","two_seven_eight_growing_ports"]],
["reuse27812Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["growing_emission","ng_cell","ng_old_inverse"]]]){
need("private-namespace:"+macro,sources.get(m).body.includes("namespace "+ns0)&&S.includes("let supplier := "+String.fromCharCode(96)+m)&&S.includes("let space := "+String.fromCharCode(96)+ns0));
const found=[...S.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);need("private-call-set:"+macro,eq([...new Set(found)].sort(),uses.sort()));}
const C=JSON.parse(I.cells.body);
need("new-cell-checks",C.failed===0&&C.passed===4);
need("new-cell-form",C.rows.length===5&&C.rows.every(a=>(a.x===9&&a.b===0&&a.z===0&&a.r===0)||(a.x===18&&a.z===1)));
for(let i=0;i<C.rows.length;i++){const {b,x,z,r}=C.rows[i];need("new-cell-equations:"+i,12===(x+b)%10+(3+9*b+z)%10&&z===Math.floor((x+r)/10));}
need("rejected-stronger-b0",C.rows.some(x=>x.b===1&&x.x===18));
need("small-physical-ports",eq(C.smallPhysical,[{low3:0,far3:0,far4:0}]));
need("ng-fifth-source1",C.fifth.length===1&&C.fifth[0].x===1&&C.fifth[0].low5===0&&C.fifth[0].far5===1);
const inv=JSON.parse(I.draft_inverse.body);let forward=I.draft.body;for(const r of inv.edits)forward=forward.replace(r.before,r.after);need("draft-forward",forward===S);let inverse=S;for(const r of [...inv.edits].reverse())inverse=inverse.replace(r.after,r.before);need("draft-inverse",inverse===I.draft.body);
need("actual-mode-reused",S.includes("actual_two_seven_eight_growing_predecessor\n      12 t n d")&&S.includes("actual_four_fourteen_seventeen_previous\n      4 t n d"));
need("own-clock-derived",S.includes("actual_width_five_three t n d (by omega) can")&&S.includes("actual_width_five_three t n d room can"));
need("width5-physical-argument",S.includes("have notFive : n≠5")&&S.includes("show n-1-1=3")&&S.includes("have room6 : 6≤n"));
need("same-source-final-call",S.includes("(t-1) K 1 e roomK canE sourceFive"));
need("no-new-native",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&C.native_actions===0);
return {schema:"p196-27812-author-check-result-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:I.source.pin,full:I.full.pin,imported:I.imported.pin,plan:I.plan.pin,native_actions:0,qualification:"Author source/API/statement/metadata checks and only the newly derived local cells; not a distinct peer or Lean verification."};
}
