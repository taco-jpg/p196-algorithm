function check9915(I){
const H=new Function(I.hash_utility.body)(),D=new Function("return "+I.declaration_utility.body)(),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pid=p=>p.git_blob??p.blob;
function need(name,ok,detail=null){checks.push({name,pass:!!ok,detail:ok?null:detail});}
function exact(name,x){const p=H.pin(x.body);need("identity:"+name,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===pid(x.pin));}
for(const k of ["source","full","imported","plan","qualified_union","parent_plan","parent_packet","fixtures","fixture_code","draft","hash_utility","declaration_utility"])exact(k,I[k]);
const S=I.source.body,F=I.full.body,A=I.imported.body,P=JSON.parse(I.plan.body),U=JSON.parse(I.qualified_union.body),PP=JSON.parse(I.parent_plan.body),T=P.targets[0],parent=PP.targets[0],C=I.contracts;
const c=C.theorems[0],d=C.definitions[0],mod="P196.Direct196Overflow.BNineNineFifteenSelectedOlderReturn";
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),qs=[d.full_name,c.full_name];
need("one-public-theorem",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[c.name]));
need("one-predicate",eq([...S.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),[d.name]));
const th=D(S,c.name),header=th.slice(0,th.indexOf(" := by")).trimEnd(),def=D(S,d.name),split=def.indexOf(":=");
need("literal-theorem-header",header===c.header);
need("literal-predicate",def.slice(0,split).trimEnd()===d.header&&def.slice(split+2).trim()===d.body);
need("full-predicate-audit",F.includes(d.full_name+" t n b d =\n    ("+d.body+") := rfl"));
need("full-theorem-audit",F.includes(header.replace("theorem "+c.name,"example")+" :=\n  "+c.full_name+" "+c.arguments));
need("no-private-helper-in-predicate",!/\b(?:private|theorem)\b/.test(d.body));
need("query-contract",eq(queries(S),qs)&&eq(queries(F),qs)&&eq(queries(A),qs)&&eq(T.source_stage_query_contract,[2,0,2,2]));
need("audit-imports",eq(imports(F),[mod])&&eq(imports(A),[mod]));
need("source-readiness-tokens",!/\b(?:sorry|admit|native_decide|unsafe|by_contra|prefix)\b/.test(S)&&!/^axiom\s/m.test(S));
need("unchanged-caller-shape",header.includes("(room : 6≤n) (bbit : b<2)")&&header.includes("(head : wordPrefix (columnSum d n) 5=[9,9,15,9-b,8+b])")&&!/\((?:clock|ht|mode)\b/.test(header));
need("target-identities",eq(T.source,I.source.pin)&&eq(T.audit,I.full.pin)&&eq(T.imported_audit,I.imported.pin));
need("target-source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&T.full_theorem_count===1&&T.predicate_bodies===1);
need("target-imports",eq(T.imports,imports(S)));
need("selected140",Object.keys(P.providers).length===140&&Object.keys(U.providers).length===147);
for(const [m,r]of Object.entries(P.providers))need("whole-historical:"+m,eq(U.providers[m],r));
const pending=P.pending_providers[parent.module];
need("one-pending",Object.keys(P.pending_providers).length===1&&pending.status==="SOURCE_ONLY_UNCOMPILED"&&pending.object===null&&pending.native_status==="NOT_RUN");
for(const k of Object.keys(parent))need("parent-literal:"+k,eq(pending[k],parent[k]));
need("parent-map-binding",eq(pending.source_packet,I.parent_packet.pin));
const G=P.graph,all={...P.providers,...P.pending_providers,[mod]:T},std=new Set(["Lean","Std"]),nodes=Object.keys(G);
need("node-count",nodes.length===142&&P.node_count===142&&Object.keys(all).length===142);
let edges=0;for(const m of nodes){need("graph-imports:"+m,eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(x=>std.has(x)||Object.hasOwn(G,x)));edges+=G[m].filter(x=>!std.has(x)).length;}
need("edges219",edges===219&&P.project_import_edges===219);
const topo=P.topological_order,pos=new Map(topo.map((m,j)=>[m,j]));
need("topology",topo.length===142&&pos.size===142&&nodes.every(m=>G[m].every(x=>std.has(x)||pos.get(x)<pos.get(m))));
const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const x of G[m])if(!std.has(x))visit(x);}visit(mod);
need("exact-minimal",reached.size===142&&eq(topo,P.minimal_target_closures[mod]));
const bodies=new Map(I.suppliers.map(x=>[x.module,x]));
for(const s of I.suppliers){exact("supplier:"+s.module,s);need("supplier-row:"+s.module,pid(all[s.module].source)===s.pin.git_blob);need("supplier-header:"+s.module,eq(imports(s.body),G[s.module]));}
for(const a of I.apis){exact("api:"+a.module+"."+a.name,a);need("full-api:"+a.module+"."+a.name,D(bodies.get(a.module).body,a.name)===a.body);}
need("API-count",I.suppliers.length===6&&I.apis.length===11);
for(const [macro,module,ns,names]of [
["reuse9915Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["ng_cell","ng_zero_zero_nine_bit","ng_zero_one_nine","ng_old_inverse"]],
["reuse9915Previous","P196.Actual196NineNineThirteenFifthObstruction","Actual196NineNineThirteenFifthObstruction",["actual_nine_nine_large_nongrowing_predecessor"]],
["reuse9915Neutral","P196.Actual196TwoFourteenPZeroAOneFiveFiveThree","Actual196TwoFourteenPZeroAOne",["nine_lower_zero_choices"]]]){
need("private-binding:"+macro,S.includes("let supplier := "+String.fromCharCode(96)+module)&&S.includes("let space := "+String.fromCharCode(96)+ns)&&bodies.get(module).body.includes("namespace "+ns));
const uses=[...S.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);need("private-call-set:"+macro,eq([...new Set(uses)].sort(),names.sort()));}
const fixture=JSON.parse(I.fixtures.body);need("fixture-result",fixture.passed===35&&fixture.failed===0&&fixture.fixtures.length===6&&fixture.fixtures.filter(x=>x.selected).length===5);
for(let k=0;k<fixture.fixtures.length;k++){const f=fixture.fixtures[k],out=[9,9,15,9-f.b,8+f.b];need("fixture-equations:"+k,f.source.every((x,i)=>f.low[i+1]===Math.floor((x+f.low[i])/10)&&f.far[i]===Math.floor((x+f.far[i+1])/10)&&out[i]===(x+f.low[i])%10+(x+f.far[i+1])%10));}
need("bad-local-row-not-forgotten",fixture.fixtures.filter(x=>!x.selected).length===1&&eq(fixture.fixtures.find(x=>!x.selected).source,[4,14,17,4,4]));
need("b0-two-and-b1-three",fixture.fixtures.filter(x=>x.selected&&x.b===0).length===2&&fixture.fixtures.filter(x=>x.selected&&x.b===1).length===3);
need("full-physical-predicate",d.body.includes("Canonical (orbit 196 (t-1)) e K")&&d.body.includes("Admissible K (columnSum e K) ∧ K=n")&&d.body.includes("(∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i)")&&d.body.includes("carry (columnSum e K) K=0"));
for(const i of [1,2,3,4,5]){need("low-port:"+i,d.body.includes("carry (columnSum e K) "+i+"="));need("far-port:"+i,d.body.includes("carry (columnSum e K) (K-"+i+")="));}
need("neutral-branches-explicit",d.body.includes("((b=0 ∧")&&d.body.includes("(b=1 ∧ ∃ j, j<2 ∧ j≤a")&&d.body.includes("14-5*j"));
need("actual-clock-derived",S.includes("actual_width_five_three t n d (by omega) can"));
need("same-source-new-cut",S.includes("(t-1) K e (by omega) canE bad"));
need("label-forward-inverse",I.draft.body.replace(I.label_inverse.before,I.label_inverse.after)===S&&S.replace(I.label_inverse.after,I.label_inverse.before)===I.draft.body);
need("no-execution",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0);
return {schema:"p196-9915-selected-older-author-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:I.source.pin,full:I.full.pin,imported:I.imported.pin,plan:I.plan.pin,native_actions:0,qualification:"Author checks only. No distinct review, Lean execution, new inverse enumeration, accepted-provider execution or actual-occurrence inference."};
}
