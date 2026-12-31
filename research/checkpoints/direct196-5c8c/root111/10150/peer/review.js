const checks=[];
const check=(name,pass)=>checks.push({name,pass:!!pass});
const H=new Function(I.integrity+";return pin;")();
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const normal=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
const pbody=b=>normal(H(b));
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
const headers=s=>Object.fromEntries([...s.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)].map(m=>[m[1],m[2]]));
const examples=s=>[...s.matchAll(/^example([\s\S]*?) :=/gm)].map(m=>m[1]);
const spaces=s=>s.replace(/\s+/g," ").trim();
for(const [key,pin]of Object.entries(I.pins))check("whole input pin "+key,eq(pbody(I.bodies[key]),normal(pin)));
const S=I.bodies.source,A=I.bodies.audit,P=JSON.parse(I.bodies.plan);
const OS=I.bodies.original_source,OA=I.bodies.original_audit,OP=JSON.parse(I.bodies.original_plan);
const origin=JSON.parse(I.bodies.origin_plan);
const oldrows=origin.providers||origin.accepted_providers;
const contract=JSON.parse(I.bodies.public_contracts);
check("all three original public source types retained",eq(headers(S),headers(OS))&&eq(headers(S),contract.full_public_headers)&&Object.keys(headers(S)).length===3);
check("full audit types unchanged",eq(examples(A),examples(OA)));
check("all three entire audited headers",examples(A).length===3&&examples(A).every((v,j)=>spaces(v)===spaces(Object.values(headers(S))[j])));
const endpoints=Object.keys(headers(S)).map(n=>"Direct196Overflow.BTenFifteenZeroFourth."+n);
check("source all three axiom endpoints",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
check("audit all three axiom endpoints",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
check("no public predicates",!/^def /m.test(S)&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0);
check("no public width or clock hypothesis",Object.values(headers(S)).every(h=>!/\((?:room|hL|hn|ht|age|wide|width)\b/.test(h)));
check("no hole axiom native_decide or unchecked assertion",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(strip(S)));
check("standard Lean private-name function used",S.includes("Lean.mkPrivateNameCore")&&I.bodies.official_private_name.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
check("exact source imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),P.target.imports));
check("exact audit import",eq([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[P.target.module]));
check("original private-uncons finding retained",OS.includes("(overflow_uncons growing_source_balance growing_output_bounds)")&&I.bodies.growing_source.includes("private theorem overflow_uncons"));
check("original unsupported introductions retained",(OS.match(/\bby_contra\b/g)||[]).length===3);
check("official4.19 tactic spelling",I.bodies.official_init_tactics.includes('syntax (name := falseOrByContra) "false_or_by_contra" : tactic')&&!/syntax[^\n]*"by_contra/.test(I.bodies.official_init_tactics));
check("selected public uncons resolution",/open Actual196FourteenSourceNineReturnSlice\s*\([^)]*\boverflow_uncons\b[^)]*\)/.test(S)&&!/open Actual196BSecondNongrowingRootOneGrowingRestriction\s*\([^)]*\boverflow_uncons\b[^)]*\)/.test(S));
check("selected audit public uncons resolution",/open Actual196FourteenSourceNineReturnSlice\s*\([^)]*\boverflow_uncons\b[^)]*\)/.test(A)&&!/open Actual196BSecondNongrowingRootOneGrowingRestriction\s*\([^)]*\boverflow_uncons\b[^)]*\)/.test(A));
check("all three classical introductions explicit",(S.match(/apply Classical.byContradiction/g)||[]).length===3&&!/\bby_contra\b/.test(strip(S)));
check("exact selected source forward delta",I.delta.edits.reduce((s,e)=>s.replace(e.old,e.new),OS)===S);
check("exact selected source inverse delta",[...I.delta.edits].reverse().reduce((s,e)=>s.replace(e.new,e.old),S)===OS);
check("exact selected audit forward delta",I.delta.audit_edits.reduce((s,e)=>s.replace(e.old,e.new),OA)===A);
check("exact selected audit inverse delta",[...I.delta.audit_edits].reverse().reduce((s,e)=>s.replace(e.new,e.old),A)===OA);
const expectedPlan=JSON.parse(I.bodies.original_plan);
expectedPlan.target.source=P.target.source;expectedPlan.target.audit=P.target.audit;
check("only target source/audit plan entries changed",eq(expectedPlan,P));
const packet=JSON.parse(I.bodies.original_map),packetKeys=["original_source","original_audit","original_plan","public_contracts","original_prepare","original_author_checks"];
check("complete original six-body author packet",packet.files.length===6&&packet.files.every((row,i)=>eq(normal(row),pbody(I.bodies[packetKeys[i]]))));
check("literal old124 provider table",eq(P.providers,OP.providers)&&eq(P.providers,oldrows)&&Object.keys(P.providers).length===124);
check("source-only no pending provider records",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.accepted_provider_count===124&&P.pending_provider_count===0);
check("no provider or native actions",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0);
check("frozen candidate three full contracts",P.target.full_theorem_assertions===3&&eq(P.target.axiom_endpoints,endpoints));
check("candidate source and audit pins",eq(normal(P.target.source),pbody(S))&&eq(normal(P.target.audit),pbody(A)));
const nodes=new Set([...Object.keys(P.providers),P.target.module]),pos=new Map(P.topological_order.map((m,i)=>[m,i]));
check("125 unique project nodes",nodes.size===125&&Object.keys(P.graph).length===125&&pos.size===125&&P.topological_order.length===125&&[...nodes].every(m=>m in P.graph&&pos.has(m)));
let edgeCount=0,external=new Set();
for(const [m,deps]of Object.entries(P.graph)){
 const row=m===P.target.module?P.target:P.providers[m];
 check("literal import row "+m,eq(deps,row.imports)&&new Set(deps).size===deps.length);
 for(const d of deps){if(nodes.has(d)){edgeCount++;check("topological "+m+" -> "+d,pos.get(d)<pos.get(m));}else external.add(d);}
 if(m!==P.target.module){check("literal full source/object/authority row "+m,eq(row,oldrows[m]));check("exact original source/object pins present "+m,["source","object"].every(k=>row[k]&&Number.isInteger(row[k].bytes)&&/^[0-9a-f]{64}$/.test(row[k].sha256)&&/^[0-9a-f]{40}$/.test(row[k].git_blob||row[k].blob)));}
}
check("193 project import edges",edgeCount===193);
check("only standardLean andStd roots",eq([...external].sort(),["Lean","Std"])&&eq(P.standard_runtime_roots,["Lean","Std"]));
const seen=new Set();const visit=m=>{if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(nodes.has(d))visit(d);};visit(P.target.module);
check("all125 nodes reachable from target",seen.size===125);
for(const [key,module]of Object.entries(I.supplier_modules)){
 check("used supplier whole source pin "+module,eq(pbody(I.bodies[key]),normal(P.providers[module].source)));
 check("used supplier actual imports "+module,eq([...I.bodies[key].matchAll(/^import (.+)$/gm)].map(m=>m[1]),P.providers[module].imports));
}
for(const n of ["ng_cell","ng_old_inverse","ng_zero_one_zero","actual_room_five_of_three","prefix_three_four"])
 check("actual private BTen18 API "+n,new RegExp("^private theorem "+n+"\\b","m").test(I.bodies.ten_source)&&S.includes("accepted10150Ten["+n+"]"));
for(const n of ["prefix_five","five_forward_nongrowing"])
 check("actual private MiddleRows API "+n,new RegExp("^private theorem "+n+"\\b","m").test(I.bodies.middle_source)&&S.includes("accepted10150Middle["+n+"]"));
check("public accepted growing bounds and balance",/^theorem growing_output_bounds/m.test(I.bodies.growing_source)&&/^theorem growing_source_balance/m.test(I.bodies.growing_source));
check("public Slice01 overflow uncons",/^theorem overflow_uncons/m.test(I.bodies.slice_source));
check("public accepted21314 andtenfifteen APIs",/^theorem actual_two_thirteen_even_large_impossible/m.test(I.bodies.middle_source)&&/^theorem ten_fifteen_growing_impossible/m.test(I.bodies.middle_source));
check("same first predecessor is consumed",S.includes("actual_nongrowing_four_relation t n 5 7 10")&&S.includes("actual_two_thirteen_even_large_impossible (t-1) R 0 r"));
check("same second predecessor uses newly established bound",S.includes("actual_five_seven_ten_fourth_lower (t-1) R r canR source"));
check("explicit source fourth normalization",S.includes("change 7≤q 3 at lower"));
check("width5 reflection is internal",S.includes("have n5 : n=5")&&S.includes("show n-1-1=3")&&!Object.values(headers(S)).some(h=>h.includes("6≤n")));
check("fifth coefficient remains arbitrary actual image",S.includes("[10,15,0,columnSum d n 3,nextColumns q R 4]"));
check("neutral9 remains explicit public alternative",headers(S).actual_ten_fifteen_zero_fourth_profile.includes("columnSum d n 3=9 ∨ 15≤columnSum d n 3"));
const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const expected=[{lo:0,hi:0,y:5,x:2,a:0,b:1},{lo:0,hi:1,y:7,x:13,a:1,b:1},{lo:1,hi:1,y:10,x:14,a:1,b:1},{lo:0,hi:0,y:10,x:5,a:0,b:0},{lo:0,hi:0,y:15,x:7,a:0,b:1},{lo:0,hi:1,y:0,x:10,a:1,b:0}];
for(const v of expected){let found=[];for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(cell(x,v.lo,v.hi,v.y,a,b))found.push({x,a,b});check("local inverse "+[v.lo,v.hi,v.y],eq(found,[{x:v.x,a:v.a,b:v.b}]));}
let fourth=[];
for(let x=7;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let y=0;y<=37;y++)if(cell(x,1,0,y,a,b))fourth.push({x,a,b,y});
check("all five permitted fourth-cell tuples",eq(fourth,JSON.parse(I.bodies.scalar_review).fourth)&&fourth.length===5);
check("neutral9 and all large fourth cases retained",eq(fourth.map(x=>x.y),[15,16,17,18,9])&&fourth.every(x=>x.y===9||x.y>=15));
const gr=JSON.parse(I.bodies.growing_scalar_review);
check("independent growing diagnostic full152 rows",gr.solutions.length===152&&gr.no_fourth_below_seven&&gr.exact_balances);
check("final3/12 are both forbidden by profile",[0,1].every(c=>3+9*c!==9&&3+9*c<15));
return{schema:"p196.10150-independent-source-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"FINDING",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,source:pbody(S),audit:pbody(A),plan:pbody(I.bodies.plan),native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,python_or_lean_executed:false};
