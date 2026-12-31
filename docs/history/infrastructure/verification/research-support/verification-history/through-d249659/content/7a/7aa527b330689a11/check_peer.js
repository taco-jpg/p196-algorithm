const checks=[];
function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const files=Object.fromEntries(I.files.map(x=>[x.path,x]));
for(const f of I.files)check("whole-input-file/"+f.path,eq(PIN(f.body),f.pin));
check("author-input-pin",eq(PIN(INPUT_BODY),E.author_input));
check("original-plan-identity",eq(PIN(I.original_c72_plan.body),E.original_c72_plan));
const base=JSON.parse(I.original_c72_plan.body),P=JSON.parse(files["dependency_plan.json"].body);
check("selected-bound",eq(files["BTwoOneElevenTwoFifthBound.lean"].pin,E.selected.bound));
check("selected-cross",eq(files["BFifteenZeroSixCrossHighReturn.lean"].pin,E.selected.cross));
check("selected-plan",eq(files["dependency_plan.json"].pin,E.selected.plan));
check("literal-old124",Object.keys(P.providers).length===124&&Object.keys(base.providers).length===124);
for(const [m,v]of Object.entries(base.providers))check("provider-row/"+m,eq(P.providers[m],v));
const pending=Array.isArray(P.pending_providers)?P.pending_providers:Object.values(P.pending_providers);
check("pending-source-unchanged",pending.length===1&&eq(pending[0],base.targets[0]));
for(const [m,ds]of Object.entries(base.graph))check("old-graph/"+m,eq(P.graph[m],ds));
const sourceByModule={};for(const s of I.consulted_sources){check("source-pin/"+s.module,eq(PIN(s.body),s.pin));sourceByModule[s.module]=s.body;const row=P.providers[s.module]||pending.find(x=>x.module===s.module)||P.targets.find(x=>x.module===s.module);check("source-authority/"+s.module,!!row&&row.source.git_blob===s.pin.git_blob);if(E.previously_read_sources[s.module])check("independently-held-source/"+s.module,eq(s.pin,E.previously_read_sources[s.module]));}
const specs=[["BTwoOneElevenTwoFifthBound",1,0],["BFifteenZeroSixCrossHighReturn",2,1]];
for(const [short,th,pr]of specs){const module="P196.Direct196Overflow."+short,ns="Direct196Overflow."+short,S=files[short+".lean"].body,F=files[short+".full.lean"].body,A=files[short+".imported.lean"].body,T=P.targets.find(x=>x.module===module);
sourceByModule[module]=S;
check("target-imports/"+short,eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),T.imports)&&eq(T.imports,P.graph[module]));
check("target-pins/"+short,eq(T.source,files[short+".lean"].pin)&&eq(T.audit,files[short+".full.lean"].pin)&&eq(T.imported_audit,files[short+".imported.lean"].pin));
const end=[...T.theorem_endpoints,...T.definition_endpoints],qs=x=>[...x.matchAll(/^#print axioms (\S+)$/gm)].map(y=>y[1].includes(".")?y[1]:ns+"."+y[1]);
check("target-query-contract/"+short,eq(qs(S),end)&&eq(qs(A),end)&&eq(qs(F),end)&&eq(T.stage_query_counts,[th+pr,0,th+pr,th+pr]));
check("target-not-accepted/"+short,T.object===null&&T.status==="SOURCE_ONLY_UNCOMPILED");
check("no-proof-escape/"+short,!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
for(const name of T.theorem_endpoints){const shortName=name.split(".").pop(),a=S.indexOf("theorem "+shortName),b=S.indexOf(" := by",a),type=S.slice(a+("theorem "+shortName).length,b).trim();check("full-public-type/"+shortName,F.includes("example\n"+type)||F.replace(/\s+/g," ").includes(("example "+type).replace(/\s+/g," ")));}
}
for(const [alias,[module,ns]]of Object.entries(I.aliases)){const used=specs.map(x=>files[x[0]+".lean"].body).join("\n"),names=[...used.matchAll(new RegExp(alias+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);for(const name of [...new Set(names)])check("actual-private-declaration/"+alias+"/"+name,new RegExp("^private theorem "+name+"\\b","m").test(sourceByModule[module]||""));}
const cross=files["BFifteenZeroSixCrossHighReturn.lean"].body,full=files["BFifteenZeroSixCrossHighReturn.full.lean"].body,bound=files["BTwoOneElevenTwoFifthBound.lean"].body;
const start=cross.indexOf("def FifteenZeroSixCrossHighHistoryAt"),cut=cross.indexOf("\ntheorem ",start),definition=cross.slice(start,cut),predicate=definition.slice(definition.indexOf(":=")+2).trim();
check("literal36-field-predicate",(predicate.match(/∧/g)||[]).length+1===36&&full.includes("("+predicate+") := rfl"));
check("five-clocks",[1,2,3,4,5].every(k=>predicate.includes("Canonical (orbit 196 (t-"+k+")) r"+k+(k===1?" n":" R"))));
check("five-full-maps",[1,2,3,4,5].every(k=>predicate.includes("nextColumns (columnSum r"+k)));
check("actual-reflected-bit",predicate.includes("carry (columnSum r2 R) (R-4)=a"));
check("fifth-carries-retained",predicate.includes("carry (columnSum r5 R) 5=1")&&predicate.includes("carry (columnSum r5 R) (R-5)=0"));
check("width-five-contradiction",cross.includes("have room6 : 6≤R := by")&&cross.includes("by_cases edge : R=5")&&cross.includes("mode5,head5,low5,far5"));
check("neutral-nine-dedicated",cross.includes("reuseCrossTen[ng_zero_zero_nine_bit]")&&cross.includes("q n 2 0 0 9 ad"));
check("wrapped-zero-original-cell",cross.includes("q n 4 0 1 (10*(1-b)+2*a) ad")&&cross.includes("⟨_bound,_lowbit,_farbit,lowEq,highEq,balance⟩ := cell4"));
check("bound-own-width",bound.includes("(room : 6≤n)")&&bound.includes("have notFive : n≠5"));
check("head-one-real-witness",bound.includes("actual_head_one_growing_predecessor")&&bound.includes("(t-1) K (q 4) e roomK canE source"));
check("both-bound-modes",bound.includes("by_cases zero : carry q K=0")&&bound.includes("q K 4 1 1 v ad")&&bound.includes("q K 4 1 a ad"));
check("selected-own-time-width",cross.includes("(t-5) R (15+a) r5 roomR can5 finalHead"));
check("excluded-high-pair-only",cross.includes("(choice : v=16 ∨ v=17)")&&!cross.includes("theorem actual_fifteen_zero_six_eight"));
const roots=new Set(P.standard_roots),done=new Set(),active=new Set(),order=[],miss=[],cycles=[];function visit(m){if(roots.has(m)||done.has(m))return;if(active.has(m)){cycles.push(m);return;}if(!P.graph[m]){miss.push(m);return;}active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);done.add(m);order.push(m);}for(const t of P.targets)visit(t.module);
check("closed-DAG",!miss.length&&!cycles.length&&done.size===127&&Object.keys(P.graph).length===127);
check("node-edge-count",P.node_count===127&&P.reachable_node_count===127&&P.project_import_edges===195&&Object.values(P.graph).reduce((n,x)=>n+x.filter(y=>!roots.has(y)).length,0)===195);
check("dependency-order",eq(P.topological_order,order));
return{schema:"p196-fourth12-root-independent-source-peer-actual-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:E.scope,native_actions:0,provider_replays:0,object_acquisitions:0};