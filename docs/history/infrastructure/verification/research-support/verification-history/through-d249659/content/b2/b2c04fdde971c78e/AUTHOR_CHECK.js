"use strict";
const checks=[],ok=(id,p)=>checks.push({id,pass:!!p}),n=s=>s.replace(/\s+/g,"");
const S=X.source,F=X.full,I=X.imported,P=X.plan,B=X.base_plan;
const pred=S.match(/def OneSevenSevenEightNineCoupledHistoryAt[\s\S]*?: Prop :=([\s\S]*?)\n\ntheorem/)[1].trim();
ok("literal-entire-parent",pred.startsWith(X.parent_predicate+"\n      ∧ "));
const plus=pred.slice(X.parent_predicate.length);
ok("v12-four-port-antecedents",n(plus).startsWith(n("∧ (v=12 → carry (columnSum d n) n=0 → carry (columnSum d n) 6=1 → carry (columnSum d n) (n-6)=0 → carry (nextColumns (columnSum d n) n) (n-6)=0 →")));
ok("same-e-K-existential",pred.split("∃ e K p a r s z k").length===2&&!plus.includes("∃"));
ok("same-constructor-order",S.match(/obtain ⟨lower,([\s\S]*?),seventh⟩ := history/)[1]===S.match(/refine ⟨lower,([\s\S]*?),seventh,\?_⟩/)[1]);
const names=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),examples=[...F.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(m=>m[1]);
ok("full3-plus-predicate",names.length===3&&examples.length===4);
names.forEach((name,j)=>{const i=S.indexOf("theorem "+name)+8+name.length;ok("full-type-"+j,n(S.slice(i,S.indexOf(":=",i)))===n(examples[j]));});
ok("expanded-predicate",n(pred)===n(F.match(/OneSevenSevenEightNineCoupledHistoryAt t n v d =\s*\(([\s\S]*?)\) := rfl/)[1]));
const qs=b=>[...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
ok("queries0-3-3",qs(S).length===0&&qs(F).length===3&&JSON.stringify(qs(F))===JSON.stringify(qs(I)));
ok("one-history-consumption",S.split("⟩ := history").length===2);
ok("one-parent-wrapper-call",S.split("actual_one_seven_seven_eight_nine_seventh_history t n v d room can head").length===2);
for(const [id,needle] of Object.entries({
next_word:"let Q := nextColumns q n",next_admissibility:"have forward := admissible_next q n ad",
next_reverse:"(folded_carry_transition Q n 6 (by omega) adNext.2.2.2.1).2",
original_ng_cell:"reuse17789CoupledTen[ng_cell] q n 6 1 0 (Q 6) ad (by omega) zero low6 high6 rfl",
neutral_retained:"by_cases nine : q 6=9",cap14:"columnSum e K 6≤14",
center13:"K=13 → columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14"
}))ok(id,n(S).includes(n(needle)));
ok("no-False-cut",!S.includes(": False"));
ok("no-external-low11",!S.includes("Earlier000")&&!S.includes("SourceOrder")&&!S.includes("late_prefix_mem"));
ok("source-only-safe",S.includes("SOURCE_ONLY_UNCOMPILED")&&!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
for(const [m,row] of Object.entries(B.providers))ok("provider:"+m,JSON.stringify(row)===JSON.stringify(P.providers[m]));
for(const [m,row] of Object.entries(B.pending_providers))ok("pending:"+m,JSON.stringify(row)===JSON.stringify(P.pending_providers[m]));
for(const [m,row] of Object.entries(B.graph))ok("graph:"+m,JSON.stringify(row)===JSON.stringify(P.graph[m]));
const pos=new Map(P.topological_order.map((m,i)=>[m,i]));
for(const [m,im] of Object.entries(P.graph))ok("topology:"+m,im.every(x=>!Object.hasOwn(P.graph,x)||pos.get(x)<pos.get(m)));
ok("124-plus3-plus1",Object.keys(P.providers).length===124&&Object.keys(P.pending_providers).length===3&&P.targets.length===1);
ok("128-196",P.node_count===128&&Object.keys(P.graph).length===128&&P.project_import_edges===196&&Object.values(P.graph).reduce((a,im)=>a+im.filter(x=>Object.hasOwn(P.graph,x)).length,0)===196);
ok("minimal128",P.minimal_closure.count===128&&P.minimal_closure.provider_count===124&&P.minimal_closure.pending_count===3);
ok("pending-null-object",Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null)&&P.targets[0].object===null);
ok("stage-counts",JSON.stringify(P.stage_query_counts)==="[0,0,3,3]");
return {schema:"p196-neutral17789-coupled-author-check-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FINDINGS",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_actions:0,object_actions:0,provider_replays:0,old_model_or_layer_executions:0};
