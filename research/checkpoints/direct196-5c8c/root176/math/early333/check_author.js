"use strict";
const checks=[];
function check(name,ok,details=null){checks.push({name,passed:!!ok,details});}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.selected, source=S["BThreeThreeThreeExclusion.lean"];
const plan=JSON.parse(S["DEPENDENCY_PLAN.json"]), parent=JSON.parse(I.frozen_late.plan);
const contracts=JSON.parse(S["CONTRACTS.json"]), diag=JSON.parse(I.root_diagnostic.body);
check("diagnostic exact pin",same(H.pin(I.root_diagnostic.body),I.root_diagnostic.pin));
check("diagnostic original status",diag.status==="FINITE_DIAGNOSTIC_NOT_LEAN");
check("diagnostic exact interval",same(diag.range,[0,99])&&diag.start===196&&diag.states.length===100);
check("diagnostic no reported hit",same(diag.hits,[]));
check("frozen late source",H.pin(I.frozen_late.source).git_blob==="bef9e986b1492d774274e3febf196b1e97e9e4a7");
check("frozen late full audit",H.pin(I.frozen_late.full).git_blob==="64455604e6e0f4c5e665ccc724a8fd1c519498e0");
check("frozen late imported audit",H.pin(I.frozen_late.imported).git_blob==="527ede3c696f83ece41fda2390d9fe6f71a2a777");
check("frozen late plan",H.pin(I.frozen_late.plan).git_blob==="af9d72c835a7506c642d4cfc148aaf2063a864cb");
const report=JSON.parse(I.frozen_late.source_peer_report);
check("existing whole-source peer reused",report.status==="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED");
check("source direct imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Lean","P196.Direct196Overflow.BThreeThreeThreeLateExclusion"]));
check("single new kernel obligation",(source.match(/decide \+kernel/g)||[]).length===1);
check("no duplicated late lookup",!source.includes("lookupC")&&!source.includes("FwdW3.fset"));
check("no accepted finite or closure replay calls",!/(noPalindromeFor|no_palindrome_through_100|FwdW3\.closed|Forward\.invariant)/.test(source));
check("no proof placeholders",!/^\s*(?:axiom\s|sorry\b|admit\b)/m.test(source));
check("no native decision tactic",!source.includes("native_decide"));
check("finite exact domain and step guard",source.includes("∀ j : Fin 100")&&source.includes("(j.val < 99 →"));
check("new widths provenance explicit",source.includes("not fields of that diagnostic"));
const block=source.split("private def earlyRows : List (Nat × Nat) := [\n")[1]?.split("\n]\n")[0];
check("table block found",typeof block==="string");
const rows=[...(block??"").matchAll(/^\s*\((\d+), (\d+)\),?$/gm)].map(m=>({n:m[1],width:Number(m[2])}));
check("exact100 literal rows",rows.length===100);
check("table contains no hidden expressions",(block??"").split("\n").filter(Boolean).length===rows.length);
const values=[];
const profiles=[];
for(let t=0;t<rows.length;t++){
 const row=rows[t], old=diag.states[t], N=BigInt(row.n), W=row.width;
 check("row"+t+": original time/value identity",old.t===t&&old.n===row.n);
 check("row"+t+": positive decimal width",N>0n&&!/^0/.test(row.n)&&W===row.n.length&&W>=3);
 const digits=Array.from({length:W},(_,i)=>N/(10n**BigInt(i))%10n);
 const value=digits.reduce((sum,d,i)=>sum+d*(10n**BigInt(i)),0n);
 const reversed=digits.reduce((sum,_,i)=>sum+digits[W-1-i]*(10n**BigInt(i)),0n);
 const prefix=[0,1,2].map(i=>Number(digits[i]+digits[W-1-i]));
 check("row"+t+": positional value and positive leading digit",value===N&&digits[W-1]>0n&&digits.every(d=>0n<=d&&d<=9n));
 check("row"+t+": exact original prefix",same(prefix,old.prefix));
 check("row"+t+": prefix differs from333",!same(prefix,[3,3,3]));
 if(t<99)check("row"+t+": saved adjacent reverse-add equality",N+reversed===BigInt(diag.states[t+1].n));
 values.push(N);profiles.push({t,n:row.n,width:W,prefix,reflected_value:reversed.toString()});
}
check("actual trace seed",values[0]===196n);
check("all certified observations retained",profiles.length===100);
const headers=[...source.matchAll(/^theorem (actual_three_three_three_(?:early_)?impossible)[\s\S]*?(?= := by)/gm)];
const examples=[...S["FULL_AUDIT.lean"].matchAll(/^example[\s\S]*?(?= := by)/gm)];
check("exact2 public declarations",headers.length===2);
check("exact2 literal full examples",examples.length===2);
const ns="Direct196Overflow.BThreeThreeThreeExclusion";
headers.forEach((m,i)=>{
 const c=contracts.theorems[i];
 check("public"+i+": full literal header",examples[i]?.[0]===m[0].replace(/^theorem \S+/,"example"));
 check("public"+i+": exact contract",c?.literal_header===m[0]&&c?.name===ns+"."+m[1]);
 check("public"+i+": audit exact ordered call",S["FULL_AUDIT.lean"].includes("exact _root_."+c.name+" "+c.ordered_application));
 for(const path of ["BThreeThreeThreeExclusion.lean","FULL_AUDIT.lean","IMPORTED_AUDIT.lean"])
  check("public"+i+": axiom query "+path,S[path].split("\n").filter(x=>x==="#print axioms "+c.name).length===1);
});
check("all-time header has no time or width guard",headers[1]?.[0]===`theorem actual_three_three_three_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3 = [3,3,3]) : False`);
check("early time guard literal",headers[0]?.[0].includes("(early : t < 100)"));
check("late theorem call unchanged",source.includes("t n d can late head")&&source.includes("by_cases late : 100 ≤ t"));
check("finite certificate contract literal",contracts.finite_certificate.literal_header===source.match(/private theorem early_rows_checked[\s\S]*?(?= := by)/)[0]);
check("certificate explicitly not run",contracts.finite_certificate.execution==="NOT_RUN");
check("no public predicates",contracts.definitions.length===0&&contracts.counts.expanded_predicates===0);
check("whole provider inventory literal",same(plan.providers,parent.providers));
check("single literal pending late target",same(plan.pending_providers,[parent.targets[0]]));
check("provider count26",Object.keys(plan.providers).length===26&&plan.inherited_provider_count===26);
for(const [m,row]of Object.entries(parent.providers)){
 check("literal provider "+m,same(plan.providers[m],row));
 check("literal provider graph "+m,same(plan.graph[m],parent.graph[m]));
}
check("late graph row literal",same(plan.graph[parent.targets[0].module],parent.graph[parent.targets[0].module]));
const target=plan.targets[0];
check("single target",plan.targets.length===1&&target.module==="P196.Direct196Overflow.BThreeThreeThreeExclusion");
for(const [key,path]of [["source","BThreeThreeThreeExclusion.lean"],["audit","FULL_AUDIT.lean"],["imported_audit","IMPORTED_AUDIT.lean"]])
 check("target exact "+key,same(target[key],H.pin(S[path])));
check("target source-only no object",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
check("target graph imports",same(plan.graph[target.module],target.imports));
const visited=new Set(),active=new Set(),computed=[];
function visit(m){
 if(plan.standard_roots.includes(m))return;
 if(active.has(m))throw Error("cycle "+m);
 if(visited.has(m))return;
 if(!Array.isArray(plan.graph[m]))throw Error("missing "+m);
 active.add(m);for(const d of plan.graph[m])visit(d);active.delete(m);visited.add(m);computed.push(m);
}
visit(target.module);
check("all28 nodes reachable",visited.size===28&&Object.keys(plan.graph).length===28);
check("minimal exact order",same(computed,plan.topological_order));
check("exact target closure",same(computed,plan.minimal_target_closures[target.module]));
const edges=Object.values(plan.graph).reduce((n,a)=>n+a.filter(x=>!plan.standard_roots.includes(x)).length,0);
check("project edge count43",edges===43&&plan.project_import_edges===43);
check("all count fields",plan.node_count===28&&plan.reachable_node_count===28&&plan.pending_provider_count===1&&plan.target_count===1);
for(const [role,obj]of Object.entries(I.accepted_api_sources)){
 const row=plan.providers[obj.module];
 check("accepted API whole source "+role,!!row&&same(H.pin(obj.body),{bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git_blob}));
}
check("accepted reverse API exact availability",I.accepted_api_sources.foundation.body.includes("theorem reverse10_value (d : Nat → Nat) (L : Nat)")&&source.includes("DecimalDigits.reverse10_value (earlyDigit t) (earlyWidth t)"));
check("accepted uniqueness exact availability",I.accepted_api_sources.canonical_uniqueness.body.includes("theorem canonical_unique {n : Nat}")&&source.includes("canonical_unique can tableCan"));
check("accepted prefix API exact availability",I.accepted_api_sources.prefix.body.includes("theorem wordPrefix_eq_range_map")&&source.includes("simp only [wordPrefix_eq_range_map]"));
check("both finite digit indices covered",source.includes("have inWidth : i < n := by omega")&&source.includes("have reflectedInWidth : n-1-i < n := by omega"));
check("same actual row transfer",source.includes("rw [early_orbit t early]")&&source.includes("samePrefix.symm.trans head"));
check("bounded actual induction",source.includes("private theorem early_orbit (t : Nat) :\n    t < 100 →")&&source.includes("rw [ih (by omega), early_step t (by omega)]"));
check("zero execution or acquisition scope",I.scope.native_actions===0&&I.scope.accepted_provider_replays===0&&I.scope.object_acquisitions===0&&I.scope.forward_closure_generations===0&&I.scope.orbit_sequence_generations===0);
const failed=checks.filter(x=>!x.passed);
return {schema:"p196-early333-author-check-result.v1",status:failed.length?"FAIL_SOURCE_DATA_CHECK":"PASS_SOURCE_DATA_CHECK_KERNEL_NOT_RUN",passed:checks.length-failed.length,failed:failed.length,checks,profiles,qualification:"JavaScript validates fixed supplied rows, source/audit/plan identities and accepted API bindings. It does not execute Lean or generate a new orbit sequence, forward closure or accepted certificate.",kernel_executed:false,native_actions:0};
