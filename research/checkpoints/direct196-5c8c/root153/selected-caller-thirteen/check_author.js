"use strict";
function check(input,H) {
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 const old=JSON.parse(input.parent_plan),plan=JSON.parse(input.selected_plan),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("original source provider rows literal",eq(plan.providers,old.providers));
 add("original pending rows literal",Object.entries(old.pending_providers).every(([m,r])=>eq(plan.pending_providers[m],r)));
 add("old target moved literally",old.targets.every(r=>eq(plan.pending_providers[r.module],r)));
 add("prior custody variants retained",eq(plan.pending_metadata_variants,old.pending_metadata_variants));
 add("prior standard-root reconciliations retained",eq(plan.standard_root_projection_reconciliation,old.standard_root_projection_reconciliation));
 add("parent plan exact identity",H.pin(input.parent_plan).git_blob===plan.parent_plan.git_blob);
 const all={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(r=>[r.module,r]))};
 add("graph and row domains agree",eq(Object.keys(all).sort(),Object.keys(plan.graph).sort()));
 const order=new Map(plan.topological_order.map((m,i)=>[m,i]));
 add("complete acyclic project order",order.size===Object.keys(all).length&&Object.entries(plan.graph).every(([m,ds])=>ds.every(d=>plan.standard_roots.includes(d)||(order.has(d)&&order.get(d)<order.get(m)))));
 add("derived closure counts",plan.node_count===Object.keys(all).length&&plan.project_import_edges===Object.values(plan.graph).flat().filter(d=>!plan.standard_roots.includes(d)).length&&plan.pending_provider_count===Object.keys(plan.pending_providers).length);
 for(const m of input.modules){
  const row=all[m.module],s=m.source,a=m.audit,i=m.imported;
  add(m.module+": source/audit identities",eq(H.pin(s),row.source)&&eq(H.pin(a),row.audit)&&eq(H.pin(i),row.imported_audit));
  const imports=[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  add(m.module+": explicit imports",eq(imports,row.imports)&&eq(imports,plan.graph[m.module]));
  add(m.module+": no prohibited proof placeholder",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\s/gm.test(s));
  const compact=x=>x.replace(/\s+/g,"");
  const header=name=>{const at=s.indexOf("theorem "+name);if(at<0)throw Error("missing theorem "+name);const start=at+("theorem "+name).length;return s.slice(start,s.indexOf(":=",start)).trim();};
  const hs=row.theorem_endpoints.map(n=>header(n.split(".").at(-1)));
  const examples=[...a.matchAll(/\bexample\s+([\s\S]*?)(?::=)/g)].map(x=>x[1]);
  add(m.module+": complete public theorem types audited",hs.every(h=>examples.some(e=>compact(h)===compact(e))));
  const prints=[...i.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].replace(/^_root_\./,""));
  add(m.module+": imported axiom endpoints",eq(prints,[...row.theorem_endpoints,...row.definition_endpoints]));
 }
 const original=input.old_definition.replace("def LateOneCaseLowBranchAt","def SelectedCallerLateOneCaseAt");
 add("same inner existential with only sixth13 exclusion",input.new_definition===original+" ∧\n      columnSum x J 5≠13");
 const rhs=input.new_definition.slice(input.new_definition.indexOf(":=")+2).trim();
 add("expanded new predicate body in full audit",input.modules.at(-1).audit.includes("SelectedCallerLateOneCaseAt t n d = ("+rhs+") := rfl"));
 add("explicit canonical uniqueness join",input.modules.at(-1).source.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU")&&input.modules.at(-1).source.includes("(mapsV i fit).trans (columnsSame i fit).symm"));
 add("acceptance metadata not promoted",plan.accepted_object_provider_count===old.accepted_object_provider_count&&plan.historical_source_rows_with_null_object_metadata===old.historical_source_rows_with_null_object_metadata&&plan.targets.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
 return {schema:"p196.selected-caller-thirteen.author-source-consistency.v1",qualification:"Static source/type/identity checks only; no Lean execution, theorem acceptance, or replay of finite experiments.",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
if(typeof module!=="undefined")module.exports={check};
return check;
