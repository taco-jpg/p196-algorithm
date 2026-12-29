"use strict";
function checkBinding(B){
 const O=JSON.parse(B.before),C=JSON.parse(B.current),G=JSON.parse(B.genuine),A=JSON.parse(B.api),U=JSON.parse(B.union),R=C.candidates.find(x=>x.id==="twoeight"),T=C.additional_received_import_only[0],q=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,pass)=>q.push({name,pass:!!pass});
 for(const r of O.candidates){const s=C.candidates.find(x=>x.id===r.id);add("unchanged_source_api:"+r.id,["source","audit","api","source_tree","imports","endpoints","raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"].every(k=>eq(r[k],s[k])));}
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])add("current_genuine:"+k,eq(G[k],A[k])&&eq(G[k],R[k]));
 add("current_origins",G.source_origin===R.core&&G.audit_origin===R.audit.commit&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.checks_failed===0);
 add("eight_reviews",C.candidates.length===8&&C.candidates.every(r=>r.genuine?.status==="SOURCE_API_PASS_NATIVE_PENDING"));
 const N=[...U.providers,{module:T.module,imports:T.imports},...C.candidates],S=new Set(N.map(x=>x.module)),two=C.current_next2.accepted_modules.map(x=>x.module),order=[...U.order,T.module,...C.prospective_scope.order],edges=N.flatMap(n=>(n.imports||[]).filter(m=>S.has(m)).map(m=>[m,n.module])),std=new Set(U.standard_modules||[]);
 add("selected139",U.providers.length===138&&!U.providers.some(x=>x.module===T.module)&&C.prospective_scope.retained_providers===139);
 add("147_nodes_287_edges",S.size===147&&edges.length===287);
 add("all_imports_resolved",N.every(n=>(n.imports||[]).every(m=>S.has(m)||std.has(m)||m==="Std"||m==="Lean")));
 add("topological_order",order.length===147&&edges.every(([a,b])=>order.indexOf(a)<order.indexOf(b)));
 add("next2_independent",two.every(m=>!S.has(m))&&N.every(n=>(n.imports||[]).every(m=>!two.includes(m))));
 add("scope8_19_24",C.prospective_scope.modules===8&&C.prospective_scope.endpoints===19&&C.prospective_scope.native_stages===24);
 add("no_execution",Object.values(C.operations).every(x=>x===0)&&!C.activation_allowed&&!C.prospective_scope.ready);
 return {passed:q.filter(x=>x.pass).length,failed:q.filter(x=>!x.pass).length,checks:q,old_source_suite_rerun:false};
}
module.exports={checkBinding};
