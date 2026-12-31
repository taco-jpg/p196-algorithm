
const checks=[];
const need=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>s.replace(/\s+/g," ").trim();
const S=I.selected.source,F=I.selected.full,A=I.selected.imported;
const C=JSON.parse(I.selected.contracts),P=JSON.parse(I.selected.plan),V=JSON.parse(I.selected.inverse),B=JSON.parse(I.selected.bindings);
const O=JSON.parse(I.parents.same_w.plan),G=JSON.parse(I.parents.cuts.plan),E=I.expected,T=P.targets[0];
const importLines=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
const printLines=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
function decl(s,kind,name){const a=s.indexOf(kind+" "+name+"\n");if(a<0)return null;const rest=s.slice(a);const m=/\n(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|end)\s/.exec(rest);return (m?rest.slice(0,m.index):rest).trimEnd()+"\n";}
function bodyOf(d){return d.slice(d.indexOf(" :=\n")+4).trimEnd();}
function binderNames(h){const r=[];let depth=0,start=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth===0)start=i+1;depth++;}else if(h[i]===")"){depth--;if(depth===0){const g=h.slice(start,i),c=g.indexOf(":");if(c>0)r.push(...g.slice(0,c).trim().split(/\s+/));}}}return r;}
function groupedBody(d,start){const a=d.indexOf(start);if(a<0)return null;let depth=0;for(let i=a;i<d.length;i++){if(d[i]==="(")depth++;if(d[i]===")"){depth--;if(depth===0)return d.slice(a,i+1);}}return null;}
function conjuncts(s){s=s.slice(1,-1);let depth=0,parts=[],start=0;const open="([{⟨",close=")]}⟩";for(let i=0;i<s.length;i++){if(open.includes(s[i]))depth++;if(close.includes(s[i]))depth--;if(s[i]==="∧"&&depth===0){parts.push(s.slice(start,i).trim());start=i+1;}}parts.push(s.slice(start).trim());return parts;}
for(const[n,b,p]of [["source",S,E.source],["full",F,E.full],["imported",A,E.imported],["plan",I.selected.plan,E.plan]])need(n+"_exact_identity",eq(H.pin(b),p));
need("source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("zero_native",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
need("target_module",T.module===E.module&&C.module===E.module);
need("target_exact_three_imports",eq(importLines(S),T.imports)&&eq(T.imports,["Lean","P196.Direct196Overflow.BTwelveSecondThirteenNineSelectedReturn","P196.Direct196Overflow.BFifteenZeroNineGrowingCuts"]));
need("target_pin_joins",eq(T.source,E.source)&&eq(T.audit,E.full)&&eq(T.imported_audit,E.imported));
need("no_placeholder_or_new_computation",!/(^|\W)(sorry|admit|axiom|native_decide|unsafe|by_contra)(\W|$)/m.test(S)&&!/(#eval|decide\s*\+kernel|lookupC|FwdW3)/.test(S));
need("full3_pred2",C.theorems.length===3&&C.definitions.length===2&&T.full_theorems===3&&T.predicate_bodies===2);
const pubs=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>E.namespace+"."+x[1]);
const defs=[...S.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(x=>E.namespace+"."+x[1]);
need("public_names",eq(pubs,T.theorem_endpoints)&&eq(pubs,C.theorems.map(x=>x.name)));
need("definition_names",eq(defs,T.definition_endpoints)&&eq(defs,C.definitions.map(x=>x.name)));
for(const[i,t]of C.theorems.entries()){
 const n=t.name.split(".").at(-1),d=decl(S,"theorem",n),head=d.slice(0,d.indexOf(" := by"));
 need("theorem_header_"+i,head===t.source_header);
 need("theorem_args_"+i,eq(binderNames(head),t.arguments)&&t.arguments.length===E.public_argument_counts[i]);
 need("full_example_"+i,F.includes(t.example_header+" := by\n  exact _root_."+t.name+" "+t.arguments.join(" ")));
 need("header_is_literal_"+i,t.example_header===head.replace("theorem "+n,"example"));
}
for(const[i,d]of C.definitions.entries()){
 const n=d.name.split(".").at(-1),actual=decl(S,"def",n),at=actual.indexOf(" :=\n");
 need("definition_header_"+i,actual.slice(0,at)===d.literal_header);
 need("definition_body_"+i,bodyOf(actual)===d.literal_body);
 need("full_expanded_body_"+i,F.includes(d.literal_body+"\n    ) := rfl"));
 need("definition_has_no_helper_"+i,!/^(?:private )?theorem /m.test(d.literal_body));
}
const endpoints=[...pubs,...defs];
for(const[n,b]of [["source",S],["full",F],["imported",A]])need(n+"_ordered_axiom_queries",eq(printLines(b),endpoints));
need("audit_target_import",eq(importLines(F),[E.module])&&eq(importLines(A),[E.module]));
need("full_namespace_scope",F.includes("open "+E.namespace+"\n"));
need("audit_five_literal_examples",(F.match(/^example\b/gm)||[]).length===5);
const newInner=decl(S,"def","TwelveSecondThirteenNineGrowingCutsAt"),newOuter=decl(S,"def","ThirteenFiveNineFifteenGrowingCutsAt");
need("inverse_selected_inner",newInner===V.inner.selected);
need("inverse_selected_outer",newOuter===V.outer.selected);
let ii=V.inner.selected;for(const op of V.inner.operations){if(op.kind==="delete_exact_suffix"){need("inverse_suffix_unique",ii.endsWith(op.text));ii=ii.slice(0,-op.text.length);}else if(op.kind==="replace_once"){need("inverse_inner_rename_once",ii.split(op.from).length===2);ii=ii.replace(op.from,op.to);}else if(op.kind==="restore_trailing_newline")ii=ii.trimEnd()+"\n";}
need("complete_inner_inverse",ii===V.inner.original&&ii===decl(I.parents.same_w.source,"def","TwelveSecondThirteenNineCombinedEarlierAt"));
let oo=V.outer.selected;for(const op of V.outer.operations){need("inverse_outer_unique_"+op.from,oo.split(op.from).length===2);oo=oo.replace(op.from,op.to);}
need("complete_outer_inverse",oo===V.outer.original&&oo===decl(I.parents.same_w.source,"def","ThirteenFiveNineFifteenSelectedAt"));
for(const[n,selected,old,start,count]of [["inner",newInner,V.inner.original,"(\n    b<2",37],["outer",newOuter,V.outer.original,"(\n    a<2",86]]){
 const x=groupedBody(selected,start),y=groupedBody(old,start);need(n+"_whole_original_group",x!==null&&x===y);
 const parts=conjuncts(x);need(n+"_original_field_count",parts.length===count,{count:parts.length});
 parts.forEach((p,i)=>need(n+"_field_"+i,p===conjuncts(y)[i]));
}
need("same_inner_destructure",S.includes("⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,body,zeroHistory,selected⟩ := history"));
need("same_inner_reconstruction",S.includes("⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,retained,zeroHistory,selected,cuts⟩"));
need("same_outer_destructure",S.includes("⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,earlier,zeroCase⟩ := history"));
need("same_outer_reconstruction",S.includes("⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,refined,zeroCase⟩"));
need("original_a0_continuation",newInner.includes("_root_.Direct196Overflow.BThreeZeroEighteenSixTenReturn.ThreeZeroEighteenSixTenEarlierAt\n        (t-2) R z"));
need("original_a1_mode",newInner.includes("(a=1 → R+1=K ∧ carry (columnSum z R) R=1)"));
need("original_a0_u0",newOuter.includes("(a=0 → u=0)"));
need("same_row_universal_suffix",newInner.includes("(∀ p j c f : Nat,")&&newInner.includes("wordPrefix (columnSum z R) 5="));
need("old_terminal_h_retained",newInner.includes("∃ p j c f h : Nat,")&&newInner.includes("SevenColumn.carry (7+u-5*b+9*f) h=f"));
need("roomZ_from_old_body",S.includes("canZ,_adZ,roomZ,_clockZ")&&newInner.includes("9≤R"));
need("old_parameter_bits",S.includes("⟨bBit,_guard")&&S.includes("uBit,width,clock,y,K,b,z,R"));
need("three_cut_conclusion",newInner.includes("(p=0 → j=1 → 1≤b+c) ∧\n      (p=1 → b+c≤1) ∧\n      (p=0 → j=0 → b≠c → f=1)"));
for(const[i,b]of B.bindings.entries()){need("ordered_call_"+i,S.includes(b.source_call));need("ordered_arity_"+i,b.expected.length===b.actual.length);b.actual.forEach((a,j)=>need("call_"+i+"_argument_"+j,typeof a==="string"&&a.length>0,{expected:b.expected[j],actual:a}));}
need("binding_total_38",B.bindings.reduce((a,b)=>a+b.actual.length,0)===38);
const parentContracts=JSON.parse(I.parents.same_w.contracts),coreContracts=JSON.parse(I.parents.cuts.contracts);
need("cut_call_exact_public_arity",eq(coreContracts.theorems.at(-1).arguments,B.bindings[0].expected));
const actualName="previous_thirteen_five_nine_fifteen_growing_cuts",parentName="previous_thirteen_five_nine_fifteen_selected";
const newH=decl(S,"theorem",actualName).split(" := by")[0],oldH=decl(I.parents.same_w.source,"theorem",parentName).split(" := by")[0];
need("actual_entry_hypotheses_literal",newH===oldH.replace(parentName,actualName).replace("ThirteenFiveNineFifteenSelectedAt","ThirteenFiveNineFifteenGrowingCutsAt"));
need("actual_entry_parent_called_once",S.split("_root_.Direct196Overflow.BTwelveSecondThirteenNineSelectedReturn.previous_thirteen_five_nine_fifteen_selected").length===2);
need("cut_parent_called_once",S.split("_root_.Direct196Overflow.BFifteenZeroNineGrowingCuts.actual_fifteen_zero_or_nine_parameter_restrictions").length===2);
need("source_parent_pin",eq(H.pin(I.parents.same_w.source),E.source_parent));
need("cut_parent_pin",eq(H.pin(I.parents.cuts.source),E.cut_parent));
need("provider_count",Object.keys(P.providers).length===124&&P.inherited_provider_count===124);
for(const[m,r]of Object.entries(P.providers)){need("provider_literal_"+m,eq(r,O.providers[m])&&eq(r,G.providers[m]));need("provider_graph_"+m,eq(P.graph[m],O.graph[m]));}
for(const[m,r]of Object.entries(O.pending_providers))need("old_pending_literal_"+m,eq(r,P.pending_providers[m]));
for(const r of [...O.targets,...G.targets])need("parent_target_moved_literal_"+r.module,eq(r,P.pending_providers[r.module])&&r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);
need("pending8",Object.keys(P.pending_providers).length===8&&P.pending_provider_count===8);
for(const[m,a]of Object.entries(O.graph))need("old_graph_literal_"+m,eq(a,P.graph[m]));
need("new_core_graph",eq(P.graph[G.targets[0].module],G.targets[0].imports));
need("target_graph",eq(P.graph[E.module],T.imports));
const standard=new Set(P.standard_roots),seen=new Set(),active=new Set(),order=[];let graphError=null;
function visit(n){if(standard.has(n)||seen.has(n))return;if(!P.graph[n])throw Error("missing "+n);if(active.has(n))throw Error("cycle "+n);active.add(n);for(const q of P.graph[n])visit(q);active.delete(n);seen.add(n);order.push(n);}
try{visit(E.module);}catch(e){graphError=String(e);}
need("acyclic_complete_graph",graphError===null,graphError);
need("all_nodes_reachable",seen.size===Object.keys(P.graph).length&&seen.size===133);
need("topological_order",eq(order,P.topological_order));
const edges=Object.values(P.graph).reduce((a,b)=>a+b.filter(x=>!standard.has(x)).length,0);
need("exact204_edges",edges===204&&P.project_import_edges===204);
need("minimal_target_closure",eq(P.minimal_target_closures[E.module].modules,order)&&P.minimal_target_closures[E.module].nodes===133);
const peer=JSON.parse(I.parents.cuts.distinct_peer_report);
need("parent_peer_exact_selection",peer.selected.source===E.cut_parent.git_blob&&peer.checks.failed===0&&peer.status==="CLOSED_SOURCE_API_REVIEW_NATIVE_PENDING");
return{schema:"p196-g15-same-w-author-check-result.v1",status:checks.some(c=>!c.pass)?"FAIL_SOURCE_CHECK_ONLY":"PASS_SOURCE_CHECK_ONLY_UNCOMPILED",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,selected:{source:E.source,full:E.full,imported:E.imported,plan:E.plan},counts:{full_theorems:3,predicate_bodies:2,providers:124,pending:8,nodes:133,edges:204,ordered_calls:4,ordered_arguments:38},expected_query_counts:[5,0,5,5],native_actions:0,kernel_actions:0,accepted_provider_replays:0,qualification:"Executed source/statement/identity checks only. No parent proof, local profile, actual orbit or native certificate was rerun."};
