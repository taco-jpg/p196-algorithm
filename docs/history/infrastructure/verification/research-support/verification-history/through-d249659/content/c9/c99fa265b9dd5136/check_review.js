
"use strict";
const H=new Function(I.hash_helper.body)();
const checks=[],failures=[];
function ck(group,id,ok,detail){const x={group,id,pass:!!ok};if(!ok){x.detail=detail===undefined?null:detail;failures.push(x);}checks.push(x);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function norm(s){return s.replace(/\s+/g,"");}
function pins(group,id,body,p){const got=H.pin(body);for(const k of ["bytes","sha256","git_blob"])ck(group,id+"."+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;}
function imports(s){return [...s.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function decl(s,name){const rx=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*(?:theorem|def|lemma|abbrev)\\s+"+name+"\\b","m");const m=rx.exec(s);if(!m)return null;const start=m.index;const tail=s.slice(start+m[0].length);const end=/\n(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|lemma|abbrev|macro|namespace|end)\b/.exec(tail);return s.slice(start,end?start+m[0].length+end.index:s.length).trimEnd();}
for(const k of ["selected_author_inputs","original_source","original_plan","selected_contract","exact_repair","core_parent_plan","baseline124","foundation_api","previous_columns_api","hash_helper"])pins("custody",k,I[k].body,I[k].pin);
const A=JSON.parse(I.selected_author_inputs.body),P=JSON.parse(A.plan.body),O=JSON.parse(I.original_plan.body),C=JSON.parse(I.core_parent_plan.body),B=JSON.parse(I.baseline124.body),R=JSON.parse(I.exact_repair.body),K=JSON.parse(I.selected_contract.body);
const mod="P196.Direct196Overflow.BFifteenZeroSixSeventeenAncestry",ns="Direct196Overflow.BFifteenZeroSixSeventeenAncestry",core="P196.Direct196Overflow.BFifteenZeroNineGrowingCuts",ten="P196.Direct196Overflow.BTenEighteenZeroNineReturn",last="P196.Actual196TwoFourteenOuterLastRows";
const S=A.source.body,F=A.full.body,J=A.imported.body,T=P.targets[0];
for(const k of ["source","full","imported","plan","parent_plan","core"])pins("selected",k,A[k].body,A[k].pin);
for(const [m,a] of Object.entries(A.references))pins("api-identity",m,a.body,a.pin);
ck("selected","module",A.module===mod&&T.module===mod&&A.namespace===ns);
ck("selected","current.source",A.source.pin.git_blob===I.expected_current.source);
ck("selected","current.plan",A.plan.pin.git_blob===I.expected_current.plan);
ck("selected","current.full",A.full.pin.git_blob===I.expected_current.full);
ck("selected","current.imported",A.imported.pin.git_blob===I.expected_current.imported);
ck("selected","plan.parsed",eq(P,A.plan.data));
ck("selected","parent.parsed",eq(JSON.parse(A.parent_plan.body),A.parent_plan.data));
ck("selected","source.imports",eq(imports(S),["Lean",core]));
ck("selected","core.imports",eq(imports(A.core.body),["Lean",ten]));
ck("selected","strict.options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
ck("selected","no-proof-placeholder",!/\b(?:sorry|admit|sorryAx|unsafe|native_decide|implemented_by)\b/.test(S));
ck("delta","finding",R.finding==="P0617-TACTIC-01"&&R.status==="SOURCE_READINESS_CORRECTION_NOT_NATIVE_FAILURE");
ck("delta","old.pin",eq(R.original,I.original_source.pin));
ck("delta","new.pin",eq(R.selected,A.source.pin));
ck("delta","two.edit.count",R.edits.length===1&&R.edits[0].occurrences===2);
const before="    by_contra nonzero\n",after="    apply Classical.byContradiction\n    intro nonzero\n";
ck("delta","exact.edit",R.edits[0].before===before&&R.edits[0].after===after);
ck("delta","old.occurrences",I.original_source.body.split(before).length-1===2);
ck("delta","new.occurrences",S.split(after).length-1===2);
ck("delta","forward",I.original_source.body.split(before).join(after)===S);
ck("delta","inverse",S.split(after).join(before)===I.original_source.body);
ck("delta","no.bare.by_contra",!/\bby_contra\b/.test(S));
ck("delta","no.native.failure",R.native_actions===0&&R.original_source_entry===false&&R.successor_source_entry===false);
ck("delta","author.bound.repair",eq(A.source_readiness_delta,R));
const op=JSON.parse(I.original_plan.body);op.targets[0].source=A.source.pin;
ck("delta","plan.only.source",eq(op,P));
const dn="FifteenZeroSixSeventeenHistoryAt",tn="actual_fifteen_zero_six_seventeen_ancestry";
const sd=decl(S,dn),st=decl(S,tn),od=decl(I.original_source.body,dn),ot=decl(I.original_source.body,tn);
ck("public","predicate.unchanged",sd===od);
ck("public","theorem.unchanged",st===ot);
ck("public","author.predicate",sd===A.definition.trimEnd());
ck("public","author.theorem",st===A.public_theorem.trimEnd());
const expectedType="(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[15,0,6,17]) : FifteenZeroSixSeventeenHistoryAt t n d";
ck("public","only.original.premises",norm(st.split(":= by")[0].replace(/^theorem\s+\w+/,""))===norm(expectedType));
ck("public","one.public.theorem",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[tn]));
ck("public","one.public.predicate",eq([...S.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),[dn]));
const defBody=sd.slice(sd.indexOf(":=")+2).trim();
const auditBody=F.slice(F.indexOf("↔")+1,F.indexOf(":= Iff.rfl")).trim();
ck("audit","full.literal.predicate",defBody===auditBody);
const exampleType=F.slice(F.indexOf("example")+7,F.indexOf(":= by")).replaceAll(ns+".","");
ck("audit","full.literal.type",norm(exampleType)===norm(expectedType));
ck("audit","full.application",F.includes(ns+"."+tn+"\n    t n d room can head"));
const queries=[ns+"."+tn,ns+"."+dn];
ck("audit","full.queries",eq([...F.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),queries));
ck("audit","imported.queries",eq([...J.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),queries));
ck("audit","full.two.examples",([...F.matchAll(/^example\b/gm)]).length===2);
ck("audit","predicate.has.no.private.helper",!/\b(?:private|protected)\s+(?:theorem|def)\b/.test(auditBody));
ck("audit","imports",eq(imports(F),[mod])&&eq(imports(J),[mod]));
const edges=[
 {src:"e",dst:"d",sw:"n",dw:"n",time:"t-1",mode:0,head:"[7,10,2,18]"},
 {src:"z",dst:"e",sw:"R",dw:"n",time:"t-1-1",mode:1,head:"[16,12,9,8]"},
 {src:"x",dst:"z",sw:"R",dw:"R",time:"t-1-1-1",mode:0,head:"[8,6,4,14]"},
 {src:"y",dst:"x",sw:"R",dw:"R",time:"t-1-1-1-1",mode:0,head:"[4,3,2,7]"},
 {src:"v",dst:"y",sw:"R",dw:"R",time:"t-1-1-1-1-1",mode:0,head:"[2,1,11,3]"}
];
let expected="∃ e z x y v : Nat → Nat, ∃ R : Nat,\n5≤t ∧ 5≤R ∧ R+1=n ∧\n";
expected+=edges.map(e=>"Canonical (orbit 196 ("+e.time+")) "+e.src+" "+e.sw).join(" ∧\n")+" ∧\n";
expected+=edges.map(e=>"Admissible "+e.sw+" (columnSum "+e.src+" "+e.sw+")").join(" ∧\n")+" ∧\n";
expected+=edges.map(e=>[
 "nextWidth (columnSum "+e.src+" "+e.sw+") "+e.sw+"="+e.dw,
 "(∀ i,i<"+e.dw+" → nextColumns (columnSum "+e.src+" "+e.sw+") "+e.sw+" i=columnSum "+e.dst+" "+e.dw+" i)",
 "carry (columnSum "+e.src+" "+e.sw+") "+e.sw+"="+e.mode,
 "wordPrefix (columnSum "+e.src+" "+e.sw+") 4="+e.head
].join(" ∧\n")).join(" ∧\n");
ck("composition","entire.expected.history",norm(defBody)===norm(expected));
for(const e of edges){
 ck("composition",e.src+".same.canonical",norm(defBody).includes(norm("Canonical (orbit 196 ("+e.time+")) "+e.src+" "+e.sw)));
 ck("composition",e.src+".same.map",norm(defBody).includes(norm("nextColumns (columnSum "+e.src+" "+e.sw+") "+e.sw+" i=columnSum "+e.dst+" "+e.dw+" i")));
}
ck("composition","no.fifth.restriction",!/\b(?:5|6|7)\s*=/.test(defBody)&&!defBody.includes("wordPrefix (columnSum v R) 5"));
ck("composition","fourth-row.clock",st.includes("actual_width_four_positive\n    (t-1-1-1-1) R y (by omega) canY"));
ck("composition","full.constructor",norm(st).includes(norm("exact ⟨e,z,x,y,v,R,clock,roomR,width, canE,canZ,canX,canY,canV,adE,adZ,adX,adY,adV, nextE,mapsE,zeroE,headE,nextZ,mapsZ,oneZ,headZ, nextX,mapsX,zeroX,headX,nextY,mapsY,zeroY,headY, nextV,mapsV,zeroV,headV⟩")));
ck("composition","ordered.calls",[
 "first_nongrowing t n d room can head",
 "second_growing (t-1) n e room canE headE",
 "third_nongrowing (t-1-1) R z roomR canZ headZ",
 "fourth_nongrowing (t-1-1-1) R x roomR canX headX",
 "fifth_nongrowing (t-1-1-1-1) R y roomR canY headY"
].every(x=>st.includes(x)));
const docs={...A.references,[core]:A.core,"P196.Foundations.LychrelDigitSums":I.foundation_api,"P196.Direct196Overflow.ZeroGapASecondActual":I.previous_columns_api};
for(const rec of I.api_records){
 const d=docs[rec.module];
 ck("api",rec.module+"."+rec.name+".source",!!d&&eq(H.pin(d.body),rec.source));
 ck("api",rec.module+"."+rec.name+".whole.extract",!!d&&d.body.includes(rec.body));
 ck("api",rec.module+"."+rec.name+".declaration",!!d&&decl(d.body,rec.name)!==null);
}
for(const [alias,m,space] of [["Core",core,"Direct196Overflow.BFifteenZeroNineGrowingCuts"],["Ten",ten,"Direct196Overflow.BTenEighteenZeroNineReturn"],["Last",last,"Actual196TwoFourteenOuterAncestry"]]){
 const macro="macro \"reuse15617"+alias+"[\"";
 const at=S.indexOf(macro),tail=S.slice(at,S.indexOf("\n\n",at));
 ck("private-api",alias+".binding",at>=0&&tail.includes("let supplier := \x60"+m)&&tail.includes("let space := \x60"+space)&&tail.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 const called=[...new Set([...S.matchAll(new RegExp("reuse15617"+alias+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]))];
 for(const name of called)ck("private-api",alias+"."+name,new RegExp("^private (?:theorem|def) "+name+"\\b","m").test(docs[m].body));
}
for(const [m,a] of Object.entries(docs)){
 const row=m===core?P.pending_providers[m]:P.providers[m];
 ck("api-closure",m+".source",!!row&&eq(H.pin(a.body),{bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git_blob}));
 ck("api-closure",m+".header",!!row&&eq(imports(a.body),row.imports));
}
const parentP=JSON.parse(A.parent_plan.body),keys=Object.keys(P.providers);
ck("closure","124.providers",keys.length===124);
ck("closure","one.pending",eq(Object.keys(P.pending_providers),[core]));
ck("closure","one.target",P.targets.length===1);
ck("closure","one.pending.literal",eq(P.pending_providers[core],C.targets[0])&&eq(P.pending_providers[core],parentP.pending_providers[core]));
for(const m of keys){
 ck("provider",m+".baseline.whole",eq(P.providers[m],B.providers[m]));
 ck("provider",m+".core.parent.whole",eq(P.providers[m],C.providers[m]));
 ck("provider",m+".p0.parent.whole",eq(P.providers[m],parentP.providers[m]));
 const row=P.providers[m];
 ck("provider",m+".existing.identity",row.module===m&&row.object&&/^[0-9a-f]{40}$/.test(row.object.git_blob)&&/^[0-9a-f]{64}$/.test(row.object.sha256)&&row.object.bytes>0);
}
const rowMap={...P.providers,...P.pending_providers,[mod]:T},nodes=Object.keys(P.graph),known=new Set(nodes),standards=new Set(P.standard_roots);
ck("closure","exact.nodes",nodes.length===126&&eq([...nodes].sort(),Object.keys(rowMap).sort()));
ck("closure","standards",eq([...standards].sort(),["Lean","Std"]));
let edgeCount=0;
for(const m of nodes){
 ck("graph",m+".declared.imports",eq(P.graph[m],rowMap[m].imports));
 ck("graph",m+".closed.imports",P.graph[m].every(d=>known.has(d)||standards.has(d)));
 edgeCount+=P.graph[m].filter(d=>known.has(d)).length;
}
ck("graph","194.project.edges",edgeCount===194&&P.project_import_edges===edgeCount);
ck("graph","topological.coverage",P.topological_order.length===126&&new Set(P.topological_order).size===126&&eq([...P.topological_order].sort(),[...nodes].sort()));
const pos=new Map(P.topological_order.map((m,i)=>[m,i]));
for(const m of nodes)ck("graph",m+".topological.order",P.graph[m].every(d=>!known.has(d)||pos.get(d)<pos.get(m)));
const seen=new Set(),stack=[mod];while(stack.length){const m=stack.pop();if(seen.has(m))continue;seen.add(m);for(const d of P.graph[m]||[])if(known.has(d))stack.push(d);}
ck("graph","target.reachable.all126",seen.size===126&&P.reachable_node_count===126&&P.node_count===126);
ck("graph","minimal.literal.order",eq(P.minimal_target_closures[mod],P.topological_order)&&P.topological_order.every(m=>seen.has(m)));
ck("graph","core.parent.bound",P.parent_plans.some(x=>x.git_blob===I.core_parent_plan.pin.git_blob));
ck("authority","source.only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.pending_providers[core].status==="SOURCE_ONLY_UNCOMPILED"&&P.pending_providers[core].object===null);
ck("authority","no.actions",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
ck("contract","source",eq(K.source,A.source.pin)&&eq(T.source,A.source.pin));
ck("contract","full",eq(K.full,A.full.pin)&&eq(T.audit,A.full.pin));
ck("contract","imported",eq(K.imported,A.imported.pin)&&eq(T.imported_audit,A.imported.pin));
ck("contract","plan",eq(K.plan,A.plan.pin));
ck("contract","queries",eq(K.query_counts,[0,0,2,2])&&T.full_theorems===1&&T.predicate_bodies===1);
ck("contract","stages",eq(K.stage_order,["compile","official_same_object_replay","imported_axiom_audit","full_literal_type_and_predicate_audit"]));
ck("contract","unentered",K.native_enabled===false&&K.status==="SOURCE_ONLY_UNCOMPILED"&&K.target_object===null);
const invCalls=[...S.matchAll(/reuse15617Ten\[ng_old_inverse\] \(q (\d+)\) (\d+) (\d+) (\d+)/g)].map(m=>({i:+m[1],lo:+m[2],hi:+m[3],y:+m[4]}));
const expectedInv=[[3,0,1,17,18,1,1],[0,0,0,16,8,0,0],[1,0,0,12,6,0,0],[3,0,1,8,14,0,1],[0,0,0,8,4,0,0],[1,0,0,6,3,0,0],[2,0,0,4,2,0,0],[3,0,0,14,7,0,0],[0,0,0,4,2,0,0],[1,0,0,3,1,1,0],[2,0,1,2,11,0,1],[3,1,0,7,3,0,0]];
ck("instantiation","twelve.exact.non9.calls",eq(invCalls,expectedInv.map(r=>({i:r[0],lo:r[1],hi:r[2],y:r[3]}))));
for(let k=0;k<invCalls.length;k++){
 const a=invCalls[k],e=expectedInv[k],d=Math.max(0,a.y-a.lo);
 ck("instantiation","inverse."+k+".guards",a.y>=1&&a.y<=17&&a.y!==9&&a.lo<2);
 ck("instantiation","inverse."+k+".conclusion",10*a.hi+Math.floor(d/2)===e[4]&&d%2===e[5]&&a.hi===e[6]);
}
ck("instantiation","nine.separate",S.includes("reuse15617Ten[ng_zero_zero_nine_bit] (q 2) (carry q 3)\n      (carry q (n-3)) 1 (by decide) cell2"));
ck("instantiation","third.neutral9.cuts",S.includes("have far3 : carry q (n-3)=1 := by simpa using far3raw"));
ck("instantiation","growth.interior.args",S.includes("growing_actual_interior_balance q K 1 7 3 1 ad"));
ck("instantiation","growth.minus.one.args",S.includes("q K 2 3 (carry q (K-1)) ad"));
ck("instantiation","growth.reverse.kept",S.includes("(folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2")&&S.includes("rw [show K-1-3=K-4 by omega,far3] at reverse3"));
ck("instantiation","fourth.growth.bound",S.includes("reuse15617Core[following_bounds] q K 1 8 1 ad")&&S.includes("rw [out1] at bounds"));
ck("instantiation","fifth.growth.bound",S.includes("reuse15617Last[growing_actual_minus_one_balance] q K 1 4 1 ad")&&S.includes("rw [q1,low2,far2] at third"));
const groups={};for(const c of checks){if(!groups[c.group])groups[c.group]={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
return {schema:"p196-b15617-independent-source-checks-v1",status:failures.length?"FAIL_SOURCE_OR_METADATA_CHECKS":"PASS_SOURCE_ONLY_CHECKS",passed:checks.length-failures.length,failed:failures.length,total:checks.length,groups,failures,selected:{source:A.source.pin,plan:A.plan.pin,full:A.full.pin,imported:A.imported.pin},resolved_finding:"P0617-TACTIC-01",qualifications:{execution:"Actual JavaScript checks only",lean:"NOT_RUN",python:"NOT_RUN",native:0,object_acquisitions:0,provider_replays:0,proof_or_graph_replay:0,scope:"Source, full public contracts, called interfaces, metadata and literal Nat instantiation checks; not Lean elaboration or kernel acceptance."},checks};
