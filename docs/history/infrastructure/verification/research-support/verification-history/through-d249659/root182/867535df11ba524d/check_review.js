
"use strict";
const H=new Function(I.hash_helper.body)(),checks=[],failures=[];
function ck(group,id,ok,details){const c={group,id,pass:!!ok};if(!ok){c.details=details??null;failures.push(c);}checks.push(c);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
function pins(id,o){const p=H.pin(o.body);for(const k of ["bytes","sha256","git_blob"])ck("identity",id+"."+k,p[k]===o.pin[k],{actual:p[k],expected:o.pin[k]});}
function imports(s){return [...s.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));}
function decl(s,n){const match=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*(?:theorem|def|lemma)\\s+"+n+"\\b","m").exec(s);if(!match)return null;const rest=s.slice(match.index+match[0].length);const next=/\n(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|lemma|end|#print)\b/.exec(rest);return s.slice(match.index,next?match.index+match[0].length+next.index:s.length).trimEnd();}
function parts(s){let d=0,at=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(s[i]==="∧"&&d===0){out.push(s.slice(at,i).trim());at=i+1;}}out.push(s.slice(at).trim());return out;}
for(const k of ["author_packet","author_inputs","contract","hash_helper"])pins(k,I[k]);
const A=JSON.parse(I.author_inputs.body),P=JSON.parse(A.plan.body),OP=JSON.parse(A.old_plan.body),PP=JSON.parse(A.p1_plan.body),D=JSON.parse(A.delta.body),C=JSON.parse(I.contract.body);
for(const k of ["source","full","imported","delta","plan","old_source","old_plan","p1_source","p1_full","p1_plan","hash_helper"])pins(k,A[k]);
const S=A.source.body,O=A.old_source.body,F=A.full.body,J=A.imported.body;
ck("selection","source",A.source.pin.git_blob==="b6078b31d69dbf90a182287413ca3edbf8fe4ff7");
ck("selection","plan",A.plan.pin.git_blob==="d61725a0126d03f2a1ba1ed470953a1545389a98");
ck("selection","original",A.old_source.pin.git_blob==="7f88ada8a3dcca19967b6faf7fa99bd9f43cd924");
ck("delta","ten.edits",D.edits.length===10);
ck("delta","original.binding",eq(D.original,A.old_source.pin));ck("delta","selected.binding",eq(D.selected,A.source.pin));
let f=O;D.edits.forEach((e,i)=>{ck("delta","forward."+i+".count",f.split(e.before).length-1===e.count);f=f.split(e.before).join(e.after);});
ck("delta","whole.forward",f===S);
let back=S;[...D.edits].reverse().forEach((e,i)=>{ck("delta","inverse."+i+".count",back.split(e.after).length-1===e.count);back=back.split(e.after).join(e.before);});
ck("delta","whole.inverse",back===O);
const ns="Direct196Overflow.BTwelveSecondThirteenNineOneBranchCuts",mod="P196."+ns;
const parent="P196.Direct196Overflow.BTwelveSecondThirteenNineAllGrowingCuts",p1mod="P196.Direct196Overflow.BFifteenNineFifteenThreeObstruction";
ck("selection","imports",eq(imports(S),["Lean",parent,p1mod]));
ck("selection","no.proof.placeholder",!/\b(?:sorry|admit|sorryAx|unsafe|native_decide|by_contra)\b/.test(S));
ck("selection","strict.source",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
const rename=s=>s.replaceAll("AllGrowingCuts","OneBranchCuts").replaceAll("_all_growing_cuts","_one_branch_cuts");
const names=A.definitions.map(x=>x.name),pnames=A.public_declarations.map(x=>x.name);
ck("public","three.theorems",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),pnames)&&pnames.length===3);
ck("public","two.predicates",eq([...S.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),names)&&names.length===2);
const oldDefs=names.map(n=>decl(O,n.replace("OneBranchCuts","AllGrowingCuts")));
for(let i=0;i<names.length;i++){
 const d=decl(S,names[i]);const exact=A.definitions[i];
 ck("predicate",names[i]+".header",norm(d.slice(0,d.indexOf(": Prop :=")))===norm(exact.header));
 const body=d.slice(d.indexOf(": Prop :=")+": Prop :=".length).trim();
 ck("predicate",names[i]+".whole.input",body===exact.body.trim());
 let expected=rename(oldDefs[i]);
 if(i===0)expected=expected.replace("      (p=1 → b≠c → f=0))","      (p=1 → b≠c → f=0) ∧\n      (p=1 → b+c=1 ∧ f=0))");
 ck("predicate",names[i]+".only.intended.refinement",d===expected);
 ck("predicate",names[i]+".full.literal.audit",F.includes(exact.body+"\n    ) := rfl"));
}
for(let i=0;i<A.original_literal_groups.length;i++){
 const g=A.original_literal_groups[i],fields=parts(g.body);
 ck("retention","group."+i+".whole.old",O.includes(g.body));
 ck("retention","group."+i+".whole.new",S.includes(g.body));
 ck("retention","group."+i+".field.count",fields.length===[37,86][i]&&g.count===fields.length);
 fields.forEach((x,j)=>ck("retention","group."+i+".field."+j,S.includes(x)&&O.includes(x)));
}
const examples=F.split(/\nexample\b/).slice(1);
ck("audit","five.examples",examples.length===5);
for(let i=0;i<pnames.length;i++){
 const d=decl(S,pnames[i]),header=d.slice(0,d.indexOf(":= by")).trimEnd(),wanted=A.public_declarations[i];
 ck("audit",pnames[i]+".source.header",header===wanted.header);
 const noName=header.replace(/^theorem\s+\w+/,"");
 ck("audit",pnames[i]+".full.header",norm(examples[i].split(":= by")[0])===norm(noName));
 ck("audit",pnames[i]+".full.application",examples[i].includes("exact "+ns+"."+pnames[i]+" "+wanted.args));
}
const queries=[...pnames,...names].map(x=>ns+"."+x);
for(const [tag,text] of [["source",S],["full",F],["imported",J]])ck("audit",tag+".ordered.queries",eq([...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),queries));
ck("audit","declared.queries",eq(A.queries,queries)&&eq(C.ordered_queries,queries));
ck("audit","imports",eq(imports(F),[mod])&&eq(imports(J),[mod]));
const previousNew=decl(S,pnames[2]).split(":= by")[0],previousOld=decl(O,pnames[2].replace("_one_branch_cuts","_all_growing_cuts")).split(":= by")[0];
ck("callers","original.entrance.unchanged",previousNew===rename(previousOld));
ck("callers","inner.parent.direct",S.includes("(history : _root_.Direct196Overflow.BTwelveSecondThirteenNineAllGrowingCuts.TwelveSecondThirteenNineAllGrowingCutsAt\n      t n a u d)"));
ck("callers","outer.parent.direct",S.includes("(history : _root_.Direct196Overflow.BTwelveSecondThirteenNineAllGrowingCuts.ThirteenFiveNineFifteenAllGrowingCutsAt\n      t n u d)"));
ck("callers","original.previous.arguments",S.includes("previous_thirteen_five_nine_fifteen_all_growing_cuts\n      t n u d room ubit can head"));
ck("callers","same.inner.witnesses",S.includes("⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,body,zeroHistory,selected,oldCuts⟩")&&S.includes("⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,retained,zeroHistory,selected,cuts⟩"));
ck("callers","same.outer.witnesses",S.includes("refine_twelve_second_thirteen_nine_one_branch_cuts (t-3) W a u w earlier")&&S.includes("⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,refined,zeroCase⟩"));
ck("callers","body.retained.once",S.includes("have retained := body")&&S.includes("_sixthY,_reverseY,canZ,_adZ,roomZ,_clockZ,\n    _nextZ,_mapsZ,_modeZ⟩ := body"));
const obstruction="actual_fifteen_nine_fifteen_three_impossible";
const hd=decl(A.p1_source.body,obstruction).split(":= by")[0].trimEnd();
ck("supplier-api","exact.p1.header",hd===I.p1_public_header);
const expected="(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[15,9,15,3]) : False";
ck("supplier-api","only.room6.can.head4",norm(hd.replace(/^theorem\s+\w+/,""))===norm(expected));
ck("supplier-api","full.p1.type",A.p1_full.body.includes("    (head : wordPrefix (columnSum d n) 4=[15,9,15,3]) : False := by"));
ck("supplier-api","same.actual.call",S.includes("_root_.Direct196Overflow.BFifteenNineFifteenThreeObstruction."+obstruction+"\n          (t-2) R z (by omega) canZ fourHead"));
ck("new-proof","j.bit.forces.one",S.includes("intro pone\n      have jone : j=1 := by omega")&&S.includes("p<2 → j<2 → c<2 → f<2 → p≤j"));
ck("new-proof","old.upper.projection",S.includes("have upper : b+c≤1 := prior.2.1 pone"));
ck("new-proof","nonzero.contradiction",S.includes("have nonzero : b+c≠0 := by\n        intro sumZero\n        have bzero : b=0 := by omega\n        have czero : c=0 := by omega"));
ck("new-proof","head.same.z",S.includes("have fourHead : wordPrefix (columnSum z R) 4=[15,9,15,3]")&&S.includes("rw [value0,value1,value2,value3]"));
ck("new-proof","unit.from.bounds",S.includes("have unit : b+c=1 := by omega\n      have cross : b≠c := by omega"));
ck("new-proof","old.cross.projection",S.includes("exact ⟨unit,prior.2.2.2.2 pone cross⟩"));
ck("new-proof","all.five.old.constraints",S.includes("exact ⟨prior.1,prior.2.1,prior.2.2.1,prior.2.2.2.1,\n      prior.2.2.2.2,unitPair⟩"));
const oldRows=OP.providers,p1Rows=PP.providers,newRows=P.providers;
ck("union","shared124",Object.keys(oldRows).filter(m=>p1Rows[m]).length===124);
ck("union","new8",Object.keys(p1Rows).filter(m=>!oldRows[m]).length===8);
ck("union","exact133",Object.keys(newRows).length===133&&eq(Object.keys(newRows).sort(),Object.keys({...oldRows,...p1Rows}).sort()));
for(const [m,row] of Object.entries(oldRows))ck("providers",m+".old.literal",eq(newRows[m],row));
for(const [m,row] of Object.entries(p1Rows))ck("providers",m+".p1.literal",eq(newRows[m],row));
ck("union","overlays.literal",eq(P.explicit_current_overlays,OP.explicit_current_overlays));
for(const [m,row] of Object.entries(OP.pending_providers))ck("pending",m+".old.literal",eq(P.pending_providers[m],row));
for(const row of Object.values(PP.pending_providers))ck("pending",row.module+".p1.literal",eq(P.pending_providers[row.module],row));
for(const row of [...OP.targets,...PP.targets])ck("pending",row.module+".prior.target.literal",eq(P.pending_providers[row.module],row));
ck("pending","exact12",Object.keys(P.pending_providers).length===12);
for(const [m,row] of Object.entries(P.pending_providers))ck("pending",m+".not.admitted",row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
const T=P.targets[0],rows={...P.providers,...P.pending_providers,[mod]:T},nodes=Object.keys(P.graph),set=new Set(nodes),std=new Set(P.standard_roots);
ck("target","one.exact",P.targets.length===1&&T.module===mod&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
ck("target","source.full.imported",eq(T.source,A.source.pin)&&eq(T.audit,A.full.pin)&&eq(T.imported_audit,A.imported.pin));
ck("graph","146.nodes",nodes.length===146&&P.node_count===146&&eq(nodes.slice().sort(),Object.keys(rows).sort()));
let edges=0;const pos=new Map(P.topological_order.map((x,i)=>[x,i]));
ck("graph","topological.coverage",P.topological_order.length===146&&new Set(P.topological_order).size===146&&eq([...P.topological_order].sort(),[...nodes].sort()));
for(const m of nodes){
 ck("graph",m+".row",eq(P.graph[m],rows[m].imports));
 ck("graph",m+".closure",P.graph[m].every(x=>set.has(x)||std.has(x)));
 ck("graph",m+".order",P.graph[m].every(x=>!set.has(x)||pos.get(x)<pos.get(m)));
 edges+=P.graph[m].filter(x=>set.has(x)).length;
}
ck("graph","224.edges",edges===224&&P.project_import_edges===224);
const seen=new Set(),stack=[mod];while(stack.length){const m=stack.pop();if(seen.has(m))continue;seen.add(m);for(const d of P.graph[m]||[])if(set.has(d))stack.push(d);}
ck("graph","minimal146",seen.size===146&&P.reachable_node_count===146&&eq(P.minimal_target_closures[mod],P.topological_order));
ck("graph","source.header",eq(imports(S),T.imports));
ck("graph","old.header",eq(imports(O),P.pending_providers[parent].imports));
ck("graph","p1.header",eq(imports(A.p1_source.body),P.pending_providers[p1mod].imports));
ck("contract","selected.bindings",eq(C.source,A.source.pin)&&eq(C.full,A.full.pin)&&eq(C.imported,A.imported.pin)&&eq(C.plan,A.plan.pin));
ck("contract","queries5.0.5.5",eq(C.expected_query_counts,[5,0,5,5]));
ck("contract","four.gates",eq(C.stage_order,["compile","official_same_object_replay","imported_axiom_audit","full_literal_audit"]));
ck("contract","unentered",C.native_enabled===false&&C.target_object===null&&C.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
const groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
return {schema:"p196-same-w26-independent-delta-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_DELTA_CHECKS",passed:checks.length-failures.length,failed:failures.length,total:checks.length,groups,failures,selected:{source:A.source.pin,full:A.full.pin,imported:A.imported.pin,plan:A.plan.pin},scope:"Actual pure JavaScript text, type-exposure, inverse, literal-history and metadata checks; no Lean parser/kernel, old mathematical proof replay, new enumeration, object acquisition, native or ref action.",checks};
