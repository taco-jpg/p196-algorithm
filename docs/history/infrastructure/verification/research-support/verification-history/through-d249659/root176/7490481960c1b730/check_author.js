"use strict";
const checks=[];
function check(name,ok,details=null){checks.push({name,passed:!!ok,details});}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.selected,src=S["BTwelveSecondThirteenNineSelectedReturn.lean"];
const P=JSON.parse(S["DEPENDENCY_PLAN.json"]),A=JSON.parse(I.parents.a0_plan),E=JSON.parse(I.parents.alltime_plan);
const C=JSON.parse(S["CONTRACTS.json"]),D=JSON.parse(S["DEFINITION_INVERSE.json"]);
function declaration(text,name){
 const re=new RegExp("^(?:(?:private|protected|noncomputable|unsafe|partial) )?(?:def|theorem|lemma|abbrev) "+name+"(?=[ \\n])","m");
 const m=re.exec(text);if(!m)throw Error("declaration missing "+name);
 const rest=text.slice(m.index);const boundary=/\n(?=(?:(?:private|protected|noncomputable|unsafe|partial) )?(?:def|theorem|lemma|abbrev) |end |#print )/.exec(rest);
 return rest.slice(0,boundary?boundary.index:rest.length).trimEnd();
}
function defParts(text,name){const d=declaration(text,name),k=d.indexOf(" :=\n");if(k<0)throw Error("definition separator "+name);return{header:d.slice(0,k),body:d.slice(k+4),whole:d};}
function conjuncts(text){
 const stack=[],out=[];let start=0;const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let i=0;i<text.length;i++){const c=text[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("unbalanced");}else if(c==="∧"&&stack.length===0){out.push(text.slice(start,i).trim());start=i+1;}}
 if(stack.length)throw Error("unclosed");out.push(text.slice(start).trim());return out;
}
check("source-only label",src.includes("SOURCE_ONLY_UNCOMPILED"));
check("direct imports exact",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Lean","P196.Direct196Overflow.BThirteenFiveNineFifteenAZeroReturn","P196.Direct196Overflow.BThreeThreeThreeExclusion"]));
check("no new kernel arithmetic or placeholder",!/(decide \+kernel|native_decide|^\s*(?:sorry|admit|axiom)\b)/m.test(src));
check("no added late clock in declarations",!src.match(/^.*(?:100≤t-2|105≤t).*$/m));
check("frozen late source exact",H.pin(I.parents.late_source).git_blob==="bef9e986b1492d774274e3febf196b1e97e9e4a7");
check("original W source exact",H.pin(I.parents.w_source).git_blob==="965684e957d3cd1529390644f1225b09afaf0992");
check("selected a0 core exact",H.pin(I.parents.a0_core).git_blob==="3c9a58a9b06971dcd8228fa4a5c798704f44dbde");
check("selected a0 thin exact",H.pin(I.parents.a0_source).git_blob==="7ba96a479c1d4178632f7a5fba9222a56cdbe78e");
check("all-time supplier exact",H.pin(I.parents.alltime_source).git_blob==="8aeae4b0da2aeac9bf538213c6fac08c6d25c6ff");
const ph=JSON.parse(I.prior_peers.early_report),pa=JSON.parse(I.prior_peers.a0_map);
check("early distinct peer reused source-only",ph.status==="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED");
check("a0 resolved distinct peer reused",pa.status==="SOURCE_API_REVIEW_PASS_AFTER_RESOLVED_READINESS_FINDINGS"&&pa.actual_checks.failed===0);
const headers=[...src.matchAll(/^theorem (\S+)[\s\S]*?(?= := by)/gm)];
const fullHeaders=[...S["FULL_AUDIT.lean"].matchAll(/^example[\s\S]*?(?= := by)/gm)];
check("four public theorem declarations",headers.length===4);
check("four full literal theorem examples",fullHeaders.length===4);
headers.forEach((m,i)=>{
 const c=C.theorems[i];
 check("theorem"+i+": exact contract header",c.literal_header===m[0]);
 check("theorem"+i+": exact full audit",fullHeaders[i]?.[0]===m[0].replace(/^theorem \S+/,"example"));
 check("theorem"+i+": exact audit application",S["FULL_AUDIT.lean"].includes("exact _root_."+c.name+" "+c.ordered_application));
});
check("three expanded predicates",C.definitions.length===3);
for(const c of C.definitions){
 const name=c.name.split(".").at(-1),d=defParts(src,name);
 check(name+": literal contract header",c.literal_header===d.header);
 check(name+": literal contract body",c.literal_body===d.body);
 check(name+": expanded full audit",S["FULL_AUDIT.lean"].includes("    ("+d.body+"\n    ) := rfl"));
 check(name+": no absorbed helper",!/(private theorem|^theorem |^def )/m.test(d.body));
}
check("full audit identical namespace",S["FULL_AUDIT.lean"].includes("namespace Direct196Overflow.BTwelveSecondThirteenNineSelectedReturn"));
const endpoints=[...C.theorems,...C.definitions].map(x=>x.name);
for(const file of ["BTwelveSecondThirteenNineSelectedReturn.lean","FULL_AUDIT.lean","IMPORTED_AUDIT.lean"]){
 const prints=[...S[file].matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check(file+": exactly seven complete queries",same(prints,endpoints));
}
for(let i=0;i<D.transformations.length;i++){
 const tr=D.transformations[i];let forward=tr.before;const steps=[];
 for(const op of tr.operations){
  const count=forward.split(op.from).length-1;check("inverse"+i+": exact edit count "+op.from,count===op.count);
  const index=forward.indexOf(op.from);steps.push({index,from:op.from,to:op.to});
  forward=forward.slice(0,index)+op.to+forward.slice(index+op.from.length);
 }
 if(tr.append)forward+=tr.append;
 check("inverse"+i+": exact forward",forward===tr.after);
 let backward=forward;if(tr.append){check("inverse"+i+": exact suffix",backward.endsWith(tr.append));backward=backward.slice(0,-tr.append.length);}
 for(const step of steps.reverse()){check("inverse"+i+": reverse selected slice",backward.slice(step.index,step.index+step.to.length)===step.to);backward=backward.slice(0,step.index)+step.from+backward.slice(step.index+step.to.length);}
 check("inverse"+i+": exact original reconstruction",backward===tr.before);
 check("inverse"+i+": selected whole declaration",declaration(src,tr.selected)===tr.after);
 const oldName=tr.before.match(/^def (\S+)/)[1],oldSource=i===0?I.parents.late_wrapper:I.parents.a0_source;
 check("inverse"+i+": exact frozen parent declaration",declaration(oldSource,oldName)===tr.before);
}
const oldW=defParts(I.parents.w_source,"TwelveSecondThirteenNineEarlierAt").body;
const marker="  ∃ (y : Nat → Nat) (K b : Nat) (z : Nat → Nat) (R : Nat),\n";
const old37=oldW.slice(oldW.indexOf(marker)+marker.length);
const fields37=conjuncts(old37);
check("exact original37 fields",fields37.length===37);
for(const name of ["TwelveSecondThirteenNineSelectedEarlierAt","TwelveSecondThirteenNineCombinedEarlierAt"]){
 const body=defParts(src,name).body;
 check(name+": whole original37 body literal",body.includes(old37));
 for(let i=0;i<fields37.length;i++)check(name+": retained field"+i,body.includes(fields37[i]));
 check(name+": inner SAME tuple binders",body.includes(marker));
}
const oldOuter=defParts(I.parents.w_source,"ThirteenFiveNineFifteenTwoPredecessorsAt").body;
const start=oldOuter.indexOf("    (\n")+6,end=oldOuter.lastIndexOf("\n    ) ∧");
const old86=oldOuter.slice(start,end),fields86=conjuncts(old86);
const newOuter=defParts(src,"ThirteenFiveNineFifteenSelectedAt").body;
check("exact original86 fields",fields86.length===86);
check("whole original86 body literal",newOuter.includes(old86));
fields86.forEach((f,i)=>check("outer retained field"+i,newOuter.includes(f)));
check("a0=>u0 unchanged inside same outer tuple",newOuter.endsWith("(a=0 → u=0)"));
check("same W continuation parameters",newOuter.includes("TwelveSecondThirteenNineCombinedEarlierAt (t-3) W a u w"));
check("same a0 continuation retained",defParts(src,"TwelveSecondThirteenNineCombinedEarlierAt").body.includes("_root_.Direct196Overflow.BThreeZeroEighteenSixTenReturn.ThreeZeroEighteenSixTenEarlierAt\n        (t-2) R z)"));
check("both neutral-nine branches retained",old37.includes("9+5*b")&&old37.includes("(a=0 → b=1)")&&old37.includes("∃ p j c f h : Nat"));
const originalWEntry=declaration(I.parents.w_source,"previous_twelve_second_thirteen_nine").split(" := by")[0];
const expectedW=originalWEntry.replace("theorem previous_twelve_second_thirteen_nine","theorem previous_twelve_second_thirteen_nine_selected").replace(/TwelveSecondThirteenNineEarlierAt/g,"TwelveSecondThirteenNineSelectedEarlierAt");
check("actual W entry original hypotheses literal",headers[1][0]===expectedW);
const originalOuterEntry=declaration(I.parents.w_source,"previous_thirteen_five_nine_fifteen_two_predecessors").split(" := by")[0];
const expectedOuter=originalOuterEntry.replace("theorem previous_thirteen_five_nine_fifteen_two_predecessors","theorem previous_thirteen_five_nine_fifteen_selected").replace(/ThirteenFiveNineFifteenTwoPredecessorsAt/g,"ThirteenFiveNineFifteenSelectedAt");
check("actual135915 entry original hypotheses literal",headers[3][0]===expectedOuter);
check("single a0 public refiner call",src.split("_root_.Direct196Overflow.BThirteenFiveNineFifteenAZeroReturn.refine_thirteen_five_nine_fifteen_a_zero").length-1===1);
check("a0 public refiner receives original history",src.includes("t n u d history\n  obtain ⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,earlier,zeroCase⟩ := aZeroHistory"));
check("combined refiner receives exact SAME W",src.includes("refine_twelve_combined_same_rows (t-3) W a u w earlier"));
check("combined refiner preserves exact inner body/extension",src.includes("y,K,b,z,R,retained,extension,selected⟩"));
check("outer constructor preserves body and zero case",src.includes("y,K,z,R,w,W,a,k,oldBody,selected,zeroCase⟩"));
check("a1 rejected only by identical actual z",src.includes("(t-2) R a b z canZ nongrowing.2.2.1 aOne"));
check("all-time helper uses actual t/R/z",src.includes("t R z canZ firstThree"));
check("growing mode retains its original width/carry",src.split("exact ⟨growing.2.1,growing.2.2.1⟩").length-1===2);
check("no new actual ancestor selection",!src.includes("actual_nongrowing")&&!src.includes("actual_growing")&&!src.includes("canonical_unique"));
check("entire124 inventory literal",same(P.providers,A.providers));
for(const[m,row]of Object.entries(A.providers)){
 check("literal provider "+m,same(P.providers[m],row));
 check("literal graph "+m,same(P.graph[m],A.graph[m]));
}
for(const[m,row]of Object.entries(E.providers))check("exact shared26 subset "+m,same(P.providers[m],row));
const expectedPending={...A.pending_providers};for(const r of [...A.targets,...E.pending_providers,...E.targets])expectedPending[r.module]=r;
check("all six pending rows literal",same(P.pending_providers,expectedPending)&&Object.keys(P.pending_providers).length===6);
for(const[m,row]of Object.entries(P.pending_providers)){
 check("pending qualification "+m,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
 check("pending imports "+m,same(P.graph[m],row.imports));
}
const T=P.targets[0];check("single selected target",P.targets.length===1&&T.module===C.module);
for(const[key,path]of [["source","BTwelveSecondThirteenNineSelectedReturn.lean"],["audit","FULL_AUDIT.lean"],["imported_audit","IMPORTED_AUDIT.lean"]])check("target exact "+key,same(T[key],H.pin(S[path])));
check("target status/null object",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
const visited=new Set(),active=new Set(),order=[];
function walk(m){if(P.standard_roots.includes(m))return;if(active.has(m))throw Error("cycle");if(visited.has(m))return;if(!Array.isArray(P.graph[m]))throw Error("missing "+m);active.add(m);for(const d of P.graph[m])walk(d);active.delete(m);visited.add(m);order.push(m);}
walk(T.module);
check("minimal131 complete graph",visited.size===131&&Object.keys(P.graph).length===131&&same(order,P.topological_order));
check("selected complete closure",same(order,P.minimal_target_closures[T.module]));
check("exact201 project edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>!P.standard_roots.includes(x)).length,0)===201&&P.project_import_edges===201);
check("provider/pending/target counts",P.inherited_provider_count===124&&P.pending_provider_count===6&&P.target_count===1);
check("no old late-wrapper graph dependency",!Object.keys(P.graph).includes("P196.Direct196Overflow.BTwelveSecondThirteenNineLate"));
check("execution status unchanged",I.source_only_scope.native_actions===0&&I.source_only_scope.object_acquisitions===0&&I.source_only_scope.accepted_provider_replays===0&&!I.source_only_scope.kernel_executed);
const failed=checks.filter(x=>!x.passed);
return {schema:"p196-alltime333-same-w-author-check-result.v1",status:failed.length?"FAIL_SOURCE_CHECK":"PASS_SOURCE_CHECK_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,retained:{w_fields:fields37.length,outer_fields:fields86.length},public_contracts:{theorems:4,predicates:3,axiom_queries:7},qualification:"Source/audit/definition inverse/API-call and graph checks only. No arithmetic profile, old closure, provider proof or Lean/kernel/native action was rerun.",native_actions:0};
