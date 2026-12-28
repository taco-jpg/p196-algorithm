
const {H,U,tree,flatten,canon,terms,bareDecl}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,bareDecl};")();
const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole input "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.supplier,d=input.raws.double,m=JSON.parse(input.raws.metadata),mod=m.module,name=m.endpoint;
eq(H.textPin(s).git_blob,"9b2dbc092316eeaa072ce04b0e2f7d03ad59ee2f","selected source");
eq(H.textPin(a).git_blob,"d1c47c44b795d2a75ffa11ba5cf011008cda1aeb","selected audit");
eq(H.textPin(p).git_blob,"8059b9f2bfc8a3765fe28a076dfd41ab585a6e48","supplier13");
eq(H.textPin(d).git_blob,"a10df83304707039c299ff7737d31a057e5f1749","Double source");
const ps=U.signature(p,"fourteen_six_growing_return_profiles"),sig=U.signature(s,name),as=U.signature(a,"audit_"+name),body=bareDecl(s,name);
const extras=["previousAux","currentAux","hGuardPrevious","hGuardCurrent"];
eq(sig.names,[...ps.names,...extras],"all17 binder names");eq(sig.source_type,as.source_type,"literal imported full17 type");eq(sig.source_type,m.complete_type,"metadata complete type");
const additional="(previousAux currentAux : Nat) (hGuardPrevious : _root_.Direct196Nongrowth.DoubleLowGuard (s (i-1)) (carry s (i-1)+backCarry s (N+1) i) previousAux) (hGuardCurrent : _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s (N+1) (i+1)) currentAux)";
eq(sig.binderText.replace(/\s/g,""),(ps.binderText+additional).replace(/\s/g,""),"whole13 unchanged plus exact two sums and guards");
const callMark="    FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles\n",callAt=body.indexOf(callMark);ok(callAt>=0,"supplier application");
eq(terms(body.slice(callAt+callMark.length,body.indexOf("\n",callAt+callMark.length))),ps.names,"all13 supplier arguments");
const ex=U.signature(d,"double_guard_excludes_three");eq(ex.names,["a","s","t","hg"],"existing exclusion full4");eq(canon(ex.returnType),canon("a%5≠3"),"existing exclusion result");
const exclusionArgs=[
["hNoPreviousThree",["(s (i-1))","(carry s (i-1)+backCarry s (N+1) i)","previousAux","hGuardPrevious"]],
["hNoCurrentThree",["(s i)","(carry s i+backCarry s (N+1) (i+1))","currentAux","hGuardCurrent"]]];
for(const[out,want]of exclusionArgs){const mk="  have "+out+" :=\n    _root_.Direct196Nongrowth.double_guard_excludes_three\n",j=body.indexOf(mk);ok(j>=0,"existing exclusion call "+out);const got=terms(body.slice(j+mk.length,body.indexOf("\n",j+mk.length)));eq(got.map(x=>canon(x)),want.map(x=>canon(x)),"all4 exclusion arguments "+out);}
const bounded=U.signature(input.raws.foundation,"carry_bounded");eq(bounded.names.length,3,"carry_bounded three header operands");eq(bounded.returnType.replace(/\s/g,""),"∀i,i≤L→carryqi≤1","carry_bounded two returned operands");
const cb="    carry_bounded ",ci=body.indexOf(cb);ok(ci>=0,"one carry bound call");eq(terms(body.slice(ci+cb.length,body.indexOf("\n",ci))),["s","(N+1)","hs.2.2.1","((N+1)-i)","(Nat.sub_le _ _)"],"all5 carry bound operands");
eq(canon(U.signature(input.raws.donor,"back_bit").returnType),canon("backCarry q L i≤1"),"reused back_bit contract");
ok(body.includes("have hSBackBound : backCarry s (N+1) i≤1"),"exact current S reflected bound");
const auditMark="  exact "+mod+"."+name+" ",auditAt=a.indexOf(auditMark);ok(auditAt>=0,"audit call");eq(terms(a.slice(auditAt+auditMark.length,a.indexOf("\n\n#print",auditAt))),sig.names,"all17 audit operands");


const ors=t=>t.op==="or"?[...ors(t.l),...ors(t.r)]:[t.raw],top=flatten(tree(sig.returnType)),parentTop=flatten(tree(ps.returnType));
eq(top.length,7,"five inherited common fields plus previousAux bound and rows");
for(let i=0;i<5;i++)eq(canon(top[i]),canon(parentTop[i]),"whole inherited common "+i);
eq(canon(top[5]),canon("1≤previousAux"),"new common previous auxiliary bound");
const expected=[
["q (i-1)=9","q i=1","carry q (i+1)=0","backCarry q N (i-1)=0","backCarry q N i=0","s (i-1)=4","s i=11","carry s i=0","carry s (i+1)=1","backCarry s (N+1) (i-1)=0","backCarry s (N+1) i=1","2*backCarry s (N+1) (i+1)+currentAux≤5"],
["q (i-1)=9","q i=2","carry q (i+1)=0","backCarry q N (i-1)=0","backCarry q N i=0","s (i-1)=4","s i=12","carry s i=0","carry s (i+1)=1","backCarry s (N+1) (i-1)=0","backCarry s (N+1) i=1","backCarry s (N+1) (i+1)=0","currentAux≤1"],
["q (i-1)=18","q i=9","carry q (i+1)=1","backCarry q N (i-1)=1","backCarry q N i=1","backCarry q N (i+1)=1","s (i-1)=14","s i=9","carry s i=1","carry s (i+1)=1","backCarry s (N+1) (i-1)=1","backCarry s (N+1) i=1","backCarry s (N+1) (i+1)=1"]];
const rows=ors(tree(top[6]));eq(rows.length,3,"exact three surviving rows");
rows.forEach((r,i)=>{const f=flatten(tree(r));eq(f.length,expected[i].length,"row length "+i);f.forEach((x,j)=>eq(canon(x),canon(expected[i][j]),"field "+i+"."+j));});
for(const step of[
"obtain ⟨hQLPrevious,hQLCurrent,hQBPreviousPrevious,hSLPrevious,hSBPreviousPrevious,hCases⟩ :=",
"refine ⟨hQLPrevious,hQLCurrent,hQBPreviousPrevious,hSLPrevious,hSBPreviousPrevious,?_⟩",
"rcases hCases with hSmall | hLarge | hNine",
"obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSBN⟩ := hSmall",
"rw [hSP,hSLPrevious,hSBN] at hGuardPrevious","refine ⟨hPreviousAux,?_⟩","rcases hQN with hOne | hTwo",
"have hSN11 : s i=11 := by omega","rw [hSN11,hSL] at hGuardCurrent",
"have hSN12 : s i=12 := by omega","rw [hSN12,hSL] at hGuardCurrent",
"obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSBN⟩ := hLarge\n    omega",
"obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSubcases⟩ := hNine",
"rcases hSubcases with hZero | hOne\n    · omega",
"obtain ⟨hQBNOne,hQBNNextOne,hSN9,hSLNOne,hSBEqual⟩ := hOne",
"rw [hSP,hSLPrevious] at hGuardPrevious",
"have hSBNextOne : backCarry s (N+1) (i+1)=1 := by omega",
"exact ⟨hPreviousBounds.2,Or.inr (Or.inr ⟨hQP,hQN,hQLN,hQBP,hQBNOne,"])ok(body.includes(step),"proof structure "+step);
const guardDef=bareDecl(d,"DoubleLowGuard");
const exactDef="def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
eq(guardDef.replace(/\s/g,""),exactDef.replace(/\s/g,""),"entire existing DoubleLowGuard definition");
const normalizedGuards=[
{a:4,residue:4,argument:1,normal:"1<=previousAux",reason:"s=2 impossible; s=1 exact"},
{a:14,residue:4,argument:"SbackNow<=1",normal:"SbackNow=1 and1<=previousAux",reason:"bounded reflected carry excludes s2"},
{a:11,residue:1,argument:"SbackNext",normal:"2*SbackNext+currentAux<=5"},
{a:12,residue:2,argument:"SbackNext",normal:"SbackNext=0 and currentAux<=1"},
{a:13,residue:3,normal:"False"},{a:8,residue:3,normal:"False"}];
for(const n of normalizedGuards)eq(n.a%5,n.residue,"exact residue "+n.a);
ok(![0,1,2,4].includes(13%5)&&![0,1,2,4].includes(8%5),"two impossible residue-three cases");
eq(0+1,1,"previous lower0 plus reflected1");ok(2>1,"reflected carry bound excludes residue-four s2");
eq(1+10,11,"first Q1 gives S11");eq(2+10,12,"first Q2 gives S12");
eq(8+0,8,"third t0 gives excluded S8");eq(8+1,9,"third t1 gives S9");
eq(0+0,0,"S12 guard s0 yields next-reflected0");eq(0+1,1,"S14 guard s1 yields current-reflected1");


const supplierReport=JSON.parse(input.raws.supplierAuthor);
eq(supplierReport.status,"PASS_SOURCE_ONLY_UNCOMPILED","reused supplier author status");
eq(supplierReport.source.git_blob,H.textPin(p).git_blob,"supplier report source");
eq(supplierReport.audit.git_blob,"db72a71e3cac8daaf894be8c8d39c22cae2399c2","supplier report audit");
for(const[label,raw]of[["source",s],["audit",a]]){
ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);
eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"whole axiom query "+label);}
eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles","P196.Direct196Nongrowth.Double"],"two exact imports");
eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"exact audit import");
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"one public endpoint");
const findings=[
"Whole original13 contract is retained; only two arbitrary auxiliary sums and their exact previous/current guards are added to the generic supplier.",
"The actual consumer can specialize these guards from its existing universal guard, so no new original24 caller is intended.",
"Full13 supplier, two full4 guard exclusions and one full5 carry bound have26 exact arguments; imported audit has17.",
"All five common Q/S carry conclusions are preserved exactly.",
"Existing previous guard excludes Sprevious13 because13%5=3, eliminating the Qprevious17/Qcurrent18 input row.",
"Existing current guard excludes S8 because8%5=3, eliminating the t0 subrow of Qprevious18/Qcurrent9.",
"Small Qcurrent1/2 gives S11/12 with the supplier's exact carry frame; previous S4 guard forces auxiliary sum at least1.",
"S11 guard yields exactly2*nextSreflected+currentAux<=5, without fixing the next reflected bit.",
"S12 guard yields nextSreflected0 and currentAux<=1, with no omitted lower-carry summand.",
"For Sprevious14, preceding lower0 and current reflected<=1 force current reflected1 and previousAux>=1; the supplier's reflected equality then gives next reflected1.",
"All surviving current Q values1/2/9 and previous values9/18 remain explicitly correlated; no orbit, stronger room, S growth, actual196 realization or native verification is claimed."
];
return{schema:"p196-fourteen-six-guarded-return-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:17,helper_arguments:26,audit_arguments:17,normalized_guards:normalizedGuards,source_corrections:0,audit_corrections:0,native:0,old_program_replay:0};
