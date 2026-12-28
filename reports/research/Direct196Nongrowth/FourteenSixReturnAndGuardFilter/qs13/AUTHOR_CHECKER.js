
const {H,U,tree,flatten,canon,terms,bareDecl,plus,scale,clean}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,bareDecl,plus,scale,clean};")();
const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.donor,m=JSON.parse(input.raws.metadata),mod=m.module,name=m.endpoint;
eq(H.textPin(s).git_blob,"8059b9f2bfc8a3765fe28a076dfd41ab585a6e48","selected source");
eq(H.textPin(a).git_blob,"db72a71e3cac8daaf894be8c8d39c22cae2399c2","selected audit");
eq(H.textPin(p).git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","exact donor");
for(const n of["back_bit","nongrowing_balance","growing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal helper "+n);
const sig=U.signature(s,name),audit=U.signature(a,"audit_"+name),body=bareDecl(s,name);
const names=["q","s","N","i","hq","hs","hRoom","hGrow","hPrevMap","hMap","hQBefore","hSBefore","hChoices"];
eq(sig.names,names,"complete full13");eq(sig.source_type,audit.source_type,"full imported type");eq(sig.source_type,m.complete_type,"metadata type");
const mark="  exact "+mod+"."+name+" ",at=a.indexOf(mark);ok(at>=0,"imported call");eq(terms(a.slice(at+mark.length,a.indexOf("\n\n#print",at))),names,"all13 audit operands");
const binders="(q s : Nat → Nat) (N i : Nat) (hq : Admissible N q) (hs : Admissible (N+1) s) (hRoom : 1<i ∧ i<N) (hGrow : carry q N=1) (hPrevMap : nextColumns q N (i-1)=s (i-1)) (hMap : nextColumns q N i=s i) (hQBefore : q (i-2)=14) (hSBefore : s (i-2)=6) (hChoices : (q (i-1)=9 ∧ (q i=1 ∨ q i=2)) ∨ (q (i-1)=17 ∧ q i=18) ∨ (q (i-1)=18 ∧ q i=9))";
eq(sig.binderText.replace(/\s/g,""),binders.replace(/\s/g,""),"complete caller contract");
const ors=t=>t.op==="or"?[...ors(t.l),...ors(t.r)]:[t.raw],top=flatten(tree(sig.returnType));
const commons=["carry q (i-1)=1","carry q i=1","backCarry q N (i-2)=1","carry s (i-1)=0","backCarry s (N+1) (i-2)=0"];
eq(top.length,6,"five common and cases");commons.forEach((v,j)=>eq(canon(top[j]),canon(v),"common "+j));
const rows=ors(tree(top[5]));eq(rows.length,3,"three outer rows");
const expected=[
["q (i-1)=9","q i=1 ∨ q i=2","carry q (i+1)=0","backCarry q N (i-1)=0","backCarry q N i=0","s (i-1)=4","s i=q i+10","carry s i=0","carry s (i+1)=1","backCarry s (N+1) (i-1)=0","backCarry s (N+1) i=1"],
["q (i-1)=17","q i=18","carry q (i+1)=1","backCarry q N (i-1)=1","backCarry q N i=1","s (i-1)=13","s i=17","carry s i=1","carry s (i+1)=1","backCarry s (N+1) (i-1)=1","backCarry s (N+1) i=1"],
["q (i-1)=18","q i=9","carry q (i+1)=1","backCarry q N (i-1)=1","backCarry q N i=backCarry q N (i+1)","s (i-1)=14","s i=8+backCarry q N i","carry s i=1","carry s (i+1)=backCarry q N i","backCarry s (N+1) (i-1)=1"]];
rows.forEach((r,j)=>{const f=flatten(tree(r));eq(f.length,11,"row field count "+j);expected[j].forEach((v,k)=>eq(canon(f[k]),canon(v),"row "+j+"."+k));});
const subrows=ors(tree(flatten(tree(rows[2]))[10]));
const subs=[
["backCarry q N i=0","backCarry q N (i+1)=0","s i=8","carry s (i+1)=0","backCarry s (N+1) i=0"],
["backCarry q N i=1","backCarry q N (i+1)=1","s i=9","carry s (i+1)=1","backCarry s (N+1) i=backCarry s (N+1) (i+1)"]];
eq(subrows.length,2,"two carry cases");subrows.forEach((r,j)=>{const f=flatten(tree(r));eq(f.length,5,"subrow field count "+j);subs[j].forEach((v,k)=>eq(canon(f[k]),canon(v),"subrow "+j+"."+k));});
const calls=[
["hQBeforeC","column_constraints",["q","N","(i-2)","hq","(by omega)"]],
["hQPrevC","column_constraints",["q","N","(i-1)","hq","(by omega)"]],
["hQNowC","column_constraints",["q","N","i","hq","hRoom.2"]],
["hSBeforeC","column_constraints",["s","(N+1)","(i-2)","hs","(by omega)"]],
["hSPrevC","column_constraints",["s","(N+1)","(i-1)","hs","(by omega)"]],
["hSNowC","column_constraints",["s","(N+1)","i","hs","(by omega)"]],
["hBalancePrev","growing_balance",["q","N","(i-1)","hq","(by omega)","(by omega)","hGrow"]],
["hBalanceNow","growing_balance",["q","N","i","hq","(by omega)","hRoom.2","hGrow"]]];
let nArgs=0;
for(const[out,fn,want]of calls){const mk="  have "+out+" := "+fn+" ",j=body.indexOf(mk);ok(j>=0,"call "+out);const got=terms(body.slice(j+mk.length,body.indexOf("\n",j)));eq(got.length,U.signature(s,fn).names.length,"arity "+out);got.forEach((v,k)=>eq(canon(v),canon(want[k]),"argument "+out+"."+k));nArgs+=got.length;}eq(nArgs,44,"all44 helper operands");
for(const step of[
"have hTwoNext : (i-2)+1=i-1 := by omega","have hOneNext : (i-1)+1=i := by omega","have hOnePrev : (i-1)-1=i-2 := by omega",
"rw [hTwoNext] at hQBeforeC hSBeforeC","rw [hOneNext] at hQPrevC hSPrevC",
"rw [hPrevMap,hOneNext,hOnePrev,hQBefore,hQLPrev,hQLNow,hQBBefore] at hBalancePrev","rw [hMap,hQLNow] at hBalanceNow",
"refine ⟨hQLPrev,hQLNow,hQBBefore,hSLPrev,hSBBefore,?_⟩","rcases hChoices with hSmall | hLarge | hNine","by_cases hZero : backCarry q N i=0",
"exact Or.inl ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,","exact Or.inr (Or.inl ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,",
"refine Or.inr (Or.inr ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,",
"exact Or.inl ⟨hZero,by omega,by omega,by omega,by omega⟩","exact Or.inr ⟨hOne,by omega,by omega,by omega,by omega⟩"])ok(body.includes(step),"proof step "+step);
const goals=[...body.matchAll(/have (\w+) : ([^\n]+) := by(?:\s+omega|\n)/g)].map(x=>({name:x[1],type:x[2]}));eq(goals.length,35,"all35 local goals");
eq(canon(U.signature(s,"growing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i"),"growing formula");
eq(flatten(tree(U.signature(s,"column_constraints").returnType)).length,9,"nine integer constraints");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"axiom query "+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"one public");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation-only");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"audit import");
const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(p,q)=>plus(p,scale(q,-1)),certificates=[];
function range(p,rs){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;if(!rs[k])throw Error("unbound "+k);lo+=v*(v<0?rs[k][1]:rs[k][0]);hi+=v*(v<0?rs[k][0]:rs[k][1]);}return[lo,hi];}
function quotient(label,num,result,rs){const rem=sub(num,scale(result,10)),r=range(rem,rs),qr=range(result,rs);ok(qr[0]>=0&&r[0]>=0&&r[1]<=9,"integer quotient "+label);certificates.push({label,kind:"integer_quotient",numerator:num,result,remainder:rem,ranges:rs,remainder_interval:r});return result;}
function identity(label,l,r){eq(l,r,"identity "+label);certificates.push({label,kind:"affine_identity",left:l,right:r});return l;}
quotient("Q14 lowerPrev1",add(C(14),V("x")),C(1),{x:[0,1]});quotient("Q14 reflectedBefore1",add(C(14),V("x")),C(1),{x:[0,1]});
quotient("S6 lowerPrev0",add(C(6),V("x")),C(0),{x:[0,1]});quotient("S6 reflectedBefore0",add(C(6),V("x")),C(0),{x:[0,1]});
quotient("Qprevious9..18 lowerNow1",add(V("x"),C(1)),C(1),{x:[9,18]});
const prev=(q,b)=>sub(add(q,C(14),C(1),b),C(20)),now=(q,p,b,l,pb)=>sub(add(q,p,C(1),b),scale(add(l,pb),10));
const r1={Q:[1,2],qb:[0,1],sb:[0,1]},Q=V("Q");
const l1=quotient("small Q lowerNext0",add(Q,C(1)),C(0),r1),b1=quotient("small Q reflectedNow0",add(Q,V("qb")),C(0),r1),pb1=quotient("previous9 reflected0",add(C(9),b1),C(0),r1);
const sp1=identity("first Sprev4",prev(C(9),pb1),C(4)),sn1=identity("first S=Q+10",now(Q,C(9),b1,l1,pb1),add(Q,C(10)));
const sl1=quotient("first S lowerNow0",sp1,C(0),r1);quotient("first S lowerNext1",add(sn1,sl1),C(1),r1);
const sb1=quotient("first S reflectedNow1",add(sn1,V("sb")),C(1),r1);quotient("first S reflectedPrev0",add(sp1,sb1),C(0),r1);
const r2={qb:[0,1],sb:[0,1]},l2=quotient("Q18 lowerNext1",C(19),C(1),r2),b2=quotient("Q18 reflectedNow1",add(C(18),V("qb")),C(1),r2),pb2=quotient("previous17 reflected1",add(C(17),b2),C(1),r2);
const sp2=identity("second Sprev13",prev(C(17),pb2),C(13)),sn2=identity("second S17",now(C(18),C(17),b2,l2,pb2),C(17));
const sl2=quotient("second S lowerNow1",sp2,C(1),r2);quotient("second S lowerNext1",add(sn2,sl2),C(1),r2);
const sb2=quotient("second S reflectedNow1",add(sn2,V("sb")),C(1),r2);quotient("second S reflectedPrev1",add(sp2,sb2),C(1),r2);
const r3={t:[0,1],sb:[0,1]},l3=quotient("Q9 lowerNext1",C(10),C(1),r3),b3=quotient("Q9 reflected=t",add(C(9),V("t")),V("t"),r3),pb3=quotient("previous18 reflected1",add(C(18),b3),C(1),r3);
const sp3=identity("third Sprev14",prev(C(18),pb3),C(14)),sn3=identity("third S8+t",now(C(9),C(18),b3,l3,pb3),add(C(8),V("t")));
const sl3=quotient("third S lowerNow1",sp3,C(1),r3);quotient("third S lowerNext=t",add(sn3,sl3),V("t"),r3);
quotient("third S reflectedPrev1",add(sp3,V("sb")),C(1),r3);
quotient("t0 S8 reflectedNow0",add(C(8),V("sb")),C(0),r3);quotient("t1 S9 reflectedNow=next",add(C(9),V("sb")),V("sb"),r3);
identity("t0 S8",add(C(8),C(0)),C(8));identity("t1 S9",add(C(8),C(1)),C(9));
const findings=[
"Full13 has only the two existing Q-to-S maps, Q-before14/S-before6 and three correlated input branches; no S growth, later room or guard assumption.",
"Four helpers are literal4d074, reusing closed549/16 source evidence without old-program replay.",
"Six constraint calls and two growing calls have44 exact operands; the literal audit has13.",
"All three Nat index identities follow from1<i; every column lies below its declared width.",
"Q14 fixes preceding ordinary/reflected carries1; S6 fixes preceding ordinary/reflected carries0.",
"All Qprevious choices9/17/18 force current lower1.",
"Previous growing balance is Sprev+20=Qprev+15+QbackPrev.",
"Qprevious9/current1-or2 gives Sprevious4/current11-or12 with exact ordinary/reflected ports.",
"Qprevious17/current18 gives Sprevious13/current17 with exact ordinary/reflected ports.",
"Qprevious18/current9 retains t=QbackNow=QbackNext, giving Sprevious14/current8+t and next lower t.",
"The t0 branch fixes SbackNow0; the t1 branch retains SbackNow=SbackNext with no forced value.",
"All certificates are unbounded integer affine equalities or remainder bounds. No orbit enumeration, original196 realization or native compilation is claimed."
];
return{schema:"p196-fourteen-six-growing-return-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:13,helper_calls:8,helper_arguments:44,audit_arguments:13,source_goals:goals,scalar_certificates:certificates,scalar_certificate_count:certificates.length,source_corrections:0,audit_corrections:0,native:0,old_program_replays:0};
