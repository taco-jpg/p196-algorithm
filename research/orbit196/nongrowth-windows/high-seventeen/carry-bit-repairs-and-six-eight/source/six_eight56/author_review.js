function reviewSixEight(input){
const{H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
for(const[role,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(role+" whole identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
const s=input.files.source.raw,a=input.files.audit.raw,old=input.files.old_next_ports.raw;
const point=U.signature(s,"six_seven_eight_profiles"),main=U.signature(s,"six_seven_eight_older_profiles"),oldPoint=U.signature(old,"low_one_three_high_small_profiles");
ck("single exact existing dependency",s.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.OneFiveTwoNextPorts");
ck("public arities24/32",point.names.length===24&&main.names.length===32);
ck("point original23 unchanged binders",point.groups.slice(0,-1).join("\n")===oldPoint.groups.join("\n"));
ck("point adds only requested F6/7/8 branch",T.compact(point.groups.at(-1))===T.compact("(hF : f i=6 ∨ f i=7 ∨ f i=8)"));
for(const x of[point,main]){const name=x===point?"six_seven_eight_profiles":"six_seven_eight_older_profiles";ck(name+" full audit application",a.includes(input.module+"."+name+" "+x.names.join(" ")));ck(name+" no public arithmetic tactics",!U.decl(s,name).includes("omega"));ck(name+" axiom report",s.includes("#print axioms "+name));}
for(const n of["back_bit","nongrowing_balance","column_constraints"])ck("literal old private "+n,U.decl(s,n)===U.decl(old,n));
ck("literal old growing balance",U.decl(s,"growing_balance")===U.decl(input.files.old_growing.raw,"growing_balance"));
ck("literal Support growth identity",U.decl(s,"growth_identity")===U.decl(input.files.support_identity.raw,"growth_identity"));
for(const[n,arity]of[["narrow_six_seven_eight_profiles",23],["narrow_older_eighteen",12],["narrow_eighteen_output_lower",4],["narrow_next_two_zero_back",10]]){const q=U.signature(s,n);ck(n+" exact arity",q.names.length===arity);ck(n+" only scalar Nat arguments",!q.binderText.includes("→")&&!q.binderText.includes("carry"));ck(n+" all proposition names warning-safe",q.groups.filter(g=>!g.endsWith(": Nat)")).every(g=>g.trim().startsWith("(_h")));}
const rows=T.split(T.strip(T.at(U.signature(s,"narrow_six_seven_eight_profiles").returnType,[2,2,2,2])),"∨").map(T.strip);
const wanted=[
"f=6 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=0",
"f=7 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=1",
"f=8 ∧ j=17 ∧ c=14 ∧ b=9 ∧ bn=0 ∧ kb=0 ∧ jb=0 ∧ cb=1 ∧ bb=0",
"f=8 ∧ j=18 ∧ c=17 ∧ b=14 ∧ bn=1 ∧ kb=1 ∧ jb=1 ∧ cb=0 ∧ bb=0"];
ck("four correlated point rows",rows.length===4);
rows.forEach((r,i)=>ck("exact correlated row"+i,T.compact(r)===T.compact(wanted[i])));
const mainRows=T.split(T.strip(T.at(main.returnType,Array(10).fill(2))),"∨").map(T.strip);
ck("older frame leaves three rows",mainRows.length===3);
ck("excluded older eight row absent",!main.returnType.includes("j i=17"));
ck("strict room retained",main.binderText.includes("(hRoom : i+1<N)"));
ck("previous nine lowzero backone retained",["(hMPrev : m (i-1)=9)","(hMLPrev : carry m (i-1)=0)","(hMBPrev : backCarry m N (i-1)=1)"].every(x=>main.binderText.includes(x)));
const scalarTypes={hMS:U.signature(s,"narrow_older_eighteen").returnType,hBase:point.returnType,hBad:U.replaceNames(wanted[2],input.main_substitutions)};
for(const[label,type]of Object.entries(scalarTypes)){const paths=[...new Set([...U.decl(s,"six_seven_eight_older_profiles").matchAll(new RegExp("\\b"+label+"((?:\\.[12])+)", "g"))].map(m=>m[1]))];for(const p of paths){const selected=T.at(type,p.split(".").filter(Boolean).map(Number));ck(label+p+" valid exact conjunction projection",typeof selected==="string"&&selected.length>0);}}
const col=U.signature(s,"column_constraints").returnType;
for(const[p,w]of [[[2,2,1],"carry q (i+1)≤1"],[[2,2,2,1],"backCarry q L i≤1"],[[2,2,2,2,1],"backCarry q L (i+1)≤1"],[[2,2,2,2,2,1],"10*carry q (i+1)≤q i+carry q i"],[[2,2,2,2,2,2,2,1],"10*backCarry q L i≤q i+backCarry q L (i+1)"],[[2,2,2,2,2,2,2,2],"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])ck("exact column projection "+p.join("."),T.compact(T.at(col,p))===T.compact(w));
ck("first four new older conclusions exact",["m i=18","carry m i=0","carry m (i+1)=1","backCarry m N i=1"].every((x,i)=>T.compact(T.at(main.returnType,[...Array(i).fill(2),1]))===T.compact(x)));
ck("nextK lower exact",T.compact(T.at(main.returnType,[2,2,2,2,1]))===T.compact("8≤k (i+1)"));
ck("nextK reflected one exact",T.compact(T.at(main.returnType,[...Array(9).fill(2),1]))===T.compact("backCarry k (N+1) (i+1)=1"));
ck("existing full23 invoked without new premise",s.includes("OneFiveTwoNextPorts.low_one_three_high_small_profiles "+oldPoint.names.join(" ")));
ck("new linear proof complete",input.linear.implications===13&&input.linear.checks===517);
ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
return{schema:"p196-root370-six-eight-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,details:checks,source:input.files.source.pin,audit:input.files.audit.pin,arities:[24,32],new_Nat_arities:[23,12,4,10],linear:input.linear,old_next_ports_review_reused:[1395,18],new_actual196_caller_claim:false,old_private_helpers_reused:5,native:0,P196:"UNDECIDED"};
}