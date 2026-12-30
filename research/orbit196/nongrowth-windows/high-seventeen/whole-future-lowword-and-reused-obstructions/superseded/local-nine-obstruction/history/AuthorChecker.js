
const {H,U,canon,terms,bareDecl,plus,scale,clean,tree,flatten}=new Function(input.raws.utilities+"return{H,U,canon,terms,bareDecl,plus,scale,clean,tree,flatten};")();
const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.donor,m=JSON.parse(input.raws.metadata),name=m.endpoint,mod=m.module;
eq(H.textPin(s).git_blob,"9cc97e2305ecd9126ac1cab909f64f3a305c5bf6","source");
eq(H.textPin(a).git_blob,"8130c8ca9a9fc3773a50d473abce29534dc99e7a","audit");
eq(H.textPin(p).git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","donor");
for(const n of["back_bit","nongrowing_balance","growing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal helper "+n);
const sig=U.signature(s,name),asig=U.signature(a,"audit_"+name),body=bareDecl(s,name);
const names=["r","q","s","N","i","hr","hq","hs","hRoom","hRNG","hQGrow","hRQ","hQS","hRLow","hRBack","hQPrev","hQLow","hQBackPrev","hQBack","hSBack"];
eq(sig.names,names,"full20");eq(sig.source_type,asig.source_type,"literal full audit");eq(sig.source_type,m.complete_type,"metadata type");eq(sig.returnType.trim(),"False","explicit contradiction");
const contract="(r q s : Nat → Nat) (N i : Nat) (hr : Admissible N r) (hq : Admissible N q) (hs : Admissible (N+1) s) (hRoom : 0<i ∧ i<N) (hRNG : carry r N=0) (hQGrow : carry q N=1) (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i) (hRLow : carry r i=0) (hRBack : backCarry r N i=1) (hQPrev : q (i-1)=9) (hQLow : carry q i=1) (hQBackPrev : backCarry q N (i-1)=1) (hQBack : backCarry q N i=1) (hSBack : backCarry s (N+1) i=1)";
eq(sig.binderText.replace(/\s/g,""),contract.replace(/\s/g,""),"complete original generic contract");
const mk="  exact "+mod+"."+name+" ",pos=a.indexOf(mk);ok(pos>=0,"audit call");eq(terms(a.slice(pos+mk.length,a.indexOf("\n\n#print",pos))),names,"all20 audit arguments");
const calls=[
["hRC","column_constraints",["r","N","i","hr","hRoom.2"]],
["hQC","column_constraints",["q","N","i","hq","hRoom.2"]],
["hSC","column_constraints",["s","(N+1)","i","hs","(by omega)"]],
["hRBalance","nongrowing_balance",["r","N","i","hr","hRoom.2","hRNG"]],
["hQBalance","growing_balance",["q","N","i","hq","hRoom.1","hRoom.2","hQGrow"]]];
let count=0;for(const[out,fn,want]of calls){const mark="  have "+out+" := "+fn+" ",j=body.indexOf(mark);ok(j>=0,"call "+out);const got=terms(body.slice(j+mark.length,body.indexOf("\n",j)));eq(got.length,U.signature(s,fn).names.length,"arity "+out);got.forEach((v,k)=>eq(canon(v),canon(want[k]),"operand "+out+"."+k));count+=got.length;}eq(count,28,"28 helper arguments");
const wantedGoals=[["hQUpper","q i≤17"],["hQLower","9≤q i"],["hQNext","carry q (i+1)=1"],["hSUpper","s i≤8"],["hSLower","9≤s i"]];
const goals=[...body.matchAll(/have (\w+) : ([^\n]+) := by omega/g)].map(x=>[x[1],x[2]]);
eq(goals.length,5,"five typed arithmetic goals");goals.forEach((g,j)=>{eq(g[0],wantedGoals[j][0],"goal name "+j);eq(canon(g[1]),canon(wantedGoals[j][1]),"goal type "+j);});
for(const step of["rw [hRQ,hRLow,hRBack] at hRBalance","rw [hQS,hQPrev,hQLow,hQBackPrev,hQBack] at hQBalance","  omega"])ok(body.includes(step),"proof step "+step);
eq(flatten(tree(U.signature(s,"column_constraints").returnType)).length,9,"nine constraints per row");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"axiom query "+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"one public");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation only");
const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(x,y)=>plus(x,scale(y,-1)),certificates=[];
function certificate(label,result,terms0){const sum=add(...terms0.map(t=>scale(t.polynomial,t.multiplier)));eq(sum,result,"affine certificate "+label);for(const t of terms0)if(t.relation==="le")ok(t.multiplier>=0,"nonnegative multiplier "+label);certificates.push({label,result,relation:"le_zero",terms:terms0});}
const le=(polynomial,multiplier=1)=>({polynomial,multiplier,relation:"le"}),equal=(polynomial,multiplier=1)=>({polynomial,multiplier,relation:"eq"});
certificate("RnextCarry0 implies Q<=9",sub(V("q"),C(9)),[le(sub(V("r"),C(9)),2),le(sub(V("rbNext"),C(1))),equal(sub(add(V("q"),C(10)),add(scale(V("r"),2),V("rbNext"))))]);
certificate("RnextCarry1 implies Q<=17",sub(V("q"),C(17)),[le(sub(V("r"),C(18)),2),le(sub(V("rbNext"),C(1))),equal(sub(add(V("q"),C(20)),add(scale(V("r"),2),V("rbNext"))))]);
certificate("Q reflected1 implies Q>=9",sub(C(9),V("q")),[le(sub(C(10),add(V("q"),V("qbNext")))),le(sub(V("qbNext"),C(1)))]);
const quotientRemainder=sub(add(V("q"),C(1)),C(10));eq(quotientRemainder,sub(V("q"),C(9)),"Q quotient remainder");certificates.push({label:"QlowerNext1",kind:"integer_quotient",numerator:add(V("q"),C(1)),quotient:1,remainder:quotientRemainder,ranges:{q:[9,17]},remainder_interval:[0,8]});ok(9-9>=0&&17-9<=9,"Q quotient valid remainder");
certificate("Growing Q gives S<=8",sub(V("s"),C(8)),[equal(sub(add(V("s"),C(20)),add(V("q"),C(11)))),le(sub(V("q"),C(17)))]);
certificate("S reflected1 gives S>=9",sub(C(9),V("s")),[le(sub(C(10),add(V("s"),V("sbNext")))),le(sub(V("sbNext"),C(1)))]);
certificate("Incompatible S bounds",C(1),[le(sub(V("s"),C(8))),le(sub(C(9),V("s")))]);
eq(canon(flatten(tree(U.signature(s,"column_constraints").returnType))[2]),canon("carry q (i+1)≤1"),"natural following-carry bit bound supplied by exact helper");certificates.push({label:"R lower-next exhaustive split",kind:"natural_bit",constraint:"0<=carry r(i+1)<=1",cases:[0,1],enumeration:false});
const findings=["Exact full20 has mixed nongrowing/growing maps and widthsN/N/N+1; old da549 full17 has two nongrowing edges and does not apply.","All four helpers are literal4d074 and reuse peer549 without replay.","Three constraints and two balances supply28 exact arguments; the literal full-type audit supplies20.","The Rnext carry0/1 split is exhaustive for a bounded natural bit, not an orbit search.","R nongrowth with lower0/reflected1 bounds Q<=17 in both carry cases.","Q reflected1 bounds Q>=9; current lower1 then forces following lower1.","The growing balance is S+20=Q+11, hence S<=8.","S reflected1 and next reflected bit<=1 imply S>=9; the two bounds contradict.","Actual application at22 uses only existing ports and room from27<=N; no new original guard is needed.","This excludes a specified local row, not the whole original196 branch or conjecture. Native compile/replay/axiom audit remain pending."];
return{schema:"p196-nongrowing-growing-nine-back-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),check_count:checks.length,checks,findings,finding_count:findings.length,full_arity:20,helper_calls:5,helper_arguments:28,audit_arguments:20,scalar_certificates:certificates,scalar_certificate_count:certificates.length,source_corrections:0,audit_corrections:0,native:0,old_program_replay:0};
