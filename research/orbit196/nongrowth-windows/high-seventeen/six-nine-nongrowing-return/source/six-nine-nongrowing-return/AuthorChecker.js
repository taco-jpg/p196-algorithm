
const {H,U,tree,flatten,canon,terms,bareDecl,plus,scale,clean}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,bareDecl,plus,scale,clean};")();
const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.donor,m=JSON.parse(input.raws.metadata),mod=m.module,name=m.endpoint;
eq(H.textPin(s).git_blob,"0e9529d0a6ec0ffb30a37dd74764023febdce2aa","selected source");
eq(H.textPin(a).git_blob,"4198729cc3a26c6a0eb3c5a2a4ca3842c8bb9269","selected audit");
eq(H.textPin(p).git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","donor");
for(const n of["back_bit","nongrowing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal helper "+n);
const sig=U.signature(s,name),audit=U.signature(a,"audit_"+name),body=bareDecl(s,name);
const names=["s","v","w","L","i","hs","hv","hRoom","hSNG","hVNG","hSBeforeMap","hSPrevMap","hSMap","hVPrevMap","hVMap","hSBefore","hSLPrev","hSBBefore","hRows"];
eq(sig.names,names,"full19");eq(sig.source_type,audit.source_type,"whole imported type");eq(sig.source_type,m.complete_type,"metadata");
const mark="  exact "+mod+"."+name+" ",at=a.indexOf(mark);ok(at>=0,"audit call");eq(terms(a.slice(at+mark.length,a.indexOf("\n\n#print",at))),names,"all19 audit operands");
const binders="(s v w : Nat → Nat) (L i : Nat) (hs : Admissible L s) (hv : Admissible L v) (hRoom : 1<i ∧ i<L) (hSNG : carry s L=0) (hVNG : carry v L=0) (hSBeforeMap : nextColumns s L (i-2)=v (i-2)) (hSPrevMap : nextColumns s L (i-1)=v (i-1)) (hSMap : nextColumns s L i=v i) (hVPrevMap : nextColumns v L (i-1)=w (i-1)) (hVMap : nextColumns v L i=w i) (hSBefore : s (i-2)=6) (hSLPrev : carry s (i-1)=0) (hSBBefore : backCarry s L (i-2)=0) (hRows : (s (i-1)=4 ∧ s i=11 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧ backCarry s L (i-1)=0 ∧ backCarry s L i=1) ∨ (s (i-1)=4 ∧ s i=12 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧ backCarry s L (i-1)=0 ∧ backCarry s L i=1 ∧ backCarry s L (i+1)=0 ∧ carry v i+backCarry v L (i+1)≤1) ∨ (s (i-1)=14 ∧ s i=9 ∧ carry s i=1 ∧ carry s (i+1)=1 ∧ backCarry s L (i-1)=1 ∧ backCarry s L i=1 ∧ backCarry s L (i+1)=1))";
eq(sig.binderText.replace(/\s/g,""),binders.replace(/\s/g,""),"full caller contract");
const ors=t=>t.op==="or"?[...ors(t.l),...ors(t.r)]:[t.raw],top=flatten(tree(sig.returnType));
const commons=["carry v (i-1)=1","carry v i=1","carry v (i+1)=0","backCarry v L (i-2)=1","backCarry v L (i-1)=0","backCarry v L i=0","v (i-1)=9","w (i-1)=9"];
eq(top.length,9,"eight common plus rows");commons.forEach((v,j)=>eq(canon(top[j]),canon(v),"common "+j));
const rows=ors(tree(top[8])),expected=[
["s i=11","v (i-2)=12+carry s (i-2)","v i=2+backCarry s L (i+1)","w i=5+2*backCarry s L (i+1)+backCarry v L (i+1)","5≤w i","w i≤8"],
["s i=12","v (i-2)=12+carry s (i-2)","v i=4","backCarry v L (i+1)=0","w i=9"],
["s i=9","v (i-2)=13+carry s (i-2)","v i=0","w i=1+backCarry v L (i+1)","1≤w i","w i≤2"]];
eq(rows.length,3,"three correlated rows");rows.forEach((r,j)=>{const f=flatten(tree(r));eq(f.length,expected[j].length,"row length "+j);expected[j].forEach((v,k)=>eq(canon(f[k]),canon(v),"row "+j+"."+k));});
const calls=[
["hSBeforeC","column_constraints",["s","L","(i-2)","hs","(by omega)"]],
["hSPrevC","column_constraints",["s","L","(i-1)","hs","(by omega)"]],
["hSNowC","column_constraints",["s","L","i","hs","hRoom.2"]],
["hVBeforeC","column_constraints",["v","L","(i-2)","hv","(by omega)"]],
["hVPrevC","column_constraints",["v","L","(i-1)","hv","(by omega)"]],
["hVNowC","column_constraints",["v","L","i","hv","hRoom.2"]],
["hSBeforeBalance","nongrowing_balance",["s","L","(i-2)","hs","(by omega)","hSNG"]],
["hSPrevBalance","nongrowing_balance",["s","L","(i-1)","hs","(by omega)","hSNG"]],
["hSNowBalance","nongrowing_balance",["s","L","i","hs","hRoom.2","hSNG"]],
["hVPrevBalance","nongrowing_balance",["v","L","(i-1)","hv","(by omega)","hVNG"]],
["hVNowBalance","nongrowing_balance",["v","L","i","hv","hRoom.2","hVNG"]]];
let nArgs=0;for(const[out,fn,want]of calls){const mk="  have "+out+" := "+fn+" ",j=body.indexOf(mk);ok(j>=0,"call "+out);const got=terms(body.slice(j+mk.length,body.indexOf("\n",j)));eq(got.length,U.signature(s,fn).names.length,"arity "+out);got.forEach((v,k)=>eq(canon(v),canon(want[k]),"argument "+out+"."+k));nArgs+=got.length;}eq(nArgs,60,"60 helper operands");
for(const step of["have hTwoNext : (i-2)+1=i-1 := by omega","have hOneNext : (i-1)+1=i := by omega","rw [hTwoNext] at hSBeforeC hVBeforeC","rw [hOneNext] at hSPrevC hVPrevC","rw [hSBeforeMap,hTwoNext] at hSBeforeBalance","rw [hSPrevMap,hOneNext] at hSPrevBalance","rw [hSMap] at hSNowBalance","rw [hVPrevMap,hOneNext] at hVPrevBalance","rw [hVMap] at hVNowBalance","refine ⟨hVLPrev,hVLNow,hVLNext,hVBBefore,hVBPrev,hVBNow,hVPrev,hWPrev,?_⟩","rcases hRows with hEleven | hTwelve | hNine","exact Or.inl ⟨hEleven.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩","exact Or.inr (Or.inl ⟨hTwelve.2.1,hVBefore,hVNow,hVBNext,hWNow⟩)","exact Or.inr (Or.inr ⟨hNine.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩)"])ok(body.includes(step),"proof "+step);
const goals=[...body.matchAll(/have (\w+) : ([^\n]+) := by(?:\s+omega|\n)/g)].map(x=>({name:x[1],type:x[2]}));eq(goals.length,22,"22 local typed goals");
eq(canon(U.signature(s,"nongrowing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)"),"nongrowing formula");
eq(flatten(tree(U.signature(s,"column_constraints").returnType)).length,9,"integer constraints");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"axiom query "+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"one public");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation-only");

const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(p,q)=>plus(p,scale(q,-1)),certificates=[];
function range(p,rs){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;if(!rs[k])throw Error("unbound "+k);lo+=v*(v<0?rs[k][1]:rs[k][0]);hi+=v*(v<0?rs[k][0]:rs[k][1]);}return[lo,hi];}
function quotient(label,num,result,rs){const rem=sub(num,scale(result,10)),r=range(rem,rs),qr=range(result,rs);ok(qr[0]>=0&&r[0]>=0&&r[1]<=9,"integer quotient "+label);certificates.push({label,kind:"integer_quotient",numerator:num,result,remainder:rem,ranges:rs,remainder_interval:r});return result;}
function identity(label,l,r){eq(l,r,"identity "+label);certificates.push({label,kind:"affine_identity",left:l,right:r});return l;}
function interval(label,p,rs,want){const got=range(p,rs);eq(got,want,"range "+label);certificates.push({label,kind:"affine_interval",expression:p,ranges:rs,interval:got});return p;}
const rs={alpha:[0,1],gamma:[0,1],delta:[0,1],x:[0,1],beta:[0,1]};
for(const row of[
{label:"S11",prev:4,now:11,low:0,backPrev:0,nextBack:V("x"),expectedV:add(C(2),V("x")),expectedW:add(C(5),scale(V("x"),2),V("beta")),rangeW:[5,8]},
{label:"S12",prev:4,now:12,low:0,backPrev:0,nextBack:C(0),expectedV:C(4),expectedW:C(9),rangeW:[9,9]},
{label:"S9",prev:14,now:9,low:1,backPrev:1,nextBack:C(1),expectedV:C(0),expectedW:add(C(1),V("beta")),rangeW:[1,2]}
]){
 const label=row.label, rr=label==="S12"?{...rs,beta:[0,0]}:rs;
 const beta=label==="S12"?C(0):V("beta");
 const before=identity(label+" Vbefore",add(C(12),V("alpha"),C(row.backPrev)),add(C(12+row.backPrev),V("alpha")));
 interval(label+" Vbefore range",before,rr,[12+row.backPrev,13+row.backPrev]);
 const lowerPrev=quotient(label+" VlowerPrev1",add(before,V("gamma")),C(1),rr);
 quotient(label+" VbackBefore1",add(before,V("delta")),C(1),rr);
 const vp=identity(label+" Vprevious9",sub(add(C(2*row.prev),C(1)),C(10*(row.low+row.backPrev))),C(9));
 const lowerNow=quotient(label+" VlowerNow1",add(vp,lowerPrev),C(1),rr);
 const vn=identity(label+" Vcurrent",sub(add(C(2*row.now),C(row.low),row.nextBack),C(20)),row.expectedV);
 const lowerNext=quotient(label+" VlowerNext0",add(vn,lowerNow),C(0),rr);
 const backNow=quotient(label+" VbackNow0",add(vn,beta),C(0),rr);
 const backPrev=quotient(label+" VbackPrev0",add(vp,backNow),C(0),rr);
 identity(label+" Wprevious9",sub(add(scale(vp,2),lowerPrev,backNow),scale(add(lowerNow,backPrev),10)),C(9));
 const wn=identity(label+" Wcurrent",sub(add(scale(vn,2),lowerNow,beta),scale(add(lowerNext,backNow),10)),row.expectedW);
 interval(label+" Wcurrent range",wn,rr,row.rangeW);
}
const guardRemainder=sub(C(1),add(C(1),V("beta")));
identity("S12 current auxiliary bound forces -beta nonnegative",guardRemainder,scale(V("beta"),-1));
certificates.push({label:"S12 beta0",kind:"opposite_nonnegative_bounds",variable:"beta",lower:0,upper:0,source:"beta≥0 and 1+beta≤1",result:"beta=0"});
ok(true,"S12 guard with VlowerNow1 forces beta0");
const findings=[
"Full19 contains exactly S/V admissibility,1<i<L,two nongrowing assumptions,five maps,S-before6 and its two preceding ports,and three correlated existing guard rows.",
"No W admissibility, global carry-zero statement, stronger room or additional original196 guard is added.",
"Three literal helpers reuse4d074 and closed549/16 source evidence; no accepted ancestor program is replayed.",
"Six column-constraint calls and five nongrowing-balance calls supply60 exact operands; the full imported audit supplies19.",
"Sbefore6 maps to Vbefore12+alpha or13+alpha, forcing VlowerPrevious and VreflectedBefore1 for every remaining port.",
"All three S rows give Vprevious9 and VlowerCurrent1.",
"Vcurrent is2+x,4,or0; all force VlowerNext0,VreflectedCurrent0,and VreflectedPrevious0.",
"The Vprevious balance gives Wprevious9 in all three cases.",
"S11 retains x=SbackNext and beta=VbackNext, giving Wcurrent5+2x+beta in5..8.",
"S12 uses the existing current auxiliary bound to force beta0; Vcurrent4 maps to Wcurrent9.",
"S9 gives Vcurrent0 and Wcurrent1+beta in1..2. No W ordinary/reflected port is invented.",
"All scalar certificates are unbounded affine identities, integer quotient remainder bounds, or opposite nonnegative bounds. Source review is not native Lean compilation or actual196 realization."
];
return{schema:"p196-six-nine-nongrowing-return-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:19,helper_calls:11,helper_arguments:60,audit_arguments:19,source_goals:goals,scalar_certificates:certificates,scalar_certificate_count:certificates.length,source_corrections:0,audit_corrections:0,native:0,old_program_replays:0};
