"use strict";
const H=new Function(input.construction.hash_code+";return {utf8,sha256,gitBlob};")();
const P=new Function(input.construction.parser_code+";return {decl,prop,compact,outer,spine};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const C=[],ck=(name,ok,detail=null)=>{C.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
const built=new Function("input",input.builder)(input.construction);
const s=built.files["CurrentSixZeroDepartureThirdPrefix.lean.txt"],a=built.files["ImportedAudit.lean.txt"];
const old=input.construction.base_source,oa=input.construction.base_audit;
const inv=JSON.parse(built.files["INVERSE.json"]),ep=JSON.parse(built.files["ENDPOINTS.json"]);
ck("source exact prospective pin",pin(s).git_blob===input.expected.source.git_blob);
ck("audit exact prospective pin",pin(a).git_blob===input.expected.audit.git_blob);
ck("Foundation exact complete body",pin(input.construction.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("old source exact reviewed full2",pin(old).git_blob==="4d23df8428b85225f31e91dd098c80fd8c1d85be");
ck("old audit exact reviewed full2",pin(oa).git_blob==="de7ba04ac7131c9ad032b7a86c59838d193fb748");
ck("entire old source inverse",s.replace(inv.inserted_additions,"").replace(inv.inserted_axiom_suffix,"")===old);
ck("entire old audit inverse",a.slice(0,oa.length)===oa&&a.slice(oa.length)===inv.appended_audit);
const names=ep.endpoints.map(e=>e.name);
ck("exact four public endpoints",JSON.stringify(names)===JSON.stringify(["physical_current_eight_third_prefix","actual196_current_eight_third_prefix","physical_q1127161715_forward_cascade","actual196_current_eight_forward_cascade"]));
ck("exact full arities",JSON.stringify(ep.endpoints.map(e=>e.arity))==="[5,6,5,6]");
ck("only literal Foundation import",JSON.stringify([...s.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]))==='["P196.Foundations.LychrelDigitSums"]');
for(const n of names.slice(0,2)){
 const x=P.decl(old,n),y=P.decl(s,n);
 ck(n+" whole header unchanged",x.header===y.header);
 const os=old.indexOf("theorem "+n),ns=s.indexOf("theorem "+n);
 const oe=n===names[0]?old.indexOf("\ntheorem "+names[1],os):old.indexOf("\n#print axioms",os);
 ck(n+" complete proof literal",s.slice(ns,ns+oe-os)===old.slice(os,oe));
}
const rawFrame=input.construction.frame_definition.slice(input.construction.frame_definition.indexOf(": Prop :=")+9).trim();
const expand=(x)=>x.replace("QForwardCascadeFrame q L","("+rawFrame+")").replace("QForwardCascadeFrame (columnSum q L) L","("+rawFrame.replace(/\bq\b/g,"(columnSum q L)")+")");
let from=0;
for(const n of names){
 const d=P.decl(s,n),e=P.decl(a,"example",from);from=e.start+7;
 ck(n+" full audit domain",P.compact(d.domain)===P.compact(e.domain));
 ck(n+" expanded result",P.compact(P.outer(expand(d.result)))===P.compact(P.outer(e.result)));
 ck(n+" audit exact term application",e.body.includes("exact P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix."+n+" "+d.names.join(" ")));
 ck(n+" source axiom suffix",s.includes("#print axioms "+n+"\n"));
 ck(n+" audit axiom suffix",a.includes("#print axioms P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix."+n+"\n"));
}
for(const [label,txt] of [["source",s],["audit",a]]){
 const clean=txt.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const stack=[],pairs={")":"(","]":"[","⟩":"⟨"};let balanced=true;
 for(const ch of clean){if("([⟨".includes(ch))stack.push(ch);else if(")]⟩".includes(ch)&&stack.pop()!==pairs[ch])balanced=false;}
 ck(label+" balanced complete syntax delimiters",balanced&&stack.length===0);
 ck(label+" no holes or custom axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 ck(label+" strict cap retained",txt.includes("set_option maxHeartbeats 4000000")&&txt.includes("set_option maxRecDepth 100000"));
}
const actual=P.decl(s,names[3]),physical=P.decl(s,names[2]);
ck("actual six domain unchanged",P.compact(actual.domain)===P.compact(P.decl(old,names[1]).domain));
ck("whole SAME old witness record",actual.result.includes("("+input.construction.old_record+")"));
ck("same old actual6 call",actual.body.includes("actual196_current_eight_third_prefix t d L hd hL hPrefix"));
ck("three exact canonical forward calls",(actual.body.match(/:= representation_next/g)||[]).length===3);
ck("no new current prefix premise",actual.names.length===6);
for(const k of [4,5,6])ck("canonical time t+"+k,actual.body.includes("change Canonical (Lychrel196.orbit 196 (t+"+k+"))"));
for(const row of ["S","T","W"]){
 ck(row+" typed clock",actual.body.includes("change carry "+row+" N = 0"));
 ck(row+" finite transfer",actual.body.includes("carry_congr_upto")&&actual.result.includes("= "+row+" i"));
}
for(const n of ["next_column_overflow_interior","next_column_overflow_outer","representation_next","carry_congr_upto","admissible_next","outer_small_no_overflow","outer_large_overflow"]){
 ck("public Foundation API "+n,new RegExp("(?:^|\\n)theorem "+n+"\\b").test(input.construction.foundation));
}
ck("literal reflected interior alignment",s.includes("have hind : L-i+1 = L-(i-1) := by omega\n  rw [hind] at he\n  exact he"));
ck("actual beta from S",rawFrame.includes("let beta := backCarry s N 6"));
ck("actual gamma from T",rawFrame.includes("let gamma := backCarry t N 5"));
ck("four-nine clock zero public",rawFrame.includes("Admissible N w ∧ carry w N = 0 ∧ nextWidth w N = N"));
ck("no smallness or selected premise",!/\b(hsmall|selected|firstHit)\b/.test(physical.domain));
const Q=[11,2,7,16,17,15],qlow=[0];for(const x of Q)qlow.push(Math.floor((x+qlow.at(-1))/10));
const qb=[1,0,0,1,1,1];
ck("Q low actual recurrence",JSON.stringify(qlow)==="[0,1,0,0,1,1,1]");
for(let i=0;i<5;i++)ck("Q back recurrence "+i,qb[i]===Math.floor((Q[i]+qb[i+1])/10));
for(const tail of [0,1])ck("Q back5 actual bit "+tail,qb[5]===Math.floor((Q[5]+tail)/10));
const S=[(Q[0]+qlow[0])%10+1];for(let i=1;i<6;i++)S.push((Q[i]+qlow[i])%10+(Q[i-1]+qb[i])%10);
ck("growth S complete six",JSON.stringify(S)==="[2,4,9,14,15,14]");
const sl=[0];for(const x of S)sl.push(Math.floor((x+sl.at(-1))/10));
ck("S low complete seven",JSON.stringify(sl)==="[0,0,0,0,1,1,1]");
const cases=[];
for(const beta of [0,1])for(const theta of [0,1]){
 const sb=Array(7);sb[6]=beta;for(let i=5;i>=0;i--)sb[i]=Math.floor((S[i]+sb[i+1])/10);
 const T=S.map((x,i)=>(x+sl[i])%10+(x+sb[i+1])%10);
 const tl=[0];for(const x of T)tl.push(Math.floor((x+tl.at(-1))/10));
 const tb=Array(7);tb[6]=theta;for(let i=5;i>=0;i--)tb[i]=Math.floor((T[i]+tb[i+1])/10);
 const gamma=tb[5],W=T.slice(0,5).map((x,i)=>(x+tl[i])%10+(x+tb[i+1])%10);
 const wl=[0];for(const x of W)wl.push(Math.floor((x+wl.at(-1))/10));
 const key="boundary("+beta+","+theta+") ";
 ck(key+"S reflected frame",JSON.stringify(sb)==JSON.stringify([0,0,1,1,1,1,beta]));
 ck(key+"T six",JSON.stringify(T)==JSON.stringify([4,9,9,9,12,9+beta]));
 ck(key+"T low",JSON.stringify(tl)==="[0,0,0,0,0,1,1]");
 ck(key+"T reflected",JSON.stringify(tb)==JSON.stringify([0,1,1,1,1,gamma,theta]));
 ck(key+"gamma formula",gamma===Math.floor((9+beta+theta)/10));
 ck(key+"beta <= gamma",beta<=gamma);
 ck(key+"beta zero correlation",beta!==0||gamma===theta);
 ck(key+"beta one correlation",beta!==1||gamma===1);
 ck(key+"W five",JSON.stringify(W)==JSON.stringify([9,9,9,9,4+gamma]));
 ck(key+"W low",JSON.stringify(wl)==="[0,0,0,0,0,0]");
 for(const inner of [0,1]){
  const wb=Array(6);wb[5]=inner;for(let i=4;i>=0;i--)wb[i]=Math.floor((W[i]+wb[i+1])/10);
  ck(key+"W reflected continuation "+inner,JSON.stringify(wb.slice(0,5))==="[0,0,0,0,0]");
 }
 ck(key+"first three clocks",qb[0]===1&&sb[0]===0&&tb[0]===0);
 cases.push({beta,theta,gamma,Q,qlow,qb,S,sl,sb,T,tl,tb,W,wl,W_back0_through4:[0,0,0,0,0],clocks:[1,0,0,0]});
}
const findings=[
 "The old full5/6 source and audit are literal inverses; no old public premise or proof changes.",
 "The cascade uses actual Foundation column identities and actual bounded carries, without a new census.",
 "Q grows from outer11; S and T do not grow from outer2 and4.",
 "The fourth row W is nongrowing: small W4 forces all reflected carries0 through index0.",
 "beta and gamma are actual carries, not new public inputs.",
 "beta0 retains gamma=the next actual reflected T carry; beta1 forces gamma1.",
 "The four beta/theta checks are local boundary checks, not global symmetric realizations.",
 "The actual6 endpoint keeps SAME u/r/q and their complete old record.",
 "New canonical rows occur at t+4/t+5/t+6 with width L+1 and retained finite representations.",
 "Explicit typed changes align local aliases before the three canonical transports.",
 "All new public conclusions are expanded in the full4 audit.",
 "No selected exit, uniform smallness, return, contradiction, or actual occurrence is asserted.",
 "The final W frame fails the growing-q/reflected1 inlet of the compared NineTailStep.",
 "Pre-freeze formatting and typed-alias authoring history is retained separately from native failures.",
 "No Lean/native/host/provider/ref operation was performed."
];
return {schema:"p196-cascade-author-source-data-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks:C.length,findings_count:findings.length,check_results:C,findings,source:pin(s),audit:pin(a),files:Object.fromEntries(Object.entries(built.files).map(([k,v])=>[k,pin(v)])),arities:[5,6,5,6],total_arguments:22,boundary_cases:cases,qualification:"Source-only static and local arithmetic DATA, not native verification or realizability."};
