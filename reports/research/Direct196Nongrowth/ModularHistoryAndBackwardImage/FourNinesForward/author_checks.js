"use strict";
const H=new Function(input.hash_code+";return {utf8,sha256,gitBlob};")();
const P=new Function(input.parser_code+";return {decl,compact,outer};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const C=[],ck=(name,ok,detail=null)=>{C.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
const s=input.source,a=input.audit,f=input.foundation,name="physical_four_nines_small_fifth_forward";
ck("source exact",pin(s).git_blob===input.pin.source.git_blob);
ck("audit exact",pin(a).git_blob===input.pin.audit.git_blob);
ck("Foundation exact",pin(f).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("old helper donor exact",pin(input.helper_donor).git_blob==="4d23df8428b85225f31e91dd098c80fd8c1d85be");
ck("growth helper donor exact",pin(input.growth_helper_donor).git_blob==="c9eed43346956f488452ed726fef40bed69bc691");
const c=input.construction;
ck("entire source reconstruction",c.header+c.fragments.helpers+c.fragments.first+c.fragments.second+c.fragments.third+c.fragments.fourth+c.theorem===s);
const donorPart=input.helper_donor.slice(input.helper_donor.indexOf("private theorem ng_emission"),input.helper_donor.indexOf("private theorem first_nongrowing_prefix"));
ck("eight helper bodies literal",c.fragments.helpers.startsWith(donorPart));
const growthPart=c.fragments.helpers.slice(donorPart.length);
ck("growth helper body literal",input.growth_helper_donor.includes(growthPart));
ck("Foundation only",JSON.stringify([...s.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]))==='["P196.Foundations.LychrelDigitSums"]');
const d=P.decl(s,name),e=P.decl(a,"example");
ck("full6 argument list",JSON.stringify(d.names)==='["w","N","hw","hN","hPrefix","hSmall"]');
ck("audit full domain",P.compact(d.domain)===P.compact(e.domain));
ck("audit full result",P.compact(d.result)===P.compact(e.result));
ck("exact source endpoint count",[...s.matchAll(/^theorem /gm)].length===1);
ck("exact audit example count",[...a.matchAll(/^example/gm)].length===1);
ck("exact qualified application",e.body.includes("P196.Direct196Nongrowth.FourNinesSmallFifthForward."+name+"\n    w N hw hN hPrefix hSmall"));
for(const [label,txt]of[["source",s],["audit",a]]){
 const clean=txt.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""),stack=[],pairs={")":"(","]":"[","⟩":"⟨"};let balanced=true;
 for(const ch of clean){if("([⟨".includes(ch))stack.push(ch);else if(")]⟩".includes(ch)&&stack.pop()!==pairs[ch])balanced=false;}
 ck(label+" balanced delimiters",balanced&&stack.length===0);
 ck(label+" no holes/custom axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean));
 ck(label+" same resource settings",txt.includes("maxHeartbeats 4000000")&&txt.includes("maxRecDepth 100000"));
}
for(const t of["[18,18,18,18]","[9,18,18,18]","[10,8,18,18]","[1,9,17,18]"])ck("public prefix "+t,d.result.includes(t));
for(const t of["carry w N = 0","carry y N = 1","carry z (N+1) = 1","carry a (N+2) = 1","carry p (N+3) = 0"])ck("public clock "+t,d.result.includes(t));
for(const t of["nextWidth w N = N","nextWidth y N = N+1","nextWidth z (N+1) = N+2","nextWidth a (N+2) = N+3","nextWidth p (N+3) = N+3"])ck("public width "+t,d.result.includes(t));
for(const n of["four_nines_to_eighteens","eighteens_to_nine_eighteens","nine_eighteens_to_ten_eight","ten_eight_to_one_nine"])ck("complete private stage "+n,s.includes("private theorem "+n)&&d.body.includes(n));
ck("derived W clock from same reflected0",c.fragments.first.includes("change carry w N = 0 at hwb0"));
ck("derived Z clock from large second coefficient",c.fragments.second.includes("large_column_carries z (N+1) 1 hz")&&c.fragments.second.includes("rw [hz0,hzb1] at hb"));
ck("no source proof by finite decide",!/\b(decide|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
const W=[9,9,9,9],wl=[0,0,0,0,0],wb=[0,0,0,0,0];
for(let i=0;i<4;i++){ck("W low recurrence "+i,Math.floor((W[i]+wl[i])/10)===wl[i+1]);ck("W reflected recurrence "+i,Math.floor((W[i]+wb[i+1])/10)===wb[i]);}
const Y=W.map((x,i)=>(x+wl[i])%10+(x+wb[i+1])%10),yl=[0];for(const x of Y)yl.push(Math.floor((x+yl.at(-1))/10));
const yb=[1,1,1,1];
const grow=(q,low,back)=>[(q[0]+low[0])%10+1,...q.slice(1).map((x,j)=>(x+low[j+1])%10+(q[j]+back[j+1])%10)];
ck("Y four actual emissions",JSON.stringify(Y)==="[18,18,18,18]");
ck("Y actual low",JSON.stringify(yl)==="[0,1,1,1,1]");
for(let i=0;i<3;i++)ck("Y reflected recurrence "+i,yb[i]===Math.floor((Y[i]+yb[i+1])/10));
for(const bit of[0,1])ck("Y last back bit "+bit,yb[3]===Math.floor((Y[3]+bit)/10));
const Z=grow(Y,yl,yb),zl=[0];for(const x of Z)zl.push(Math.floor((x+zl.at(-1))/10));const zb=[1,1,1,1];
ck("Z exact four",JSON.stringify(Z)==="[9,18,18,18]");
ck("Z low frame",JSON.stringify(zl)==="[0,0,1,1,1]");
for(let i=0;i<3;i++)ck("Z reflected recurrence "+i,zb[i]===Math.floor((Z[i]+zb[i+1])/10));
for(const bit of[0,1])ck("Z last back bit "+bit,zb[3]===Math.floor((Z[3]+bit)/10));
const A=grow(Z,zl,zb),al=[0];for(const x of A)al.push(Math.floor((x+al.at(-1))/10));const ab=[1,0,1,1];
ck("A exact four",JSON.stringify(A)==="[10,8,18,18]");
ck("A actual low",JSON.stringify(al)==="[0,1,0,1,1]");
for(let i=0;i<3;i++)ck("A reflected recurrence "+i,ab[i]===Math.floor((A[i]+ab[i+1])/10));
for(const bit of[0,1])ck("A last back bit "+bit,ab[3]===Math.floor((A[3]+bit)/10));
const R=grow(A,al,ab);ck("P exact four",JSON.stringify(R)==="[1,9,17,18]");
for(const bit of[0,1])ck("P nongrowth from outer1 "+bit,Math.floor((R[0]+bit)/10)===0);
for(const gamma of[0,1])ck("old actual W4 supplies smallness "+gamma,4+gamma<=8);
const findings=[
 "The input fifth-column upper8 is explicit in this standalone generic theorem and follows from the previous cascade's W4=4+gamma with gamma<=1.",
 "No old endpoint or prior full4 source is changed.",
 "Eight carry helpers and the shifted growth identity are literal source reuse; no duplicate classification credit.",
 "Every stage uses actual admissibility and exact Foundation column identities.",
 "The first clock0 is derived from the small fifth column and all four reflected nine carries.",
 "The later outer9 row grows because its second coefficient18 forces reflected carry1.",
 "The full trajectory has clocks01110 and widths N,N,N+1,N+2,N+3.",
 "All four visible coefficient prefixes are fixed; no boundary-bit alternative has been discarded.",
 "The complete full6 public type is repeated literally in its imported audit.",
 "Only local fixed-prefix arithmetic is evaluated; no width search, scalar census, or new finite model construction.",
 "When composed with the prior actual W at t+6 and width L+1, the final symbolic row is at t+10 and width L+4; an explicit new actual wrapper is not authored here.",
 "The existing normalizedZero theorem concerns another normalized row and is not substituted for the SAME actual trajectory.",
 "No selected exit, return cycle, actual196 occurrence, contradiction, or native admission is claimed."
];
return {schema:"four-nines-forward-author-review-v1",status:"PASS_SOURCE_ONLY_AUTHOR",checks:C.length,findings_count:findings.length,check_results:C,findings,source:pin(s),audit:pin(a),full_endpoints:1,arity:6,frames:{W,wl,wb,Y,yl,yb,Z,zl,zb,A,al,ab,P:R},clocks:[0,1,1,1,0],widths:["N","N","N+1","N+2","N+3"],native:0};
