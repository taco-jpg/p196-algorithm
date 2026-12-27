"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact,trimComments};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
for(const[k,s]of Object.entries(input.bodies))check("body pin "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]));
const f=input.fragments,ending="end P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion\n";
const built=input.bodies.common_source.slice(0,-ending.length)+"\n"+f.helpers+"\n"+f.header+f.prefix+f.body1+f.body2+"\n#print axioms physical_second_profile_fifteen_impossible\n"+ending;
check("complete source constructor exact",built===input.bodies.source);
const d0=P.decl(built,"theorem physical_fifteen_forward_necessity"),old=P.decl(input.bodies.common_source,"theorem physical_fifteen_forward_necessity"),d=P.decl(built,"theorem physical_second_profile_fifteen_impossible");
check("entire common25 header retained",d0.header===old.header);check("entire common25 proof retained",d0.body===old.body);
check("new full44",d.names.length===44,d.names);
check("source contains only two public theorems",(built.match(/^theorem /gm)||[]).length===2);
const app="P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion.physical_second_profile_fifteen_impossible";
const audit=input.bodies.common_audit+"\nexample "+d.domain+" :\n"+d.result+" := by\n  exact "+app+" "+d.names.join(" ")+"\n\n#print axioms "+app+"\n";
check("entire full2 audit constructor exact",audit===input.bodies.audit);
let at=0;for(const target of [d0,d]){const e=P.decl(audit,"example",at);at=e.start+7;check("audit full domain "+target.names.length,P.compact(e.domain)===P.compact(target.domain));check("audit full conclusion "+target.names.length,P.compact(e.result)===P.compact(target.result));}
check("Foundation-only import",(built.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
check("both exact source axiom queries",(built.match(/^#print axioms /gm)||[]).length===2);
check("both exact audit axiom queries",(audit.match(/^#print axioms /gm)||[]).length===2);
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option "+option,built.includes("set_option "+option)&&audit.includes("set_option "+option));
check("no holes/native evaluation/new axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.trimComments(built).replace(/#print axioms[^\n]*/g,"")));
check("no M reflected carry premise",!d.groups.some(g=>g.type.startsWith("backCarry m ")));
check("only C reflected-six imported",d.groups.filter(g=>g.type.startsWith("backCarry ")).length===1&&d.groups.find(g=>g.type.startsWith("backCarry ")).type==="backCarry c (N+1) 6=1");
check("no Q or selected premise",!d.domain.includes("selected")&&!d.domain.includes("MirroredThirdRow"));
check("new conclusion False",d.result==="False");
check("width relation exact",d.groups.find(g=>g.names.includes("hTN")).type==="N=T+1");
check("room is uniform lower bound",d.groups.find(g=>g.names.includes("hRoom")).type==="9 ≤ N");
check("all seven actual relations retained",d.groups.filter(g=>g.type.startsWith("∀ i,")).length===7);
check("prefix extraction uses actual carry congruence",f.helpers.includes("carry_congr_upto q (fun i => p[i]!) 6 hEq"));
check("all Foundation equations normalized at literal indices",(built.match(/simp only \[Nat.reduceAdd\]/g)||[]).length>=15);
const commonCall="physical_fifteen_forward_necessity m k j c N hm hk hj hc hSix hMGrow hKZero hJZero hCZero (hMK 6 (by omega)) (hKJ 6 (by omega)) (hJC 6 (by omega)) hM5 hMLow6 hKLow6 hJLow6 hCLow6 hKBack6 hJBack6 hCBack6";
check("complete common25 call exact",P.compact(d.body).includes(P.compact(commonCall)));
for(const site of ["have hUpstream := upstream_three_cases","have hWDistance := growing_seven_lower","have hSmall := small_back_seven","rcases hUpstream with hEight | hSeventeen","exact final_growth_collision"])
 check("deductive bridge "+site,d.body.includes(site));
const rows=input.prefixes;
const carry=p=>{const a=[0];for(const q of p)a.push(Math.floor((q+a[a.length-1])/10));return a;};
for(const r of rows){const c=carry(r.values);check("actual prefix carries "+r.row,c[5]===r.low5&&c[6]===r.low6,{low5:c[5],low6:c[6]});check("literal six-prefix "+r.row,P.compact(d.domain).includes(P.compact("["+r.row+" 0,"+r.row+" 1,"+r.row+" 2,"+r.row+" 3,"+r.row+" 4,"+r.row+" 5]=["+r.values.join(",")+"]")));}
for(const[x,y,back]of [["w","v",1],["v","s",0],["s","m",1],["k","j",1],["j","c",1]]){
 const r=rows.find(r=>r.row===x),next=rows.find(r=>r.row===y).values[5],b5=r.values[5]<9?0:1;
 const b6=next+10*(r.low6+b5)-2*r.values[5]-r.low5;
 check("actual NG fifth carry "+x,b6===back&&b6>=0&&b6<=1,{b5,b6});
}
const upstream=[];
for(let s=0;s<=18;s++)for(let bs=0;bs<=1;bs++)for(const m of[8,17])for(let bv=0;bv<=1;bv++)for(let bw=0;bw<=1;bw++){
 const ls=Math.floor(s/10);if(s+bs<10||m+10*(ls+1)!==2*s+bs)continue;
 const v=(s-bv)/2,w=(v+19-bw)/2;if(!Number.isInteger(v)||!Number.isInteger(w)||w<0||v<0)continue;
 const r={w,v,s,m,bw,bv,bs,ls};
 check("upstream exact row "+upstream.length,JSON.stringify(r)===JSON.stringify(m===8?{w:13,v:7,s:14,m:8,bw:0,bv:0,bs:0,ls:1}:{w:14,v:9,s:18,m:17,bw:0,bv:0,bs:1,ls:1}));
 upstream.push(r);
}
check("both upstream rows retained",upstream.length===2);
const xLower=[];
for(let q=0;q<=18;q++)for(let low=0;low<=1;low++)for(let inner=0;inner<=1;inner++){
 const lo=Math.floor((q+low)/10),back=Math.floor((q+inner)/10),high=(q+inner)%10,w6=q+8+back-10*lo;
 if(w6<13||w6>14)continue;
 for(let w7=high;w7<=18;w7++)if(w6>w7+9)throw Error("growing lower counterexample");
 xLower.push({q,low,inner,lo,back,high,w6});
}
check("growing lower all actual local assignments",xLower.length>0,{assignments:xLower.length});
const small=[];
for(let w=4;w<=9;w++)for(let bw=0;bw<=1;bw++)for(let bv=0;bv<=1;bv++){
 const lo=Math.floor((w+1)/10),v=2*w+1+bw-10*lo;
 if(w+bw>9||v+bv>9)continue;
 check("seventh small-back row "+small.length,v===9&&bv===0&&(w===4||w===9));small.push({w,v,bw,bv,lo});
}
check("two small-back rows retained",small.length===2);
const failures={s_back7:0,k_back7:0,precondition:0},survivors=[];
for(const u of upstream)for(let w=0;w<=18;w++)for(let bw=0;bw<=1;bw++)for(let bv=0;bv<=1;bv++)for(let bs=0;bs<=1;bs++)for(let bm=0;bm<=1;bm++)for(let bk=0;bk<=1;bk++){
 if(w+9<u.w||Math.floor((w+bw)/10)!==0)continue;
 const lw=Math.floor((w+1)/10),v=2*w+1+bw-10*lw;
 if(v<0||v>18||Math.floor((v+bv)/10)!==0)continue;
 const lv=Math.floor(v/10),s=2*v+bv-10*lv;
 if(s<0||s>18||Math.floor((s+bs)/10)!==u.bs){failures.s_back7++;continue;}
 const ls=Math.floor((s+1)/10),m=2*s+1+bs-10*(ls+u.bs);
 if(m<0||m>18){failures.precondition++;continue;}
 const backM7=Math.floor((m+bm)/10),lowM7=u.m===8?0:1,backM6=lowM7;
 const lowM8=Math.floor((m+lowM7)/10),k=m+lowM7+u.m+backM7-10*(lowM8+backM6);
 if(Math.floor((k+bk)/10)!==0){failures.k_back7++;continue;}
 survivors.push({upstream:u,w,v,s,m,k,bw,bv,bs,bm,bk});
}
check("complete local seventh bridge has zero survivors",survivors.length===0,failures);
check("both terminal contradiction sites exercised",failures.s_back7>0&&failures.k_back7>0);
check("source preserves prior full25 report authority",JSON.parse(input.bodies.common_report).check_count===87&&JSON.parse(input.bodies.common_report).finding_count===13);
const findings=[
"Both public statements are complete: common25 plus the44-argument actual-row contradiction.",
"The entire common25 theorem header and proof remain literal.",
"Only actual admissibility, eight clocks, exact row relations, six-prefix records and C reflected-six1 are premises.",
"The first three NG fifth-column identities derive W/V/S reflected-six1/0/1; K/J identities derive their reflected-six1/1.",
"All lower carries at5/6 are derived from the supplied six-prefix words by exact carry congruence.",
"The common consequence is applied with all25 arguments; M reflected-six remains absent from the domain.",
"Actual upstream equations retain both (W,V,S,M)=(13,7,14,8) and(14,9,18,17).",
"The X5=8/17 relation, actual X low/reflected equations and growing emission imply W6<=W7+9.",
"Room N>=9 with N=T+1 gives actual column7 interior for X and every later row.",
"The actual W/V reflected-zero cuts force V7=9, then S7=18.",
"The M8 arm contradicts S reflected-seven0.",
"The M17 arm yields M7 in17/18 and K7>=16, contradicting K reflected-seven0.",
"No fixed word width, center coincidence or chosen M reflected-six value is used.",
"The finite local DATA is an overapproximation; it is not an actual196 model or a Lean execution.",
"The whole actual24 attachment is separate and must discharge this44-argument interface from retained SAME rows.",
"Group0 and the group1/F5=6 alternatives remain unresolved by this endpoint.",
"Prior source/carry DATA and the pre-freeze API simplifications are preserved separately.",
"No native execution, original-provider intake, controller, ref mutation or resource change occurred."
];
return{schema:"second-profile-fifteen-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,finding_count:findings.length,pins:input.pins,arithmetic:{prefixes:rows,upstream,x_lower:xLower,small,contradiction:failures,survivors},history:input.history,reused_common_report:input.pins.common_report};
