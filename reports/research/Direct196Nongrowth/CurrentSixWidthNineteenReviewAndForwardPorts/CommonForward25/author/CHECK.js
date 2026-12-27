"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact,trimComments};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function privateSpan(source,name){
 const start=source.indexOf("private theorem "+name);
 if(start<0)throw Error("missing private "+name);
 const tail=source.slice(start), m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(tail.slice(1));
 return (m?tail.slice(0,m.index+1):tail).trimEnd();
}
function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
for(const [key,s] of Object.entries(input.bodies))
 check("exact body "+key,JSON.stringify(pin(s))===JSON.stringify(input.pins[key]),pin(s));
const s=input.bodies.source,a=input.bodies.audit;
const d=P.decl(s,"theorem physical_fifteen_forward_necessity");
const e=P.decl(a,"example");
check("full25 domain",d.names.length===25,d.names);
check("literal expanded audit domain",P.compact(d.domain)===P.compact(e.domain));
check("literal expanded audit conclusion",P.compact(d.result)===P.compact(e.result));
check("entire audit application",P.compact(e.body)===P.compact("by exact "+input.full_name+" "+d.names.join(" ")));
// The comparison above deliberately normalizes the complete application separately.
check("sole public theorem",(s.match(/^theorem /gm)||[]).length===1);
check("sole expanded audit example",(a.match(/^example /gm)||[]).length===1);
check("Foundation-only import",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
check("audit imports exact target",(a.match(/^import .+$/gm)||[]).join("\n")==="import "+input.module);
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 check("unchanged option "+option,s.includes("set_option "+option)&&a.includes("set_option "+option));
check("no admitted proof holes or native evaluation",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.trimComments(s).replace(/#print axioms[^\n]*/g,"")));
check("one source axiom query",(s.match(/^#print axioms /gm)||[]).length===1);
check("one full audit axiom query",(a.match(/^#print axioms /gm)||[]).length===1);
for(const name of input.copied_group3_helpers){
 const x=privateSpan(s,name),y=privateSpan(input.bodies.group3,name);
 check("literal helper "+name,x===y);
}
const bf=privateSpan(s,"back_five_bounds"),oldbf=privateSpan(input.bodies.forward,"back_five_bounds");
check("literal reviewed back-five helper",bf===oldbf);
for(const name of ["column_equation","back_column_equation","carry_bounded","output_bounded","folded_emission_overflow","folded_carry_transition"])
 check("exact Foundation API present "+name,new RegExp("(?:theorem|def)\\s+"+name+"\\b").test(input.bodies.foundation));
check("no M reflected-carry hypothesis",!d.groups.some(g=>g.names.some(n=>/^hMBack/.test(n))));
check("only three successor point equalities",d.groups.filter(g=>g.type.startsWith("nextColumns ")).length===3);
check("six-column room only",d.groups.find(g=>g.names.includes("hRoom")).type==="6 < N");
check("C-next zero retained",P.compact(d.result).includes("nextColumnsc(N+1)6=0"));
check("K reflected-seven zero retained",P.compact(d.result).includes("backCarryk(N+1)7=0"));
check("both M outcomes retained",P.compact(d.result).includes("m6=8")&&P.compact(d.result).includes("m6=17"));
check("actual source derives M-back5",d.body.includes("have hMBack5 : backCarry m N 5=1"));
check("actual source derives K,C low7",d.body.includes("have hKLow7")&&d.body.includes("have hCLow7"));
check("explicit Foundation numeral normalization",s.includes("simp only [Nat.reduceAdd] at ef eb"));
const growing=[];
for(let q=0;q<=18;q++)for(let inner=0;inner<=1;inner++){
 const lo=Math.floor((q+1)/10),back=Math.floor((q+inner)/10),out=q+6+back-10*lo;
 check("growing window "+q+"/"+inner,out>=0&&out<=15&&(out!==14||(q===8&&back===0&&lo===0)||(q===17&&back===1&&lo===1)));
 growing.push({q,inner,lo,back,out});
}
const corner=[];
for(let k=0;k<=15;k++)for(let j=9;j<=18;j++)for(let c=9;c<=18;c++)for(let bk=0;bk<=1;bk++)for(let bj=0;bj<=1;bj++){
 const lj=Math.floor(j/10);
 if(j+bj<10||j+20!==2*k+1+bk||c+10*(lj+1)!==2*j+bj)continue;
 check("fourteen-nine scalar corner "+corner.length,k===14&&j===9&&c===9&&bk===0&&bj===1&&lj===0);
 corner.push({k,j,c,bk,bj,lj});
}
check("corner is nonvacuous",corner.length===1);
const rows=[];
for(const m of growing){
 if(m.out<0||m.out>18)continue;
 const k=m.out,lk=Math.floor((k+1)/10);
 for(let bk=0;bk<=1;bk++){
  if(Math.floor((k+bk)/10)!==1)continue;
  const j=2*k+1+bk-10*(lk+1);if(j<0||j>18)continue;
  const lj=Math.floor(j/10);
  for(let bj=0;bj<=1;bj++){
   if(Math.floor((j+bj)/10)!==1)continue;
   const c=2*j+bj-10*(lj+1);if(c<0||c>18)continue;
   const lc=Math.floor((c+1)/10);
   for(let bc=0;bc<=1;bc++){
    if(Math.floor((c+bc)/10)!==1)continue;
    const next=2*c+1+bc-10*(lc+1);
    check("full actual-equation scalar row "+rows.length,k===14&&j===9&&c===9&&next===0&&bk===0&&bj===1&&bc===1&&(m.q===8||m.q===17));
    rows.push({m:m.q,m_back6:m.back,m_back7:m.inner,m_low7:m.lo,k,j,c,next,k_back7:bk,j_back7:bj,c_back7:bc});
   }
  }
 }
}
check("four rows preserve both free M-inner choices",rows.length===4&&[8,17].every(q=>[0,1].every(b=>rows.some(r=>r.m===q&&r.m_back7===b))));
const findings=[
"Public full25 uses actual admissible rows and three SAME column6 successor identities.",
"Only M5=15 and M-low6=1 are required from the preceding profile; no M-back6 premise is introduced.",
"The exact M reflected recurrence derives M-back5=1.",
"The growing relation gives K6 at most15 without a future-Q or selected-index premise.",
"The K/J/C reflected-one cuts and K/C lower-one cuts force K14/J9/C9.",
"The entire C-next6=0 consequence is retained, so an existing C-to-B identity yields B6=0.",
"K-back7=0 and J/C-back7=1 are actual carry conclusions, not free scalar witnesses.",
"Both M6=8 and M6=17 arms survive, with their opposite reflected-six and lower-seven carries.",
"The scalar check retains both M-back7 values in each M arm.",
"Seven helper bodies are literal copies of pinned prior sources; their source-review statuses remain separate.",
"The complete expanded audit has all25 binders and the exact entire conclusion.",
"All bounded evaluations corroborate the arithmetic helper statements only; they do not establish an actual196 occurrence.",
"No Lean execution, native admission, resource change, provider-original acquisition, or ref mutation is claimed."
];
return {schema:"common-fifteen-forward-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,finding_count:findings.length,findings,pins:input.pins,arithmetic:{growing,corner,rows},limitations:input.limitations};
