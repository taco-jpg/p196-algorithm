"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];function ck(n,p,d=null){checks.push({name:n,pass:!!p,detail:d});if(!p)throw Error(n);}
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
for(const[k,s]of Object.entries(input.bodies))ck("complete body "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,d=P.decl(s,"theorem physical_matched_growing_offset"),e=P.decl(a,"example");
ck("full14 public arguments",d.names.length===14,d.names);
ck("full14 literal audit domain",P.compact(d.domain)===P.compact(e.domain));
ck("complete literal audit conclusion",P.compact(d.result)===P.compact(e.result));
ck("complete audit call",P.compact(e.body)===P.compact("by exact "+input.module+".physical_matched_growing_offset "+d.names.join(" ")));
ck("source axiom query",s.includes("#print axioms physical_matched_growing_offset"));
ck("full audit axiom query",a.includes("#print axioms "+input.module+".physical_matched_growing_offset"));
ck("one public endpoint",(s.match(/^theorem /gm)||[]).length===1);
ck("Foundation-only import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
for(const n of input.copied_helpers)ck("literal entire accepted helper "+n,span(s,n)===span(input.bodies.accepted_fourteen,n));
const rebuilt=input.prelude+input.copied_helpers.map(n=>span(input.bodies.accepted_fourteen,n)).join("\n")+"\n"+input.theorem+"#print axioms physical_matched_growing_offset\nend "+input.module+"\n";
ck("whole source reconstruction",rebuilt===s);
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("fixed options "+opt,s.includes("set_option "+opt)&&a.includes("set_option "+opt));
ck("explicit complete interior room",d.domain.includes("(hRoom : 0<i ∧ i<L)"));
ck("exact regular offset range",d.domain.includes("(hOffset : 1≤c ∧ c≤8)"));
ck("same actual previous coefficient",d.domain.includes("(hPrevious : q (i-1)=base+9*h)"));
ck("same actual matched low/reflected carries",d.domain.includes("(hLow : carry q i=h)")&&d.domain.includes("(hBackPrevious : backCarry q L (i-1)=h)"));
ck("actual growing output point",d.domain.includes("(hNext : nextColumns q L i=base+c)")&&d.domain.includes("(hGrow : carry q L=1)"));
ck("no extra base range or branch premise",d.groups.map(g=>g.names[0]).join(",")==="q,L,hq,hRoom,hGrow,hPrevious,hLow,hBackPrevious,hNext,hOffset");
ck("actual balance derived before scalar reuse",s.includes("have hBalance : q i+backCarry q L i=c+10*carry q (i+1) := by omega"));
ck("actual reflected recurrence supplied",s.includes("have hBack := back_equation q L i hq hRoom.2"));
ck("actual lower recurrence is definitional",s.includes("have hLowRec : carry q (i+1)=(q i+carry q i)/10 := rfl"));
ck("all scalar bounds from admissibility",s.includes("(hq.2.2.1 i hRoom.2) hLowBit hInnerBit hOffset.1 hOffset.2"));
ck("no hidden recurrence or actual196 conclusion",!d.result.includes("orbit")&&!d.result.includes("∀"));
ck("no proof holes/custom axioms",!/(^|\n)\s*(axiom|opaque)\s|\b(sorry|admit|native_decide|unsafe)\b/.test(s));
const rows=[];
for(let base=0;base<=18;base++)for(let h=0;h<=1;h++)for(let c=1;c<=8;c++)for(let q=0;q<=18;q++)for(let inner=0;inner<=1;inner++){
 const previous=base+9*h;if(previous>18)continue;
 const back=Math.floor((q+inner)/10),previousBack=Math.floor((previous+back)/10),lowNext=Math.floor((q+h)/10);
 if(previousBack!==h)continue;
 const output=q+h+previous+back-10*(lowNext+previousBack);
 if(output!==base+c)continue;
 if(q!==c+9*back||lowNext!==back)throw Error("matched offset counterexample");
 rows.push({base,h,c,previous,q,inner,back,lowNext,output});
}
ck("transport DATA nonvacuous",rows.length>0,{rows:rows.length});
ck("all eight offsets retained",new Set(rows.map(x=>x.c)).size===8);
ck("both matched carry states retained",new Set(rows.map(x=>x.h)).size===2);
ck("both outgoing carries retained",new Set(rows.map(x=>x.back)).size===2);
const examples=[...new Map(rows.map(x=>[x.c+","+x.back,x])).values()];
const findings=[
"The public endpoint transports an existing accepted scalar helper to one actual growing row at an arbitrary interior index.",
"All three private helper declarations are whole literal copies of accepted FourteenAdvance source d1675dc3.",
"The previous coefficient and its matched lower/reflected carries are explicit; no equality is inferred from coefficient shape alone.",
"The actual growing equation and ordinary column equation cancel the matched previous carry to derive q_i+back_i=c+10*low_next.",
"The scalar helper receives actual lower/reflected recurrences and admissibility-derived bounds.",
"The offset interval1..8 is explicit and unchanged; zero/nine offset boundaries are outside this endpoint.",
"No restriction on base is added beyond what the actual row hypotheses already imply.",
"The conclusion retains the actual outgoing reflected carry and proves equality with the next lower carry.",
"Local arithmetic corroboration checks all offsets and both outgoing carry branches; no globally realized orbit is claimed.",
"Using base3 or6 with next output9 is an instantiation, not a supplied recurrence theorem.",
"No native compilation, official replay, audit acceptance, host action or ref mutation was performed."
];
return JSON.stringify({schema:"p196-matched-offset-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings_count:findings.length,results:checks,findings,source:pin(s),audit:pin(a),input_pins:input.pins,scalar_transport_states:rows.length,examples,limitations:input.limitations},null,2)+"\n";
