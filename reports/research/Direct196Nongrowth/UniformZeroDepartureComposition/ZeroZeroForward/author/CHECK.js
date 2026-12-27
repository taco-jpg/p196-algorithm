"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
for(const [k,s]of Object.entries(input.bodies))ck("complete input "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,prior=input.bodies.common30;
const footer="#print axioms physical_zero_one_zero_one_forward_cases\nend "+input.module+"\n";
ck("old exact footer",prior.endsWith(footer));
const prefix=prior.slice(0,-footer.length);
const rebuilt=prefix+input.fragments.helper_fragment+"\n"+input.fragments.header+input.fragments.body_a+input.fragments.body_b+
 "#print axioms physical_zero_one_zero_one_forward_cases\n#print axioms physical_zero_zero_nine_block\nend "+input.module+"\n";
ck("whole source reconstruction",rebuilt===s);
ck("common30 complete literal prefix",s.startsWith(prefix));
ck("whole inverse",s.slice(0,prefix.length)+footer===prior);
const ds=input.endpoints.map(n=>P.decl(s,"theorem "+n));
const chunks=a.split(/\n(?=example )/).filter(c=>c.startsWith("example "));
ck("exactly two public endpoints",(s.match(/^theorem /gm)||[]).length===2);
ck("two expanded examples",chunks.length===2);
for(let i=0;i<2;i++){
 const d=ds[i],e=P.decl(chunks[i],"example");
 ck("full arity "+i,d.names.length===input.arities[i],d.names);
 ck("literal audit domain "+i,P.compact(d.domain)===P.compact(e.domain));
 ck("literal audit result "+i,P.compact(d.result)===P.compact(e.result));
 ck("whole audit application "+i,P.compact(e.body)===P.compact("by exact "+input.module+"."+input.endpoints[i]+" "+d.names.join(" ")));
 ck("source axiom query "+i,s.includes("#print axioms "+input.endpoints[i]));
 ck("audit axiom query "+i,a.includes("#print axioms "+input.module+"."+input.endpoints[i]));
}
ck("unchanged common30 header",P.decl(prior,"theorem "+input.endpoints[0]).header===ds[0].header);
const auditRebuilt="import "+input.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\n\n"+
 ds.map((d,i)=>"example "+d.domain+" :\n    "+d.result+" := by\n  exact "+input.module+"."+input.endpoints[i]+" "+d.names.join(" ")+"\n").join("\n")+
 input.endpoints.map(n=>"\n#print axioms "+input.module+"."+n).join("")+"\n";
ck("whole expanded audit reconstruction",auditRebuilt===a);
ck("Foundation-only import",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 ck("unchanged option "+opt,s.includes("set_option "+opt)&&a.includes("set_option "+opt));
for(const n of input.new_literal_copies)ck("entire literal helper "+n,span(s,n)===span(input.bodies.common25,n));
const review=JSON.parse(input.bodies.common30_review);
ck("reuse independent270+10",review.passed===270&&review.findings===10&&review.pins.source===pin(prior).git_blob);
ck("no holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
const d=ds[1];
for(const term of ["(hRoom : 8 < N)","(hM5 : m 5=6+9*g)","(hMLow6 : carry m 6=g)","(hF5 : f 5=6)","(hA5 : a 5=14)","(hEBack6 : backCarry e (N+3) 6=1)","(hM6 : m 6=0)","(hM7 : m 7=0)"])
 ck("exact domain "+term,d.domain.includes(term));
ck("no M reflected premise",!d.domain.includes("backCarry m"));
ck("no upstream functions",!/\b(?:x|w|v|s)\s*:\s*Nat\s*→/.test(d.domain));
for(const n of ["hMK","hKJ","hJC","hCB","hBF","hFA","hAE"])ck("actual map "+n,d.domain.includes("("+n+" : ∀ i,"));
ck("derived F lower carry",d.body.includes("(five_lower_carries f (N+1) hf"));
ck("derived A lower carry",d.body.includes("(five_lower_carries a (N+2) ha"));
ck("complete common30 call",d.body.includes("physical_zero_one_zero_one_forward_cases\n    m k j c b N g"));
for(const term of ["backCarry k (N+1) 8=1","(m 8=9 ∨ m 8=18)","9 ≤ m 8","f 8=0"])
 ck("retained conclusion "+term,d.result.includes(term));

const dataInput={schema:"generalized-zero-zero-forward-block-input-v1",hash_helper:input.hash_helper,
 contexts:{foundation:input.bodies.foundation,source:s,audit:a},
 context_pins:{foundation:pin(input.bodies.foundation),source:pin(s),audit:pin(a)},specification:input.data_specification};
ck("complete DATA input reconstruction",JSON.stringify(pin(JSON.stringify(dataInput,null,2)+"\n"))===JSON.stringify(input.data_input_pin));
const data=new Function("input",input.bodies.data_program)(dataInput);
ck("whole generalized DATA report",JSON.stringify(data,null,2)+"\n"===input.bodies.data_report);
for(const r of data.reports){
 ck("nonvacuous g="+r.g,r.counts.six===112&&r.counts.seven===8&&r.counts.eight===12,r.counts);
 ck("both M8 alternatives g="+r.g,JSON.stringify(r.m8_set)==="[9,18]");
 const modes=[...new Set(r.rows8.map(x=>x.q[0]+":"+x.back9[0]))].sort();
 ck("all M8 inner modes g="+r.g,JSON.stringify(modes)===JSON.stringify(["18:0","18:1","9:0"]),modes);
}
let smallLarge=0,five=0,zeroNine=0,nine=0;
for(let q=0;q<=18;q++)for(let lo=0;lo<=1;lo++)for(let inner=0;inner<=1;inner++){
 const nextLow=Math.floor((q+lo)/10),back=Math.floor((q+inner)/10);
 if(q<=8){ck("small column "+smallLarge,nextLow===0&&back===0,{q,lo,inner});smallLarge++;}
 if(q>=10){ck("large column "+smallLarge,nextLow===1&&back===1,{q,lo,inner});smallLarge++;}
}
for(let q=0;q<=18;q++)for(let lo=0;lo<=1;lo++)
 if(q<=8||q>=10){ck("fifth low "+five,Math.floor((q+lo)/10)===(q<=8?0:1),{q,lo});five++;}
for(let fi=0;fi<=1;fi++)for(let ai=0;ai<=1;ai++)for(let ei=0;ei<=1;ei++){
 const fb=Math.floor((6+fi)/10),aa=6+6+fb-10*Math.floor((6+fb)/10);
 const ab=Math.floor((aa+ai)/10),ee=aa+1+14+ab-10*(Math.floor((aa+1)/10)+Math.floor((14+ab)/10));
 ck("F6 six contradiction "+fi+ai+ei,aa===12&&ee===8&&Math.floor((ee+ei)/10)===0,{aa,ee,fi,ai,ei});
}
for(let q=0;q<=18;q++)for(let inner=0;inner<=1;inner++){
 const lo=Math.floor(q/10),back=Math.floor((q+inner)/10);
 if(9+10*lo===q+back){ck("zero-to-nine "+zeroNine,[9,18].includes(q),{q,inner,lo,back});zeroNine++;}
}
for(let lo=0;lo<=1;lo++)for(let inner=0;inner<=1;inner++){
 if(Math.floor((9+inner)/10)!==1)continue;
 const lowNext=Math.floor((9+lo)/10),next=18+lo+inner-10*(lowNext+1);
 ck("nine propagation "+nine,next===(lo===0?9:0)&&lowNext===lo&&inner===1,{lo,inner,next,lowNext});nine++;
}
const findings=[
 "Complete common30 source prefix and its independent270+10 review are retained.",
 "The new endpoint has exactly48 inputs and a complete literal audit.",
 "M5=6+9g and actual lower carry g cover both M5 profiles.",
 "M6=M7=0 refers to the same actual M.",
 "No earlier X/W/V/S premise or selected-index hypothesis is added.",
 "F5=6, A5=14 and E-back6=1 are explicit future guards.",
 "The F/A lower carries at6 are derived internally from their fifth coefficients.",
 "F6=6 would force A6=12 and E6=8, contradicting actual E-back6=1.",
 "Column7 maps force K/J/C/B7=0/1/4/9 and all four back8 carries1.",
 "M growth bounds K8 by10; the actual J reflected carry excludes K8=10.",
 "K8=9 leaves both M8=9 and18, without selecting an unproved branch.",
 "The complete nine block retains lower9=0001, back9=1111 and F8=0.",
 "Both g values retain both M8 alternatives and both M18 inner bits in local DATA.",
 "Whole source and audit reconstruct from complete frozen fragments.",
 "Original group0-only DATA remains separate from the generalized DATA.",
 "The actual caller must derive E-back6=1 from its retained current-row history.",
 "No actual196 occurrence or unconditional tail recurrence is claimed.",
 "Compile, official replay and native audit remain pending."
];
return {schema:"generalized-zero-zero-block-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,
 source:pin(s),audit:pin(a),reused_common30_review:pin(input.bodies.common30_review),input_pins:input.pins,
 checks,check_count:checks.length,findings,finding_count:findings.length,
 supplemental:{small_large_columns:smallLarge,fifth_lower_cases:five,F6_six_contradictions:8,zero_nine_windows:zeroNine,nine_propagations:nine,complete_forward_data_checks:data.check_count},
 native:{compile:false,replay:false,audit:false}};
