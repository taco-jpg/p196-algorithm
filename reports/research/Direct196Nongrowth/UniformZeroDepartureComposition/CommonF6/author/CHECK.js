"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
function span(source,name){const i=source.indexOf("private theorem "+name);if(i<0)throw Error(name);const t=source.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
for(const [k,s] of Object.entries(input.bodies))ck("complete body "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,d=P.decl(s,"theorem "+input.endpoint),e=P.decl(a,"example");
ck("full30 public domain",d.names.length===30,d.names);
ck("complete literal audit domain",P.compact(d.domain)===P.compact(e.domain));
ck("complete literal audit result",P.compact(d.result)===P.compact(e.result));
ck("complete audit application",P.compact(e.body)===P.compact("by exact "+input.module+"."+input.endpoint+" "+d.names.join(" ")));
ck("single public endpoint",(s.match(/^theorem /gm)||[]).length===1);
ck("single full audit",(a.match(/^example /gm)||[]).length===1);
ck("Foundation-only imports",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("audit target import",(a.match(/^import .+$/gm)||[]).join("\n")==="import "+input.module);
for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 ck("literal option "+o,s.includes("set_option "+o)&&a.includes("set_option "+o));
for(const n of input.copied_helpers)ck("entire literal helper "+n,span(s,n)===span(input.bodies.common,n));
ck("no proof holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
ck("source axiom query",s.includes("#print axioms "+input.endpoint));
ck("audit axiom query",a.includes("#print axioms "+input.module+"."+input.endpoint));
ck("derived actual g bound",d.body.includes("low_bit m N 6 hm")&&d.body.includes("simpa only [hMLow6] using h"));
ck("derived previous reflected carry",d.body.includes("six_profile_back_five g (backCarry m N 5) (backCarry m N 6)"));
for(const n of ["hMK","hKJ","hJC","hCB"])ck("same column-six map "+n,d.domain.includes("("+n+" : nextColumns"));
ck("no M reflected carry domain premise",!d.domain.includes("backCarry m"));
ck("no B clock or B lower carry premise",!d.domain.includes("carry b (N+1)")&&!d.domain.includes("carry b 6"));
ck("no upstream or later-row domain premise",!/\b(?:x|w|v|s|f|a|e)\s*:\s*Nat\s*→/.test(d.domain));
ck("both M9 correlations retained",d.result.includes("backCarry m N 7=0")&&d.result.includes("backCarry m N 7=1")&&d.result.includes("m 6=9 ∧ g=1"));
ck("all four cases retained",[0,3,9,12].every(v=>d.result.includes("m 6="+v)));
ck("explicit index normalization",s.includes("simp only [Nat.reduceAdd] at hKRelation hJRelation hCRelation"));
const dataInput={schema:"P196-forward-F6-actual-column-six-input-v1",hash_helper:input.hash_helper,
 contexts:{foundation:input.bodies.foundation,common25_source:input.bodies.common},
 context_pins:{foundation:pin(input.bodies.foundation),common25_source:pin(input.bodies.common)},
 specification:input.data_specification};
ck("exact data input reconstruction",JSON.stringify(pin(JSON.stringify(dataInput,null,2)+"\n"))===JSON.stringify(input.data_input_pin));
const data=new Function("input",input.bodies.data_program)(dataInput);
ck("entire DATA report reproduction",JSON.stringify(data,null,2)+"\n"===input.bodies.data_report);
ck("actual forward g0 set",JSON.stringify(data.by_g[0].m_set)==="[0,3,12]");
ck("actual forward g1 set",JSON.stringify(data.by_g[1].m_set)==="[0,3,9,12]");
ck("all eighty actual tuples retained",data.by_g[0].count===30&&data.by_g[1].count===50);
let corner=0;
for(let k=0;k<=9;k++)for(let bk=0;bk<=1;bk++)for(let bj=0;bj<=1;bj++)for(let bc=0;bc<=1;bc++){
 const lk=Math.floor((k+1)/10),j=2*k+1+bk-10*lk;if(j<9)continue;
 const lj=Math.floor(j/10),c=2*j+bj-10*(lj+1);if(c<0||c>9)continue;
 const lc=Math.floor((c+1)/10),b=2*c+1+bc-10*lc;if(b<9)continue;
 ck("relaxed K/J/C/B analytic corner "+corner,[4,5,6,9].includes(k),{k,j,c,b,bk,bj,bc});corner++;
}
let window=0;
for(let q=0;q<=18;q++)for(let g=0;g<=1;g++)for(let inner=0;inner<=1;inner++){
 const lo=Math.floor((q+g)/10),back=Math.floor((q+inner)/10),out=q+6+back-10*lo;
 if(![4,5,6,9].includes(out))continue;
 const ok=(q===0&&out===6&&back===0&&lo===0)||(q===3&&out===9&&back===0&&lo===0)||
 (q===9&&g===1&&lo===1&&((back===0&&out===5&&inner===0)||(back===1&&out===6&&inner===1)))||
 (q===12&&out===9&&back===1&&lo===1);
 ck("exact M window "+window,ok,{q,g,inner,lo,back,out});window++;
}
const findings=[
 "The public domain has exactly thirty inputs and the audit expands the complete result.",
 "All eight reused private helper declarations are byte-identical to the frozen common25 source.",
 "K/J/C lower carries 1/0/1 and reflected carries 0/1/0, with B reflected carry 1, give K6 in {4,5,6,9}.",
 "The actual M5=6+9g and lower carry g imply reflected carry at five equals g.",
 "The actual growth balance reduces to K6+10*Mlow7=M6+6+Mback6.",
 "The small, nine, and large M windows yield the four stated correlated cases.",
 "The exceptional M6=9 case requires g=1 and retains both reflected carry modes.",
 "No M-back6 premise, earlier X/W/V/S profile, or future F/A/E/D equation is introduced.",
 "B admissibility and its reflected carry are used only for its coefficient lower bound.",
 "The standalone eighty-row DATA corroboration is reproduced exactly from complete frozen inputs.",
 "The supplemental helper tests cover their weaker local arithmetic hypotheses.",
 "No selected index, actual196 realization, global recurrence, or native acceptance is claimed.",
 "The original source and expanded audit remain source-only pending independent/native verification."
];
return {schema:"P196-forward-F6-source-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",
 module:input.module,endpoint:input.endpoint,source:pin(s),audit:pin(a),input_pins:input.pins,
 checks,check_count:checks.length,findings,finding_count:findings.length,
 supplemental:{relaxed_corner_rows:corner,M_window_rows:window,forward_rows:80,data_check_count:data.check_count},
 native:{compile:false,replay:false,audit:false}};
