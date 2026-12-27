"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.parser+";return{decl,compact,prop,spine};")();
const checks=[];function ck(n,p,d=null){checks.push({name:n,pass:!!p,detail:d});if(!p)throw Error(n);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,s]of Object.entries(input.bodies))ck("complete "+k,eq(pin(s),input.pins[k]));
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
const c=input.construction;
const source=c.prelude+Object.values(c.copies).join("\n")+c.lemmas+"\n"+c.header+" := "+c.body+"\n#print axioms "+input.endpoint+"\nend "+input.namespace+"\n";
ck("whole source assembly",source===input.bodies.source);
ck("whole source pin",eq(pin(source),input.expected_source));
const d=P.decl(source,input.endpoint),old=P.decl(input.bodies.short,"physical_zero_departure_short_exit");
ck("full74 public arguments",d.names.length===74&&eq(d.names,input.arguments));
ck("entire71 domain literal prefix",d.domain.startsWith(old.domain));
ck("only3 extra arguments",eq(d.names.slice(71),["d","hEGrow","hED"]));
ck("exact71 argument call",source.includes("OlderThirdZeroDepartureShortWindow.physical_zero_departure_short_exit "+old.names.join(" ")));
ck("no new actual room or zero premise",!d.domain.slice(old.domain.length).includes("hRoom")&&!d.domain.slice(old.domain.length).includes("f 9"));
ck("whole71 conclusion retained",P.compact(P.spine(P.prop(d.result))[0].raw)===P.compact(old.result));
const audit="import "+input.module+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen "+input.namespace+"\n\nexample\n    "+d.domain+" :\n    "+d.result+" := by\n  exact "+input.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+input.endpoint+"\n";
ck("whole literal audit",audit===input.bodies.audit);ck("audit pin",eq(pin(audit),input.expected_audit));
const ad=P.decl(audit.replace("\nexample\n","\ntheorem imported_audit\n"),"imported_audit");
ck("full audit domain",P.compact(ad.domain)===P.compact(d.domain));ck("full audit result",P.compact(ad.result)===P.compact(d.result));
for(const n of["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit"])ck("literal reviewed helper "+n,span(source,n)===span(input.bodies.future,n));
ck("literal accepted growth identity",span(source,"growth_identity")===span(input.bodies.fourteen,"growth_identity"));
ck("exact2 imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),input.imports));
ck("single public endpoint",(source.match(/^theorem /gm)||[]).length===1);
ck("holes and custom axioms absent",!/(^|\s)(sorry|admit|axiom|unsafe)\b|native_decide|simp_all/.test(source));
for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("unchanged option "+opt,source.includes("set_option "+opt));
const base=P.spine(P.prop(P.decl(input.bodies.future,"physical_zero_zero_nine_block").result));
const future=P.spine(P.prop(P.decl(input.bodies.future,"physical_zero_zero_future_frame").result));
for(const[n,[from,i,last,t]]of Object.entries(c.projections)){
 const a=from==="hBase"?base:future;
 ck("whole field "+n,P.compact(a[i].raw)===P.compact(t),{index:i,type:t});
 ck("typed projection "+n,source.includes("have "+n+" : "+t+" := "+from+".2".repeat(i)+(i===last?"":".1")));
}
ck("same exit witness retained in whole old result",source.includes("obtain ⟨q,hqUpper,hq⟩ := hOld.2.2.2.2"));
ck("exit lower-value field6",source.includes("using hq.2.2.2.2.2.2.1"));
ck("exit equation field8",source.includes("using hq.2.2.2.2.2.2.2.2.1"));
ck("exit zero-prefix field3",source.includes("hq.2.2.2.1 9"));
ck("all closed numeral atoms normalized",source.includes("at ek ej ec lk lj lc bk bj bc")&&source.includes("at l8 l9 b8 b9"));
ck("no graph or finite model search in proof",!source.includes("graph")&&!source.includes("WindowStep")&&!source.includes("1040"));
const cells=[];for(let q=0;q<=18;q++)for(let l=0;l<=1;l++)for(let v=0;v<=1;v++){const u=Math.floor((q+l)/10),b=Math.floor((q+v)/10);cells.push({q,l,v,u,b,n:2*q+l+v-10*(u+b)});}
const cut=cells.filter(a=>a.l===0&&a.b===1),tail=[];
for(const k of cut)for(const j of cut)if(k.n===j.q)for(const c of cut)if(j.n===c.q&&c.n>=10){
 const row={K:k.q,J:j.q,C:c.q,B:c.n,Kinner:k.v,Jinner:j.v,Cinner:c.v};
 tail.push(row);ck("positive tail "+tail.length,k.q===18&&j.q===17&&c.q===15&&(c.n===10||c.n===11),row);
}
ck("both positive B exits retained",tail.length===2&&new Set(tail.map(x=>x.B)).size===2);
const positive=[];
for(const row of tail)for(let back=0;back<=1;back++){const F=2*row.B+1+back-20;positive.push({...row,BnextBack:back,F});ck("complete positive F alias "+positive.length,1<=F&&F<=4);}
ck("all four F values retained",eq([...new Set(positive.map(x=>x.F))].sort((a,b)=>a-b),[1,2,3,4]));
let localCount=0;
for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let lowBefore=0;lowBefore<=1;lowBefore++)for(let backAfter=0;backAfter<=1;backAfter++){
 const low=Math.floor((a+lowBefore)/10),back=Math.floor((b+backAfter)/10);
 const out=(b+low)%10+(a+back)%10;
 localCount++;if(low!==0||back!==0||out!==a+b)throw Error("small pair identity");
}
ck("universal bounded small-pair arithmetic",localCount===324,{assignments:localCount});
const current=[];
for(let F=0;F<=4;F++){const A=F,E=A,D=E+7;current.push({F9:F,A9:A,E9:E,D9:D});ck("current-word row "+F,7<=D&&D<=11&&D===F+7);}
const meta={schema:"lean-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,namespace:input.namespace,
source:pin(source),audit:pin(audit),imports:input.imports,endpoints:[{name:input.endpoint,arguments:74,argument_names:d.names,full_domain:d.domain,full_result:d.result}],
dependency:input.dependency,native_runs:0,host_executions:0,provider_original_acquisitions:0,ref_changes:0};
const report={schema:"group0-current-tenth-author-review-v1",status:"AUTHOR_SOURCE_DATA_PASS_NATIVE_PENDING",checks,check_count:checks.length,findings:input.findings,finding_count:input.findings.length,
source:pin(source),audit:pin(audit),positive_tail:tail,positive_F:positive,current_tenth:current,small_pair_assignments:localCount,
qualification:"The finite checks substantiate the new scalar steps and source assembly. They are not Lean verification or evidence of actual196 occurrence."};
return{source,audit,metadata:JSON.stringify(meta,null,2)+"\n",proof:input.proof,report:JSON.stringify(report,null,2)+"\n"};
