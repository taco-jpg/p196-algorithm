"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact,prop,spine};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];function ck(n,p,d=null){checks.push({name:n,pass:!!p,detail:d});if(!p)throw Error(n);}
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd();}
for(const[k,s]of Object.entries(input.bodies))ck("complete body pin "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,m=JSON.parse(input.bodies.metadata),f=input.bodies.foundation,parent=input.bodies.helper_source;
const d=P.decl(s,"theorem physical_forward_seventh_one_two"),e=P.decl(a,"example");
ck("literal full24 arity",d.names.length===24,d.names);
ck("all24 argument names retained",JSON.stringify(d.names)===JSON.stringify(input.expected_names));
ck("all grouped domain binders retained",JSON.stringify(d.groups.map(g=>[g.names,P.compact(g.type)]))===JSON.stringify(input.expected_groups.map(g=>[g.names,P.compact(g.type)])));
ck("full literal audit domain",P.compact(d.domain)===P.compact(e.domain));
ck("full literal audit conclusion",P.compact(d.result)===P.compact(e.result));
ck("complete audit application",P.compact(e.body)===P.compact("physical_forward_seventh_one_two "+d.names.join(" ")));
ck("one public theorem",(s.match(/^theorem /gm)||[]).length===1);
ck("one full audit example",(a.match(/^example\b/gm)||[]).length===1);
ck("full1 axiom query",a.includes("#print axioms "+input.module+".physical_forward_seventh_one_two"));
ck("exact namespace",s.includes("namespace "+input.module)&&s.endsWith("end "+input.module+"\n"));
ck("Foundation-only import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("audit imports only current module",a.match(/^import .+$/gm).join("\n")==="import "+input.module);
ck("all lexical namespaces explicit",s.includes(input.open_line)&&a.includes(input.open_line));
for(const n of ["DecimalDigits","FoldedDecimal","Lychrel196","OverflowCarryNormalization","CarryHistory","DecimalZeroGap"])ck("namespace exists in exact Foundation "+n,f.includes("namespace "+n));
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("source option "+opt,s.includes("set_option "+opt));
ck("no source holes/custom axioms/native tactic",!/(^|\n)\s*(axiom|opaque)\s|\b(sorry|admit|native_decide|unsafe|implemented_by)\b/.test(s));
for(const x of m.copied_private_helpers){
 ck("entire reused helper "+x.name,span(s,x.name)===span(parent,x.name));
 ck("declared helper pin "+x.name,JSON.stringify(pin(span(s,x.name)))===JSON.stringify(x.pin));
}
for(const n of ["column_equation","back_column_equation","carry_bounded","output_bounded","folded_emission_overflow"])ck("exact public Foundation supplier "+n,new RegExp("(?:theorem|def) "+n+"\\b").test(f));
ck("metadata full24/full1",m.full_arguments===24&&m.full_endpoints===1);
ck("metadata source/audit pins",JSON.stringify(m.source)===JSON.stringify(pin(s))&&JSON.stringify(m.audit)===JSON.stringify(pin(a)));
ck("metadata complete result",P.compact(m.statement)===P.compact(d.result));
ck("source status uncompiled",m.status==="SOURCE_ONLY_UNCOMPILED"&&s.includes("SOURCE_ONLY_UNCOMPILED"));
const author=JSON.parse(input.bodies.author_inputs);
ck("author complete Foundation body exact",author.foundationSource===f);
ck("author complete helper context exact",author.helperSource===parent);
const rebuilt=new Function("input",input.bodies.builder)(author);
ck("exact whole source builder reproduction",rebuilt.source===s);
ck("exact whole audit builder reproduction",rebuilt.audit===a);
ck("exact whole metadata builder reproduction",JSON.stringify(rebuilt.metadata,null,2)+"\n"===input.bodies.metadata);
const guards=d.groups.find(g=>g.names[0]==="hBranch").type;
ck("explicit disjoint F15/F6 guard",P.compact(guards)===P.compact("(f 5=15 ∧ b 6=0) ∨ (f 5=6 ∧ b 6=9 ∧ backCarry b P 6=1)"));
ck("no imported zero-zero assumption",!d.domain.includes("b 6=13")&&!d.domain.includes("f 6=7"));
ck("no hidden E-low6 input",!d.groups.some(g=>g.type.replace(/\s/g,"")==="carrye6=0"));
ck("no hidden E-back6 input",!d.groups.some(g=>g.type.replace(/\s/g,"")==="backCarrye(P+2)6=1"));
ck("only current column maps required",d.groups.filter(g=>/^h(BF|FA|AE|ED)$/.test(g.names[0])).every(g=>!g.type.includes("∀")));
ck("D admissibility is not added",!d.groups.some(g=>/Admissible.*\bd\b/.test(g.type)));
ck("actual widths retain same B/F then two growth widths",d.groups.find(g=>g.names[0]==="hf").type==="Admissible P f"&&d.groups.find(g=>g.names[0]==="ha").type==="Admissible (P+1) a"&&d.groups.find(g=>g.names[0]==="he").type==="Admissible (P+2) e");
for(const t of ["have hBC := small_column_carries b P 5","have hAC := large_column_carries a (P+1) 5","have hEC4 := small_column_carries e (P+2) 4","have hELow6 : carry e 6=0","have hEBack5 : backCarry e (P+2) 5=1","have hEDifference : e 6=d 6+10"])ck("actual derivation span "+t,s.includes(t));
for(const t of ["rw [hBF] at hBFRelation","rw [hFA] at hFARelation","rw [hAE] at hAERelation","rw [hED] at hEDRelation"])ck("same actual map rewrite "+t,s.includes(t));
ck("final tuple preserves both complete branches",s.includes("hEBack5,hE6C.2,hModes"));
const resultTree=P.prop(d.result),auditTree=P.prop(e.result),guardTree=P.prop(guards);
function value(t,z){
 let x=t.trim().replace(/backCarry\s+([bfae])\s+(?:\(P\+2\)|\(P\+1\)|P)\s+(\d+)/g,(_,q,i)=>String(z[q].back[Number(i)]));
 x=x.replace(/carry\s+([bfae])\s+(\d+)/g,(_,q,i)=>String(z[q].low[Number(i)]));
 x=x.replace(/\b([bfaed])\s+(\d+)/g,(_,q,i)=>String(z[q].q[Number(i)]));
 x=x.replace(/\s/g,"");
 if(!/^\d+(?:\+\d+)*$/.test(x))throw Error("unsupported exact arithmetic "+t+" => "+x);
 return x.split("+").reduce((a,b)=>a+Number(b),0);
}
function holds(t,z){
 if(t.kind==="and")return holds(t.left,z)&&holds(t.right,z);
 if(t.kind==="or")return holds(t.left,z)||holds(t.right,z);
 if(t.kind!=="atom")throw Error("unexpected proposition "+t.kind);
 const op=t.raw.includes("≤")?"≤":"=",p=t.raw.split(op);if(p.length!==2)throw Error("unexpected atom "+t.raw);
 return op==="≤"?value(p[0],z)<=value(p[1],z):value(p[0],z)===value(p[1],z);
}
const states=[],counterexamples=[],profiles=new Map();
const allBits=Array.from({length:256},(_,n)=>Array.from({length:8},(_,i)=>(n>>i)&1));
function row(q,low,back){return{q,low,back};}
for(const branch of ["F15","F6"])for(let b5=0;b5<=8;b5++)for(const bits of allBits){
 const [bl5,fl5,al5,el4,bb7,fb7,ab7,eb7]=bits,b6=branch==="F15"?0:9,f5=branch==="F15"?15:6;
 const bl6=Math.floor((b5+bl5)/10),bl7=Math.floor((b6+bl6)/10),bb6=Math.floor((b6+bb7)/10),bb5=Math.floor((b5+bb6)/10);
 if(branch==="F6"&&bb6!==1)continue;
 const f6=2*b6+bl6+bb7-10*(bl7+bb6);
 if(f6<0||f6>18)continue;
 const fl6=Math.floor((f5+fl5)/10),fl7=Math.floor((f6+fl6)/10),fb6=Math.floor((f6+fb7)/10),fb5=Math.floor((f5+fb6)/10);
 const a6=f6+fl6+f5+fb6-10*(fl7+fb5);
 if(a6<0||a6>18)continue;
 const al6=Math.floor((14+al5)/10),al7=Math.floor((a6+al6)/10),ab6=Math.floor((a6+ab7)/10),ab5=Math.floor((14+ab6)/10);
 const e6=a6+al6+14+ab6-10*(al7+ab5);
 if(e6<0||e6>18)continue;
 const el5=Math.floor((4+el4)/10),el6=Math.floor((9+el5)/10),el7=Math.floor((e6+el6)/10),eb6=Math.floor((e6+eb7)/10),eb5=Math.floor((9+eb6)/10),eb4=Math.floor((4+eb5)/10);
 const d6=e6+el6+9+eb6-10*(el7+eb5);
 if(d6<0||d6>18)continue;
 const z={branch,b:row({5:b5,6:b6},{5:bl5,6:bl6,7:bl7},{5:bb5,6:bb6,7:bb7}),f:row({5:f5,6:f6},{5:fl5,6:fl6,7:fl7},{5:fb5,6:fb6,7:fb7}),a:row({5:14,6:a6},{5:al5,6:al6,7:al7},{5:ab5,6:ab6,7:ab7}),e:row({4:4,5:9,6:e6},{4:el4,5:el5,6:el6,7:el7},{4:eb4,5:eb5,6:eb6,7:eb7}),d:row({6:d6},{},{})};
 if(!holds(guardTree,z)||!holds(resultTree,z)||!holds(auditTree,z))counterexamples.push(z);
 const key=JSON.stringify([branch,b6,f6,a6,e6,d6,bb6,bb7,fb6,fb7,ab6,ab7,eb5,eb6,eb7]);
 if(!profiles.has(key))profiles.set(key,{count:0,example:z});profiles.get(key).count++;
 states.push(z);
}
ck("independent local balance count",states.length===3456,{F15:states.filter(x=>x.branch==="F15").length,F6:states.filter(x=>x.branch==="F6").length});
ck("every local state satisfies complete source and audit",counterexamples.length===0,{states:states.length,counterexamples});
ck("both E6 alternatives retained",JSON.stringify([...new Set(states.map(x=>x.e.q[6]))].sort())==="[11,12]");
ck("both D6 alternatives retained",JSON.stringify([...new Set(states.map(x=>x.d.q[6]))].sort())==="[1,2]");
ck("F15 branch keeps both F6 values",JSON.stringify([...new Set(states.filter(x=>x.branch==="F15").map(x=>x.f.q[6]))].sort())==="[0,1]");
ck("F6 branch keeps both reflected F6 bits",JSON.stringify([...new Set(states.filter(x=>x.branch==="F6").map(x=>x.f.back[6]))].sort())==="[0,1]");
const zero={b:row({5:2,6:13},{6:0,7:1},{6:1,7:1}),f:row({5:6,6:7},{6:0,7:0},{5:0,6:0,7:0}),a:row({5:14,6:13},{6:1,7:1},{5:1,6:1,7:0}),e:row({4:4,5:9,6:9},{5:0,6:0,7:0},{5:1,6:1,7:1}),d:row({6:9},{},{})};
ck("zero-zero comparison correctly outside explicit branch",!holds(guardTree,zero));
ck("no accidental one-two conclusion on zero-zero comparison",!holds(resultTree,zero));
const findings=[
"The single public endpoint and literal imported audit retain all24 arguments and every stated conclusion.",
"The only import is the exact accepted Foundation; all ten entire private helper bodies match the reviewed eccf source.",
"Both row-width growth offsets and all four actual column6 maps remain explicit.",
"B5<=8 derives lowerB6=0 without an extra carry premise.",
"The F15/B6=0 branch yields F6=backB7<=1, then A6=F6+6 and E6=F6+11.",
"The F6/B6=9/backB6=1 branch yields F6=9, A6=15+backF6 and E6=11+backF6.",
"E4=4 and E5=9 derive lowerE6=0 internally.",
"E6=11/12 forces reflectedE6=1; E5=9 then forces reflectedE5=1.",
"The actual growing E-to-D equation gives E6=D6+10 and D6=1/2.",
"Both complete branch correlations survive in the final result, including both free reflected F6 bits.",
"The independent arithmetic evaluator reconstructs3456 local carry assignments from linear column balances and evaluates the complete source and audit propositions.",
"These local assignments are an overapproximation, not globally realized admissible rows or196 orbit occurrences.",
"The B6=13/F6=7 zero-zero frame is explicitly outside the theorem guard and is not excluded.",
"D admissibility and a global pointwise row relation are unnecessary for the stated point conclusion and are not silently added.",
"The builder reproduces all original source/audit/metadata bytes exactly; this corroborates custody rather than replacing independent review.",
"Source-only review does not certify elaboration performance or native acceptance; numeral reduction in omega remains part of pending compilation."
];
const report={schema:"p196-independent-source-review-v1",reviewer:"direct196_frontier",status:"PASS_SOURCE_API_MATHEMATICS_UNCOMPILED",checks:checks.length,findings_count:findings.length,results:checks,findings,subject:{module:input.module,endpoint:m.endpoint,arity:24,source:pin(s),audit:pin(a)},complete_input_pins:input.pins,reused_authorities:input.authorities,independent_linear_balance:{assignments:states.length,branch_counts:{F15:states.filter(x=>x.branch==="F15").length,F6:states.filter(x=>x.branch==="F6").length},counterexamples:counterexamples.length,profiles:[...profiles.values()]},excluded_comparison:zero,qualifications:["No source/audit mutation.","No native, host, provider-original, ref or main action.","No claim that the explicit guard exhausts actual current-six branches."]};
return JSON.stringify(report,null,2)+"\n";
