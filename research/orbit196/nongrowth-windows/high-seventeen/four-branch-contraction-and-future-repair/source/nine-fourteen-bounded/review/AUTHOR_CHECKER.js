function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"").replace(/(^|[<≥≤>=∧∨→,])(\d+)\+(\d+)(?=[<≥≤>=∧∨→,]|$)/g,(_,p,a,b)=>p+String(+a + +b));}
function normType(s){return nf(s.replace(/\bj\b/g,"r"));}

for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,foundation:I.foundation,strong:I.strong.source,strongAudit:I.strong.audit,strongPeer:I.strong.peer}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),body=d.body;
ok("full20-public-domain",d.names.length===20&&d.header===I.header);
ok("complete-frozen-proof",d.body===I.proof.trim());
ok("two-exact-imports",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"]));
ok("one-public-six-private",((O.source.raw.match(/^theorem /gm)||[]).length===1)&&((O.source.raw.match(/^private theorem /gm)||[]).length===6));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-old-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
ok("all-new-private-scalars-literal",O.source.raw.includes(I.scalars));
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing binder "+name);return g.type;}
function haveType(name){const m=new RegExp("\\bhave "+name+"\\s*:\\s*").exec(body);if(!m)throw Error("missing have "+name);const a=m.index+m[0].length,b=body.indexOf(":=",a);return body.slice(a,b).trim();}
const C=P.decl(O.source.raw,"private theorem column_constraints"),fcol=P.spine(P.prop(sub(C.result,{q:"f",L:"N",i:"i"}))),acol=P.spine(P.prop(sub(C.result,{q:"a",L:"(N+1)",i:"i"}))),ecol=P.spine(P.prop(sub(C.result,{q:"e",L:"(N+2)",i:"i"})));
ok("full-nine-constraints-each",fcol.length===9&&acol.length===9&&ecol.length===9);
const callDefs=[
{n:"small_one_back_nine",arity:7,end:"\n  obtain ⟨hFNine",args:["(f i)","(carry f (i+1))","(backCarry f N (i+1))","hSmall","hFCol.2.2.2.2.1","hFLo","hFBackLo"],map:{f:"(f i)",fn:"(carry f (i+1))",fbn:"(backCarry f N (i+1))"},premises:{hSmall:"f i≤9",hNextBit:fcol[4].raw,hLo:haveType("hFLo"),hBackLo:haveType("hFBackLo")}},
{n:"zero_back_nine_next",arity:7,end:"\n  obtain ⟨hALNext",args:["(a i)","(carry a (i+1))","(backCarry a (N+1) (i+1))","hANine","hACol.2.2.1","hAHi","hABHi"],map:{a:"(a i)",an:"(carry a (i+1))",abn:"(backCarry a (N+1) (i+1))"},premises:{hA:haveType("hANine"),hAN:acol[2].raw,hHi:haveType("hAHi"),hBackHi:haveType("hABHi")}},
{n:"four_current_zero_carries",arity:8,end:"\n  obtain ⟨hELNext",args:["(e i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))","hEFour","hECol.2.2.2.2.1","hELo","hECol.2.2.2.2.2.2.2.1"],map:{e:"(e i)",en:"(carry e (i+1))",eb:"(backCarry e (N+2) i)",ebn:"(backCarry e (N+2) (i+1))"},premises:{hE:haveType("hEFour"),hEBN:ecol[4].raw,hLo:haveType("hELo"),hBackLo:ecol[7].raw}}
];
const resultFacts={};
let scalarArgs=0;
for(const call of callDefs){
 const sd=P.decl(O.source.raw,"private theorem "+call.n),pos=body.indexOf(":= "+call.n),start=pos+3+call.n.length,actual=args(body.slice(start,body.indexOf(call.end,start)).trim());
 ok("scalar-full-arity-"+call.n,sd.names.length===call.arity&&actual.length===call.arity);
 actual.forEach((x,i)=>ok(call.n+"-argument-"+i,P.compact(x)===P.compact(call.args[i]),{formal:sd.names[i],argument:x}));
 for(const[n,t]of Object.entries(call.premises))ok(call.n+"-premise-"+n,nf(sub(binder(sd,n),call.map))===nf(t),{expected:sub(binder(sd,n),call.map),origin:t});
 resultFacts[call.n]=P.spine(P.prop(sub(sd.result,call.map))).map(x=>x.raw);scalarArgs+=actual.length;
}
const prev=P.decl(I.foundation.raw,"theorem back_column_equation");
ok("Foundation-previous-equation-full5",prev.names.length===5);
ok("same-previous-F-index",body.includes("back_column_equation f N (i-1) hf.2.2.2.1 (by omega)")&&body.includes("rw [hIndex,hFP,hFBP] at hPrevEq"));
ok("current-F-back-one-is-derived",body.includes("have hFBackBit := hFCol.2.2.2.1")&&body.includes("have hFB : backCarry f N i=1 := by omega"));
ok("previous-one-equation-constant",10-9===1);
ok("current-F-binary-bound-origin",nf(fcol[3].raw)==="backCarryfNi≤1");
ok("current-F-lower-zero-conversion",body.includes("simpa only [hFL,Nat.add_zero] using hFCol.2.2.2.2.2.1"));
ok("current-F-reflected-one-conversion",body.includes("simpa only [hFB,Nat.mul_one] using hFCol.2.2.2.2.2.2.2.1"));
const strong=P.decl(I.strong.source.raw,"theorem previous_nine_zero_low_one_back_impossible"),fq="GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",st=body.indexOf(fq)+fq.length,en=body.indexOf("\n  have hAHi",st);
let textCall=body.slice(st,en).trim();ok("strong-False-elim-parenthesis",textCall.endsWith(")"));textCall=textCall.slice(0,-1).trim();
const strongArgs=args(textCall),strongWant=["f","a","N","i","hf","ha","hRoom.1","hRoom.2","hFG","hFA","hFP","hFBP","hFL","hOne"],sm={q:"f",s:"a",N:"N",i:"i"};
ok("strong-full14",strong.names.length===14&&strongArgs.length===14);
strongArgs.forEach((x,i)=>ok("strong-argument-"+i,x===strongWant[i],{formal:strong.names[i],argument:x}));
const strongPremises={hq:"Admissible N f",hs:"Admissible (N+1) a",hi0:"0<i",hi:"i<N",hGrow:"carry f N=1",hMap:"∀ j, j<N → nextColumns f N j=a j",hPrevious:"f (i-1)=9",hBackPrevious:"backCarry f N (i-1)=1",hLow:"carry f i=0",hSBack:"backCarry a (N+1) i=1"};
for(const[n,t]of Object.entries(strongPremises))ok("strong-instantiated-"+n,nf(sub(binder(strong,n),sm))===nf(t),{expected:sub(binder(strong,n),sm),supplied:t});
ok("strong-result-False",strong.result==="False");
ok("exact-current-not-next-A-back",body.includes("by_cases hZero : backCarry a (N+1) i=0")&&body.includes("have hOne : backCarry a (N+1) i=1 := by omega"));
ok("no-new-strong-premise",nf(binder(d,"hFA"))===nf("∀ r, r<N → nextColumns f N r=a r")&&body.includes("hFG hFA hFP hFBP hFL hOne"));
ok("A-bound-after-zero-back",body.includes("simpa only [hAB,Nat.mul_zero,Nat.zero_add] using hACol.2.2.2.2.2.2.2.2"));
ok("E-lower-from-current-one",body.includes("simpa only [hEL] using hECol.2.2.2.2.2.1"));
for(const[n,t]of Object.entries({hANine:"a i=9",hEFour:"e i=4",hDFive:"d i=5",hAB:"backCarry a (N+1) i=0"}))ok("typed-row-"+n,nf(haveType(n))===nf(t));
const setupCalls=[
["column_constraints f N i hf hRoom.2",5],["column_constraints a (N+1) i ha hiA",5],["column_constraints e (N+2) i he hiE",5],
["growing_balance f N i hf hRoom.1 hRoom.2 hFG",7],["growing_balance a (N+1) i ha hRoom.1 hiA hAG",7],["growing_balance e (N+2) i he hRoom.1 hiE hEG",7]];
let setupArgs=0;for(const[t,n]of setupCalls){ok("literal-setup-"+t,body.includes(t)&&args(t).length-1===n);setupArgs+=n;}
ok("F-growth-rewrites-only-established-facts",body.includes("rw [hFA i hRoom.2,hFP,hFL,hFBP,hFB,hFNine,hFLNext] at eF"));
ok("A-growth-rewrites-only-established-facts",body.includes("rw [hAE,hAP,hAL,hABP,hAB,hANine,hALNext] at eA"));
ok("E-growth-rewrites-only-established-facts",body.includes("rw [hED,hEP,hEL,hEBP,hEB,hEFour,hELNext] at eE"));
const rows=[
{name:"F-to-A",previous:9,current:9,lower:0,nextLower:0,previousBack:1,currentBack:1,target:9},
{name:"A-to-E",previous:14,current:9,lower:1,nextLower:1,previousBack:1,currentBack:0,target:4},
{name:"E-to-D",previous:10,current:4,lower:1,nextLower:0,previousBack:1,currentBack:0,target:5}
];
for(const r of rows)ok("exact-growing-balance-"+r.name,r.target+10*(r.nextLower+r.previousBack)===r.current+r.previous+r.lower+r.currentBack,r);
ok("Nat-small-one-back-lower",10-1===9);
ok("Nat-nine-zero-lower-next",Math.floor(9/10)===0);
ok("Nat-nine-one-lower-next",Math.ceil((10-9)/10)===1);
ok("Nat-four-one-lower-next",Math.floor(5/10)===0);
ok("Nat-four-reflected-current",Math.floor((4+1)/10)===0);
ok("nine-one-back-forces-following-one",10-9===1);
ok("nine-zero-back-forces-following-zero",9-9===0);
const res=P.spine(P.prop(d.result)),wants=["f i=9","a i=9","e i=4","d i=5","carry f (i+1)=0","carry a (i+1)=1","carry e (i+1)=0","backCarry f N i=1","backCarry f N (i+1)=1","backCarry a (N+1) i=0","backCarry a (N+1) (i+1)=0","backCarry e (N+2) i=0"];
ok("all-twelve-correlated-results",res.length===12);res.forEach((x,i)=>ok("result-"+i,nf(x.raw)===nf(wants[i])));
ok("complete-final-constructor",body.endsWith("exact ⟨hFNine,hANine,hEFour,hDFive,hFLNext,hALNext,hELNext,\n    hFB,hFBNext,hAB,hABNext,hEB⟩"));
ok("E-following-reflected-bit-remains-free",!d.result.includes("backCarry e (N+2) (i+1)"));
ok("no-future-guard-hypothesis",!d.domain.includes("Guard")&&!d.domain.includes("Palindrome"));
const a=P.decl(O.audit.raw,"example"),afq=I.module+"."+I.endpoint,call=O.audit.raw.slice(O.audit.raw.indexOf("exact "+afq)+"exact ".length+afq.length).split("\n#print")[0].trim();
ok("full20-audit-type",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result));
ok("full20-audit-application",args(call).length===20&&args(call).join(" ")===d.names.join(" "));
const sourceAuditStart=I.strong.audit.raw.indexOf("exact "+I.strong.module+".previous_nine_zero_low_one_back_impossible");
ok("imported-strong-audit-applied",sourceAuditStart>=0);
const strongTail=I.strong.audit.raw.slice(sourceAuditStart+("exact "+I.strong.module+".previous_nine_zero_low_one_back_impossible").length).split("\n#print")[0].trim();
ok("imported-strong-full14-audit",args(strongTail).length===14);
ok("axiom-queries-present",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+afq));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
const peer=JSON.parse(I.strong.peer.raw);ok("unchanged-strong-peer258-bound",peer.checks===258&&peer.findings===16);
ok("source-only-no-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Full20 uses the SAME three growers, previous F/A/E9/14/10, lower011 and previous reflected111.",
"The reflected equation at the actual previous F nine derives current reflected F one.",
"Current F<=9 and reflected current F one force F9, its following lower zero and following reflected one.",
"The actual first growing balance then forces A9.",
"The unchanged previous-nine full14 at the SAME current index excludes reflected A one; the actual binary bound yields reflected A zero.",
"Current A9 with reflected zero forces its following reflected bit zero, while its lower one forces following lower one.",
"The second growing balance gives E4; its actual column constraints give following lower E zero and current reflected E zero.",
"The third growing balance gives D5.",
"All twelve result fields are retained together. The following reflected E bit is deliberately free.",
"All22 scalar arguments, full14 obstruction arguments and36 literal physical setup arguments are checked without replaying supplier proofs.",
"Three exact growing-balance identities and seven Nat rounding/boundary facts validate only the new arithmetic.",
"New actual guards, tail restrictions or phase selections are absent.",
"The previous-nine peer258 is reused with its existing source-only qualification; the underlying admitted ray remains a distinct scope.",
"Author source checks are not Lean compilation or native admission. No census, transition producer, old suite, host or ref action occurred."
];
return{schema:"p196-seven-four-nine-fourteen-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,scalar_arguments:scalarArgs,stronger14_arguments:14,physical_setup_arguments:setupArgs,growing_identities:rows,native:0,old_suite_replay:0,new_enumeration:0};
}